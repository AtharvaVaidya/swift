//===--- Frontend.cpp - frontend utility methods --------------------------===//
//
// This source file is part of the Swift.org open source project
//
// Copyright (c) 2014 - 2020 Apple Inc. and the Swift project authors
// Licensed under Apache License v2.0 with Runtime Library Exception
//
// See https://swift.org/LICENSE.txt for license information
// See https://swift.org/CONTRIBUTORS.txt for the list of Swift project authors
//
//===----------------------------------------------------------------------===//
//
// This file contains utility methods for parsing and performing semantic
// on modules.
//
//===----------------------------------------------------------------------===//

#include "swift/Frontend/Frontend.h"
#include "swift/AST/ASTContext.h"
#include "swift/AST/AvailabilityDomain.h"
#include "swift/AST/AvailabilityScope.h"
#include "swift/AST/DiagnosticsFrontend.h"
#include "swift/AST/DiagnosticsSema.h"
#include "swift/AST/FileSystem.h"
#include "swift/AST/Module.h"
#include "swift/AST/ModuleDependencies.h"
#include "swift/AST/PluginLoader.h"
#include "swift/AST/PluginRegistry.h"
#include "swift/AST/TypeCheckRequests.h"
#include "swift/Basic/Assertions.h"
#include "swift/Basic/ForkShared.h"
#include "llvm/ADT/StringSet.h"
#include "swift/Basic/CodeGenerationModel.h"
#include "swift/Basic/FileTypes.h"
#include "swift/Basic/Platform.h"
#include "swift/Basic/SourceManager.h"
#include "swift/Basic/Statistic.h"
#include "swift/Basic/Version.h"
#include "swift/DependencyScan/ModuleDependencyScanner.h"
#include "swift/Frontend/CachingUtils.h"
#include "swift/Frontend/CompileJobCacheKey.h"
#include "swift/Frontend/ModuleInterfaceLoader.h"
#include "swift/Parse/Lexer.h"
#include "swift/SIL/SILModule.h"
#include "swift/SILOptimizer/PassManager/Passes.h"
#include "swift/SILOptimizer/Utils/Generics.h"
#include "swift/Serialization/ScanningLoaders.h"
#include "swift/Serialization/SerializationOptions.h"
#include "swift/Serialization/SerializedModuleLoader.h"
#include "swift/Strings.h"
#include "swift/Subsystems.h"
#include "clang/AST/ASTContext.h"
#include "llvm/ADT/Hashing.h"
#include "llvm/ADT/IntrusiveRefCntPtr.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/CAS/ActionCache.h"
#include "llvm/CAS/BuiltinUnifiedCASDatabases.h"
#include "llvm/CAS/CASFileSystem.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Process.h"
#include "llvm/Support/ThreadPool.h"
#include "llvm/Support/VirtualOutputBackends.h"
#include "llvm/TargetParser/Triple.h"
#include <llvm/ADT/StringExtras.h>
#include <sys/wait.h>
#include <sys/resource.h>
#include <libproc.h>
#include <chrono>
#include <unistd.h>
#include <cstdlib>
#include "swift/AST/Decl.h"
#include "swift/Parse/Lexer.h"
#include "llvm/Support/xxhash.h"
#include "llvm/Support/Format.h"

using namespace swift;

CompilerInstance::CompilerInstance() = default;
CompilerInstance::~CompilerInstance() = default;

std::string CompilerInvocation::getPCHHash() const {
  using llvm::hash_combine;

  auto Code = hash_combine(LangOpts.getPCHHashComponents(),
                           FrontendOpts.getPCHHashComponents(),
                           ClangImporterOpts.getPCHHashComponents(),
                           SearchPathOpts.getPCHHashComponents(),
                           DiagnosticOpts.getPCHHashComponents(),
                           SILOpts.getPCHHashComponents(),
                           IRGenOpts.getPCHHashComponents(),
                           CASOpts.getPCHHashComponents());

  return llvm::toString(llvm::APInt(64, Code), 36, /*Signed=*/false);
}

std::string CompilerInvocation::getModuleScanningHash() const {
  using llvm::hash_combine;

  // The compiler version is folded into the hash so that swapping the
  // swift-frontend binary forces the serialized scanner cache to be
  // discarded. Without this, a Clang module's contextHash can shift
  // (for example because ClangImporter injects -D__SWIFT_COMPILER_VERSION
  // into every Clang invocation), causing the live scan to produce a new
  // variant of a module already in the loaded cache.
  static const char *forcedDependencyScanVersion =
      ::getenv("SWIFT_DEBUG_FORCE_DEPENDENCY_SCAN_VERSION");
  std::string compilerVersion = forcedDependencyScanVersion
                                    ? std::string(forcedDependencyScanVersion)
                                    : version::getSwiftFullVersion();

  auto Code = hash_combine(compilerVersion,
                           LangOpts.getModuleScanningHashComponents(),
                           FrontendOpts.getModuleScanningHashComponents(),
                           ClangImporterOpts.getModuleScanningHashComponents(),
                           SearchPathOpts.getModuleScanningHashComponents(),
                           DiagnosticOpts.getModuleScanningHashComponents(),
                           SILOpts.getModuleScanningHashComponents(),
                           IRGenOpts.getModuleScanningHashComponents(),
                           CASOpts.getModuleScanningHashComponents());

  return llvm::toString(llvm::APInt(64, Code), 36, /*Signed=*/false);
}

const PrimarySpecificPaths &
CompilerInvocation::getPrimarySpecificPathsForAtMostOnePrimary() const {
  return getFrontendOptions().getPrimarySpecificPathsForAtMostOnePrimary();
}

const PrimarySpecificPaths &
CompilerInvocation::getPrimarySpecificPathsForPrimary(
    StringRef filename) const {
  return getFrontendOptions().getPrimarySpecificPathsForPrimary(filename);
}

const PrimarySpecificPaths &
CompilerInvocation::getPrimarySpecificPathsForSourceFile(
    const SourceFile &SF) const {
  return getPrimarySpecificPathsForPrimary(SF.getFilename());
}

std::string CompilerInvocation::getOutputFilenameForAtMostOnePrimary() const {
  return getPrimarySpecificPathsForAtMostOnePrimary().OutputFilename;
}
std::string
CompilerInvocation::getMainInputFilenameForDebugInfoForAtMostOnePrimary()
    const {
  return getPrimarySpecificPathsForAtMostOnePrimary()
      .MainInputFilenameForDebugInfo;
}
std::string
CompilerInvocation::getClangHeaderOutputPathForAtMostOnePrimary() const {
  return getPrimarySpecificPathsForAtMostOnePrimary()
      .SupplementaryOutputs.ClangHeaderOutputPath;
}
std::string CompilerInvocation::getModuleOutputPathForAtMostOnePrimary() const {
  return getPrimarySpecificPathsForAtMostOnePrimary()
      .SupplementaryOutputs.ModuleOutputPath;
}
std::string CompilerInvocation::getReferenceDependenciesFilePathForPrimary(
    StringRef filename) const {
  return getPrimarySpecificPathsForPrimary(filename)
      .SupplementaryOutputs.ReferenceDependenciesFilePath;
}
std::string CompilerInvocation::getConstValuesFilePathForPrimary(
    StringRef filename) const {
  return getPrimarySpecificPathsForPrimary(filename)
      .SupplementaryOutputs.ConstValuesOutputPath;
}
std::string
CompilerInvocation::getSerializedDiagnosticsPathForAtMostOnePrimary() const {
  return getPrimarySpecificPathsForAtMostOnePrimary()
      .SupplementaryOutputs.SerializedDiagnosticsPath;
}
std::string CompilerInvocation::getTBDPathForWholeModule() const {
  assert(getFrontendOptions().InputsAndOutputs.isWholeModule() &&
         "TBDPath only makes sense when the whole module can be seen");
  return getPrimarySpecificPathsForAtMostOnePrimary()
      .SupplementaryOutputs.TBDPath;
}

std::string
CompilerInvocation::getModuleInterfaceOutputPathForWholeModule() const {
  assert(getFrontendOptions().InputsAndOutputs.isWholeModule() &&
         "ModuleInterfaceOutputPath only makes sense when the whole module "
         "can be seen");
  return getPrimarySpecificPathsForAtMostOnePrimary()
      .SupplementaryOutputs.ModuleInterfaceOutputPath;
}

std::string
CompilerInvocation::getPrivateModuleInterfaceOutputPathForWholeModule() const {
  assert(getFrontendOptions().InputsAndOutputs.isWholeModule() &&
         "PrivateModuleInterfaceOutputPath only makes sense when the whole "
         "module can be seen");
  return getPrimarySpecificPathsForAtMostOnePrimary()
      .SupplementaryOutputs.PrivateModuleInterfaceOutputPath;
}

std::string
CompilerInvocation::getPackageModuleInterfaceOutputPathForWholeModule() const {
  assert(getFrontendOptions().InputsAndOutputs.isWholeModule() &&
         "PackageModuleInterfaceOutputPath only makes sense when the whole "
         "module can be seen");
  return getPrimarySpecificPathsForAtMostOnePrimary()
      .SupplementaryOutputs.PackageModuleInterfaceOutputPath;
}

std::string CompilerInvocation::getAPIDescriptorPathForWholeModule() const {
  assert(
      getFrontendOptions().InputsAndOutputs.isWholeModule() &&
      "APIDescriptorPath only makes sense when the whole module can be seen");
  return getPrimarySpecificPathsForAtMostOnePrimary()
      .SupplementaryOutputs.APIDescriptorOutputPath;
}

SerializationOptions CompilerInvocation::computeSerializationOptions(
    const SupplementaryOutputPaths &outs, const ModuleDecl *module) const {
  const FrontendOptions &opts = getFrontendOptions();

  SerializationOptions serializationOpts;
  serializationOpts.OutputPath = outs.ModuleOutputPath;
  serializationOpts.DocOutputPath = outs.ModuleDocOutputPath;
  serializationOpts.SourceInfoOutputPath = outs.ModuleSourceInfoOutputPath;
  serializationOpts.GroupInfoPath = opts.GroupInfoPath.c_str();
  if (opts.ModuleHasBridgingHeader && !outs.ModuleOutputPath.empty() &&
      !opts.ImportHeaderAsInternal)
    serializationOpts.SerializeBridgingHeader = true;
  // For batch mode, emit empty header path as placeholder.
  if (serializationOpts.SerializeBridgingHeader &&
      opts.InputsAndOutputs.hasPrimaryInputs())
    serializationOpts.SerializeEmptyBridgingHeader = true;
  serializationOpts.ImportedHeader = opts.ImplicitObjCHeaderPath;
  serializationOpts.ImportedPCHPath = opts.ImplicitObjCPCHPath;
  serializationOpts.ModuleLinkName = opts.ModuleLinkName;
  serializationOpts.UserModuleVersion = opts.UserModuleVersion;
  serializationOpts.AllowableClients = opts.AllowableClients;

  serializationOpts.PublicDependentLibraries =
      getIRGenOptions().PublicLinkLibraries;
  serializationOpts.SDKName = getLangOptions().SDKName;
  serializationOpts.SDKVersion = swift::getSDKBuildVersion(
                                          getSearchPathOptions().getSDKPath());
  serializationOpts.ABIDescriptorPath = outs.ABIDescriptorOutputPath.c_str();
  serializationOpts.emptyABIDescriptor = opts.emptyABIDescriptor;

  if (!getIRGenOptions().ForceLoadSymbolName.empty() &&
      !getIRGenOptions().DisableForceLoadSymbols)
    serializationOpts.AutolinkForceLoad = true;

  // Options contain information about the developer's computer,
  // so only serialize them if the module isn't going to be shipped to
  // the public.
  serializationOpts.SerializeOptionsForDebugging =
      opts.SerializeOptionsForDebugging.value_or(
          !module->isExternallyConsumed());

  serializationOpts.PrefixMapSourceInfo = opts.PrefixMapSourceInfo;
  if (opts.PrefixMapSourceInfo) {
    serializationOpts.SourceInfoPrefixMap = getIRGenOptions().FilePrefixMap;
  }

  serializationOpts.PathObfuscator = opts.serializedPathObfuscator;
  if (serializationOpts.SerializeOptionsForDebugging &&
      opts.DebugPrefixSerializedDebuggingOptions) {
    serializationOpts.DebuggingOptionsPrefixMap =
        getIRGenOptions().DebugPrefixMap;
    auto &remapper = serializationOpts.DebuggingOptionsPrefixMap;
    auto remapClangPaths = [&remapper](StringRef path) {
      return remapper.remapPath(path);
    };
    serializationOpts.ExtraClangOptions =
        getClangImporterOptions().getRemappedExtraArgs(remapClangPaths);
  } else {
    serializationOpts.ExtraClangOptions = getClangImporterOptions().ExtraArgs;
  }
  if (LangOpts.ClangTarget &&
      !getClangImporterOptions().DirectClangCC1ModuleBuild) {
    serializationOpts.ExtraClangOptions.push_back("--target=" +
                                                  LangOpts.ClangTarget->str());
  }
  if (LangOpts.ClangTargetVariant &&
      !getClangImporterOptions().DirectClangCC1ModuleBuild) {
    serializationOpts.ExtraClangOptions.push_back("-darwin-target-variant");
    serializationOpts.ExtraClangOptions.push_back(LangOpts.ClangTargetVariant->str());
  }
  if (LangOpts.EnableAppExtensionRestrictions) {
    serializationOpts.ExtraClangOptions.push_back("-fapplication-extension");
  }

  serializationOpts.PluginSearchOptions =
      getSearchPathOptions().PluginSearchOpts;

  serializationOpts.DisableCrossModuleIncrementalInfo =
      opts.DisableCrossModuleIncrementalBuild;

  serializationOpts.StaticLibrary = opts.Static;

  serializationOpts.HermeticSealAtLink = opts.HermeticSealAtLink;

  serializationOpts.EmbeddedSwiftModule =
      LangOpts.hasFeature(Feature::Embedded);

  serializationOpts.SerializeDebugInfoSIL = opts.SerializeDebugInfoSIL;

  // Enable serialization of debug info in embedded mode.
  // This is important to get diagnostics for errors which are located in imported modules.
  // Such errors can sometimes only be detected when building the client module, because
  // the error can be in a generic function which is specialized in the client module.
  if (serializationOpts.EmbeddedSwiftModule &&
      // Except for the stdlib core. We don't want to get error locations inside stdlib internals.
      !getParseStdlib()) {
    serializationOpts.SerializeDebugInfoSIL = true;
  }

  serializationOpts.SkipNonExportableDecls =
      getLangOptions().SkipNonExportableDecls;

  serializationOpts.SkipImplementationOnlyDecls =
      getLangOptions().hasFeature(Feature::CheckImplementationOnlyStrict) &&
      !::getenv("SWIFT_DISABLE_IMPLICIT_CHECK_IMPLEMENTATION_ONLY");

  serializationOpts.ExplicitModuleBuild = FrontendOpts.DisableImplicitModules;

  serializationOpts.EnableSerializationRemarks =
      getLangOptions().EnableModuleSerializationRemarks;

  return serializationOpts;
}

Lowering::TypeConverter &CompilerInstance::getSILTypes() {
  if (auto *tc = TheSILTypes.get())
    return *tc;

  auto *tc = new Lowering::TypeConverter(
      *getMainModule(),
      /*loweredAddresses=*/!Context->SILOpts.EnableSILOpaqueValues);
  TheSILTypes.reset(tc);
  return *tc;
}

void CompilerInstance::recordPrimaryInputBuffer(unsigned BufID) {
  PrimaryBufferIDs.insert(BufID);
}

static bool shouldEnableRequestReferenceTracking(const CompilerInstance &CI) {
  // Enable request reference dependency tracking when we're either writing
  // dependencies for incremental mode, verifying dependencies, or collecting
  // stats.
  auto &opts = CI.getInvocation().getFrontendOptions();
  return opts.InputsAndOutputs.hasReferenceDependenciesFilePath() ||
         opts.EnableIncrementalDependencyVerifier ||
         !opts.StatsOutputDir.empty();
}

bool CompilerInstance::setUpASTContextIfNeeded() {
  if (FrontendOptions::doesActionBuildModuleFromInterface(
          Invocation.getFrontendOptions().RequestedAction) &&
      !Invocation.getFrontendOptions().ExplicitInterfaceBuild) {
    // Compiling a module interface from source uses its own CompilerInstance
    // with options read from the input file. Don't bother setting up an
    // ASTContext at this level.
    return false;
  }

  Invocation.getLangOptions().RecordRequestReferences =
      shouldEnableRequestReferenceTracking(*this);

  Context.reset(ASTContext::get(
      Invocation.getLangOptions(), Invocation.getTypeCheckerOptions(),
      Invocation.getSILOptions(), Invocation.getSearchPathOptions(),
      Invocation.getClangImporterOptions(), Invocation.getSymbolGraphOptions(),
      Invocation.getCASOptions(), Invocation.getSerializationOptions(),
      SourceMgr, Diagnostics, OutputBackend));
  if (!Invocation.getFrontendOptions().ModuleAliasMap.empty())
    Context->setModuleAliases(Invocation.getFrontendOptions().ModuleAliasMap);

  registerParseRequestFunctions(Context->evaluator);
  registerTypeCheckerRequestFunctions(Context->evaluator);
  registerClangImporterRequestFunctions(Context->evaluator);
  registerConstExtractRequestFunctions(Context->evaluator);
  registerSILGenRequestFunctions(Context->evaluator);
  registerSILOptimizerRequestFunctions(Context->evaluator);
  registerTBDGenRequestFunctions(Context->evaluator);
  registerIRGenRequestFunctions(Context->evaluator);

  // Migrator, indexing and typo correction need some IDE requests.
  // The integrated REPL needs IDE requests for completion.
  if (Invocation.getMigratorOptions().shouldRunMigrator() ||
      !Invocation.getFrontendOptions().IndexStorePath.empty() ||
      Invocation.getLangOptions().TypoCorrectionLimit ||
      Invocation.getFrontendOptions().RequestedAction ==
          FrontendOptions::ActionType::REPL) {
    registerIDERequestFunctions(Context->evaluator);
  }

  registerIRGenSILTransforms(*Context);

  if (Invocation.getFrontendOptions().RequestedAction ==
        FrontendOptions::ActionType::MergeModules ||
      Invocation.getLangOptions().DebuggerSupport)
    Invocation.getLangOptions().EnableDeserializationSafety = false;

  if (setUpModuleLoaders())
    return true;
  if (setUpPluginLoader())
    return true;

  return false;
}

void CompilerInstance::setupStatsReporter() {
  const auto &Invoke = getInvocation();
  const std::string &StatsOutputDir =
      Invoke.getFrontendOptions().StatsOutputDir;
  if (StatsOutputDir.empty())
    return;

  auto silOptModeArgStr = [](OptimizationMode mode) -> StringRef {
    switch (mode) {
    case OptimizationMode::ForSpeed:
      return "O";
    case OptimizationMode::ForSize:
      return "Osize";
    default:
      return "Onone";
    }
  };

  auto getClangSourceManager = [](ASTContext &Ctx) -> clang::SourceManager * {
    if (auto *clangImporter = static_cast<ClangImporter *>(
            Ctx.getClangModuleLoader())) {
      return &clangImporter->getClangASTContext().getSourceManager();
    }
    return nullptr;
  };

  const auto &FEOpts = Invoke.getFrontendOptions();
  const auto &LangOpts = Invoke.getLangOptions();
  const auto &SILOpts = Invoke.getSILOptions();
  const std::string &OutFile =
      FEOpts.InputsAndOutputs.lastInputProducingOutput().outputFilename();
  auto Reporter = std::make_unique<UnifiedStatsReporter>(
      "swift-frontend",
      FEOpts.ModuleName,
      FEOpts.InputsAndOutputs.getStatsFileMangledInputName(),
      LangOpts.Target.normalize(),
      llvm::sys::path::extension(OutFile),
      silOptModeArgStr(SILOpts.OptMode),
      StatsOutputDir,
      &getSourceMgr(),
      getClangSourceManager(getASTContext()),
      Invoke.getFrontendOptions().FineGrainedTimers,
      Invoke.getFrontendOptions().TraceStats,
      Invoke.getFrontendOptions().ProfileEvents,
      Invoke.getFrontendOptions().ProfileEntities,
      Invoke.getFrontendOptions().PrintZeroStats);
  // Hand the stats reporter down to the ASTContext so the rest of the compiler
  // can use it.
  getASTContext().setStatsReporter(Reporter.get());
  Diagnostics.setStatsReporter(Reporter.get());
  Stats = std::move(Reporter);
}

bool CompilerInstance::setupDiagnosticVerifierIfNeeded() {
  auto &diagOpts = Invocation.getDiagnosticOptions();
  bool hadError = false;

  if (diagOpts.VerifyMode != DiagnosticOptions::NoVerify) {
    DiagVerifier = std::make_unique<DiagnosticVerifier>(
        SourceMgr, InputSourceCodeBufferIDs, diagOpts.AdditionalVerifierFiles,
        diagOpts.VerifyMode == DiagnosticOptions::VerifyAndApplyFixes,
        diagOpts.VerifyIgnoreUnknown, diagOpts.VerifyIgnoreUnrelated,
        diagOpts.VerifyIgnoreMacroLocationNote, diagOpts.UseColor,
        diagOpts.AdditionalDiagnosticVerifierPrefixes);

    addDiagnosticConsumer(DiagVerifier.get());
  }

  return hadError;
}

void CompilerInstance::setupDependencyTrackerIfNeeded() {
  assert(!Context && "Must be called before the ASTContext is created");

  const auto &Invocation = getInvocation();
  const auto &opts = Invocation.getFrontendOptions();

  // Note that we may track dependencies even when we don't need to write them
  // directly; in particular, -track-system-dependencies affects how module
  // interfaces get loaded, and so we need to be consistently tracking system
  // dependencies throughout the compiler.
  auto collectionMode = opts.IntermoduleDependencyTracking;
  if (!collectionMode) {
    // If we have an output path specified, but no other tracking options,
    // default to non-system dependency tracking.
    if (opts.InputsAndOutputs.hasDependencyTrackerPath() ||
        !opts.IndexStorePath.empty()) {
      collectionMode = IntermoduleDepTrackingMode::ExcludeSystem;
    }
  }
  if (!collectionMode)
    return;

  DepTracker = std::make_unique<DependencyTracker>(*collectionMode);
}

bool CompilerInstance::setupCASIfNeeded(ArrayRef<const char *> Args) {
  if (!getInvocation().requiresCAS())
    return false;

  if (!CAS) {
    const auto &Opts = getInvocation().getCASOptions();
    if (Opts.Config.CASPath.empty() && Opts.Config.PluginPath.empty()) {
      Diagnostics.diagnose(SourceLoc(), diag::error_cas_initialization,
                           "no CAS options provided");
      return true;
    }
    auto MaybeDB = Opts.Config.createDatabases();
    if (!MaybeDB) {
      Diagnostics.diagnose(SourceLoc(), diag::error_cas_initialization,
                           toString(MaybeDB.takeError()));
      return true;
    }
    std::tie(CAS, ResultCache) = *MaybeDB;
  }

  // create baseline key.
  auto BaseKey = createCompileJobBaseCacheKey(*CAS, Args);
  if (!BaseKey) {
    Diagnostics.diagnose(SourceLoc(), diag::error_cas,
                         "creating base cache key",
                         toString(BaseKey.takeError()));
    return true;
  }
  CompileJobBaseKey = *BaseKey;
  return false;
}

void CompilerInstance::setupOutputBackend() {
  // Skip if output backend is not setup, default to OnDiskOutputBackend.
  if (OutputBackend)
    return;

  OutputBackend =
      llvm::makeIntrusiveRefCnt<llvm::vfs::OnDiskOutputBackend>();

  // Mirror the output into CAS.
  if (supportCaching()) {
    auto &InAndOuts = Invocation.getFrontendOptions().InputsAndOutputs;
    CASOutputBackend = createSwiftCachingOutputBackend(
        *CAS, *ResultCache, *CompileJobBaseKey, InAndOuts,
        Invocation.getFrontendOptions(),
        Invocation.getFrontendOptions().RequestedAction,
        Invocation.getCASOptions().WriteOutputHashXAttr);

    if (Invocation.getIRGenOptions().UseCASBackend) {
      auto OutputFiles = InAndOuts.copyOutputFilenames();
      std::unordered_set<std::string> OutputFileSet(
          std::make_move_iterator(OutputFiles.begin()),
          std::make_move_iterator(OutputFiles.end()));
      // Filter the object file output if MCCAS is enabled, we do not want to
      // store the object file itself, but store the MCCAS CASID instead.
      auto FilterBackend = llvm::vfs::makeFilteringOutputBackend(
          CASOutputBackend,
          [&, OutputFileSet](StringRef Path,
                             std::optional<llvm::vfs::OutputConfig> Config) {
            if (InAndOuts.getPrincipalOutputType() != file_types::ID::TY_Object)
              return true;
            return !(OutputFileSet.find(Path.str()) != OutputFileSet.end());
          });
      OutputBackend =
          llvm::vfs::makeMirroringOutputBackend(OutputBackend, FilterBackend);
      return;
    }

    OutputBackend =
        llvm::vfs::makeMirroringOutputBackend(OutputBackend, CASOutputBackend);
  }

  // Setup verification backend.
  // Create a mirroring outputbackend to produce hash for output files.
  // We cannot skip disk here since swift compiler is expecting to read back
  // some output file in later stages.
  if (Invocation.getFrontendOptions().DeterministicCheck) {
    HashBackend = llvm::makeIntrusiveRefCnt<HashBackendTy>();
    OutputBackend =
        llvm::vfs::makeMirroringOutputBackend(OutputBackend, HashBackend);
  }
}

void CompilerInstance::setupCachingDiagnosticsProcessorIfNeeded() {
  if (!supportCaching())
    return;

  // Only setup if using CAS.
  CDP = std::make_unique<CachingDiagnosticsProcessor>(*this);
  CDP->startDiagnosticCapture();
}

bool CompilerInstance::setup(const CompilerInvocation &Invoke,
                             std::string &Error, ArrayRef<const char *> Args) {
  Invocation = Invoke;

  if (setupCASIfNeeded(Args)) {
    Error = "Setting up CAS failed";
    return true;
  }

  setupDependencyTrackerIfNeeded();
  setupOutputBackend();

  // If initializing the overlay file system fails there's no sense in
  // continuing because the compiler will read the wrong files.
  if (setUpVirtualFileSystemOverlays()) {
    Error = "Setting up virtual file system overlays failed";
    return true;
  }
  setUpLLVMArguments();
  setUpDiagnosticOptions();

  assert(Lexer::isIdentifier(Invocation.getModuleName()));

  if (setUpInputs()) {
    Error = "Setting up inputs failed";
    return true;
  }

  if (setUpASTContextIfNeeded()) {
    Error = "Setting up ASTContext failed";
    return true;
  }

  if (hasASTContext()) {
    setupStatsReporter();
  }

  if (setupDiagnosticVerifierIfNeeded()) {
    Error = "Setting up diagnostics verifier failed";
    return true;
  }

  // Setup caching diagnostics processor. It should be setup after all other
  // DiagConsumers are added.
  setupCachingDiagnosticsProcessorIfNeeded();

  // Dump module search paths if -Rmodule-loading is on.
  const auto &LangOpts = Invocation.getLangOptions();
  if (LangOpts.EnableModuleLoadingRemarks) {
    Invocation.getSearchPathOptions().dump(LangOpts.Target.isOSDarwin());
  }

  if (LangOpts.OpenSourcesAsVolatile) {
    this->getSourceMgr().setOpenSourcesAsVolatile();
  }

  // If we expect an implicit stdlib import, load in the standard library. If we
  // either fail to find it or encounter an error while loading it, bail early. Continuing will at best
  // trigger a bunch of other errors due to the stdlib being missing, or at
  // worst crash downstream as many call sites don't currently handle a missing
  // stdlib.
  if (loadStdlibIfNeeded()) {
    Error = "Loading the standard library failed";
    return true;
  }

  return false;
}

bool CompilerInstance::setupForReplay(const CompilerInvocation &Invoke,
                                      std::string &Error,
                                      ArrayRef<const char *> Args,
                                      std::shared_ptr<llvm::cas::ObjectStore> CAS,
                                      std::shared_ptr<llvm::cas::ActionCache> Cache) {
  // This is the fast path for setup an instance for replay but cannot run
  // regular compilation.
  Invocation = Invoke;

  setSharedCASInstances(CAS, Cache);
  if (setupCASIfNeeded(Args)) {
    Error = "Setting up CAS failed";
    return true;
  }

  setupOutputBackend();
  setupCachingDiagnosticsProcessorIfNeeded();
  return false;
}

bool CompilerInstance::setUpVirtualFileSystemOverlays() {
  const auto &CASOpts = getInvocation().getCASOptions();
  if (CASOpts.EnableCaching && !CASOpts.HasImmutableFileSystem &&
      FrontendOptions::supportCompilationCaching(
          Invocation.getFrontendOptions().RequestedAction)) {
    Diagnostics.diagnose(SourceLoc(), diag::error_caching_no_cas_fs);
    return true;
  }

  if (Invocation.getCASOptions().requireCASFS()) {
    if (Invocation.getCASOptions().HasImmutableFileSystem) {
      // Set up CASFS as BaseFS.
      auto FS = createCASFileSystem(*CAS, CASOpts.ClangIncludeTree,
                                    CASOpts.ClangIncludeTreeFileList);
      if (!FS) {
        Diagnostics.diagnose(SourceLoc(), diag::error_cas_fs_creation,
                             toString(FS.takeError()));
        return true;
      }
      SourceMgr.setFileSystem(std::move(*FS));
    }

    // If we need to load any files from CAS, try load it now and overlay it.
    llvm::IntrusiveRefCntPtr<llvm::vfs::InMemoryFileSystem> MemFS =
        new llvm::vfs::InMemoryFileSystem();
    const auto &ClangOpts = getInvocation().getClangImporterOptions();

    if (!CASOpts.BridgingHeaderPCHCacheKey.empty()) {
      auto Proxy = loadCachedCompileResultProxy(
          getObjectStore(), getActionCache(), CASOpts.BridgingHeaderPCHCacheKey,
          file_types::ID::TY_PCH);

      if (!Proxy) {
        Diagnostics.diagnose(SourceLoc(), diag::error_cas, "loading pch file",
                             llvm::toString(Proxy.takeError()));
        return true;
      }
      if (!*Proxy) {
        Diagnostics.diagnose(SourceLoc(), diag::error_load_input_from_cas,
                             ClangOpts.getPCHInputPath());
        return true;
      }
      MemFS->addFile(ClangOpts.getPCHInputPath(), 0,
                     (*Proxy)->getMemoryBuffer());
      CASIDForPCH = (*Proxy)->getID().toString();
    }
    if (!CASOpts.InputFileKey.empty()) {
      if (Invocation.getFrontendOptions()
              .InputsAndOutputs.getAllInputs()
              .size() != 1)
        Diagnostics.diagnose(SourceLoc(),
                             diag::error_wrong_input_num_for_input_file_key);
      else {
        auto InputPath = Invocation.getFrontendOptions()
                             .InputsAndOutputs.getFilenameOfFirstInput();
        auto Type = file_types::lookupTypeFromFilename(
            llvm::sys::path::filename(InputPath));
        if (auto loadedBuffer = loadCachedCompileResultFromCacheKey(
                getObjectStore(), getActionCache(), Diagnostics,
                CASOpts.InputFileKey, Type, InputPath))
          MemFS->addFile(InputPath, 0, std::move(loadedBuffer));
        else
          Diagnostics.diagnose(SourceLoc(), diag::error_load_input_from_cas,
                               InputPath);
      }
    }
    llvm::IntrusiveRefCntPtr<llvm::vfs::OverlayFileSystem> OverlayVFS =
        new llvm::vfs::OverlayFileSystem(MemFS);
    OverlayVFS->pushOverlay(SourceMgr.getFileSystem());
    SourceMgr.setFileSystem(std::move(OverlayVFS));
  }

  auto ExpectedOverlay =
      Invocation.getSearchPathOptions().makeOverlayFileSystem(
          SourceMgr.getFileSystem());
  if (!ExpectedOverlay) {
    llvm::handleAllErrors(
        ExpectedOverlay.takeError(), [&](const llvm::FileError &FE) {
          if (FE.convertToErrorCode() == std::errc::no_such_file_or_directory) {
            Diagnostics.diagnose(SourceLoc(), diag::cannot_open_file,
                                 FE.getFileName(), FE.messageWithoutFileInfo());
          } else {
            Diagnostics.diagnose(SourceLoc(), diag::invalid_vfs_overlay_file,
                                 FE.getFileName());
          }
        });
    return true;
  }

  SourceMgr.setFileSystem(*ExpectedOverlay);
  return false;
}

void CompilerInstance::setUpLLVMArguments() {
  // Dependency scanning has no need for LLVM options, and
  // must not use `llvm::cl::` utilities operating on global state
  // since dependency scanning is multi-threaded.
  if (Invocation.getFrontendOptions().RequestedAction !=
      FrontendOptions::ActionType::ScanDependencies) {
    // Honor -Xllvm.
    if (!Invocation.getFrontendOptions().LLVMArgs.empty()) {
      llvm::SmallVector<const char *, 4> Args;
      Args.push_back("swift (LLVM option parsing)");
      for (unsigned i = 0, e = Invocation.getFrontendOptions().LLVMArgs.size();
           i != e; ++i)
        Args.push_back(Invocation.getFrontendOptions().LLVMArgs[i].c_str());
      Args.push_back(nullptr);
      llvm::cl::ParseCommandLineOptions(Args.size()-1, Args.data());
    }
  }
}

void CompilerInstance::setUpDiagnosticOptions() {
  // As a side-effect, argument parsing will have already partially configured
  // the diagnostic engine. However, it needs to be reconfigured here in case
  // there is any new configuration that should effect diagnostics for the rest
  // of the compile.
  Invocation.setUpDiagnosticEngine(Diagnostics);
}

// The ordering of ModuleLoaders is important!
//
// 1. SourceLoader: This is a hack and only the compiler's tests are using it,
//    to avoid writing repetitive code involving generating modules/interfaces.
//    Ideally, we'd get rid of it.
// 2. MemoryBufferSerializedModuleLoader: This is used by LLDB, because it might
//    already have the module available in memory.
// 3. ExplicitSwiftModuleLoader: Loads a serialized module if it can, provided
//    this modules was specified as an explicit input to the compiler.
// 4. ModuleInterfaceLoader: Tries to find an up-to-date swiftmodule. If it
//    succeeds, it issues a particular "error" (see
//    [NOTE: ModuleInterfaceLoader-defer-to-ImplicitSerializedModuleLoader]),
//    which is interpreted by the overarching loader as a command to use the
//    ImplicitSerializedModuleLoader. If we failed to find a .swiftmodule,
//    this falls back to using an interface. Actual errors lead to diagnostics.
// 5. ImplicitSerializedModuleLoader: Loads a serialized module if it can.
//    Used for implicit loading of modules from the compiler's search paths.
// 6. ClangImporter: This must come after all the Swift module loaders because
//    in the presence of overlays and mixed-source frameworks, we want to prefer
//    the overlay or framework module over the underlying Clang module.
bool CompilerInstance::setUpModuleLoaders() {
  auto ModuleCachePathFromInvocation = getInvocation().getClangModuleCachePath();
  auto &FEOpts = Invocation.getFrontendOptions();
  auto MLM = Invocation.getSearchPathOptions().ModuleLoadMode;
  auto IgnoreSourceInfoFile = Invocation.getFrontendOptions().IgnoreSwiftSourceInfo;
  ModuleInterfaceLoaderOptions LoaderOpts(FEOpts);

  // Dependency scanning sub-invocations only require the loaders necessary
  // for locating textual and binary Swift modules.
  if (Invocation.getFrontendOptions().DependencyScanningSubInvocation) {
    Context->addModuleInterfaceChecker(
        std::make_unique<ModuleInterfaceCheckerImpl>(
            *Context, ModuleCachePathFromInvocation, FEOpts.PrebuiltModuleCachePath,
            FEOpts.BackupModuleInterfaceDir, LoaderOpts));

    if (MLM != ModuleLoadingMode::OnlySerialized) {
      // We only need ModuleInterfaceLoader for implicit modules.
      auto PIML = ModuleInterfaceLoader::create(
          *Context, *static_cast<ModuleInterfaceCheckerImpl*>(Context
            ->getModuleInterfaceChecker()), getDependencyTracker(), MLM,
          FEOpts.PreferInterfaceForModules, IgnoreSourceInfoFile);
      Context->addModuleLoader(std::move(PIML), false, false, true);
    }
    std::unique_ptr<ImplicitSerializedModuleLoader> ISML =
    ImplicitSerializedModuleLoader::create(*Context, getDependencyTracker(), MLM,
                                   IgnoreSourceInfoFile);
    this->DefaultSerializedLoader = ISML.get();
    Context->addModuleLoader(std::move(ISML));

    return false;
  }

  if (hasSourceImport()) {
    Context->addModuleLoader(SourceLoader::create(*Context,
                                                  getDependencyTracker()));
  }

  if (Invocation.getLangOptions().EnableMemoryBufferImporter) {
    auto MemoryBufferLoader = MemoryBufferSerializedModuleLoader::create(
        *Context, getDependencyTracker(), MLM, IgnoreSourceInfoFile);
    this->MemoryBufferLoader = MemoryBufferLoader.get();
    Context->addModuleLoader(std::move(MemoryBufferLoader));
  }

  // If using `-explicit-swift-module-map-file`, create the explicit loader
  // before creating `ClangImporter` because the entries in the map influence
  // the Clang flags. The loader is added to the context below.
  std::unique_ptr<SerializedModuleLoaderBase> ESML = nullptr;
  bool ExplicitModuleBuild =
      Invocation.getFrontendOptions().DisableImplicitModules;
  if (ExplicitModuleBuild ||
      !Invocation.getSearchPathOptions().ExplicitSwiftModuleMapPath.empty() ||
      !Invocation.getSearchPathOptions().ExplicitSwiftModuleInputs.empty()) {
    if (Invocation.getCASOptions().EnableCaching ||
        Invocation.getCASOptions().ImportModuleFromCAS)
      ESML = ExplicitCASModuleLoader::create(
          *Context, getObjectStore(), getActionCache(), getDependencyTracker(),
          MLM, Invocation.getSearchPathOptions().ExplicitSwiftModuleMapPath,
          Invocation.getSearchPathOptions().ExplicitSwiftModuleInputs,
          IgnoreSourceInfoFile);
    else
      ESML = ExplicitSwiftModuleLoader::create(
          *Context, getDependencyTracker(), MLM,
          Invocation.getSearchPathOptions().ExplicitSwiftModuleMapPath,
          Invocation.getSearchPathOptions().ExplicitSwiftModuleInputs,
          IgnoreSourceInfoFile);
  }

  bool needTargetCodeGenOpts =
      FrontendOptions::doesActionGenerateSIL(FEOpts.RequestedAction);

  // Wire up the Clang importer. If the user has specified an SDK, use it.
  // Otherwise, we just keep it around as our interface to Clang's ABI
  // knowledge.
  std::unique_ptr<ClangImporter> clangImporter = ClangImporter::create(
      *Context, &Invocation.getIRGenOptions(), Invocation.getPCHHash(),
      CASIDForPCH, getDependencyTracker(), /*ignoreFileMapping=*/false,
      /*needCodeGenTargetOpts=*/needTargetCodeGenOpts, getSharedCASInstance(),
      getSharedCacheInstance());
  if (!clangImporter) {
    Diagnostics.diagnose(SourceLoc(), diag::error_clang_importer_create_fail);
    return true;
  }

  // Configure ModuleInterfaceChecker for the ASTContext.
  auto const &Clang = clangImporter->getClangInstance();
  std::string ModuleCachePath = ModuleCachePathFromInvocation.empty()
                                    ? getModuleCachePathFromClang(Clang)
                                    : ModuleCachePathFromInvocation.str();
  Context->addModuleInterfaceChecker(
      std::make_unique<ModuleInterfaceCheckerImpl>(
          *Context, ModuleCachePath, FEOpts.PrebuiltModuleCachePath,
          FEOpts.BackupModuleInterfaceDir, LoaderOpts));

  // Install an explicit module loader if it was created earlier.
  if (ESML) {
    this->DefaultSerializedLoader = ESML.get();
    Context->addModuleLoader(std::move(ESML), false, false, false, true);
  }

  if (!ExplicitModuleBuild) {
    if (MLM != ModuleLoadingMode::OnlySerialized) {
      // We only need ModuleInterfaceLoader for implicit modules.
      auto PIML = ModuleInterfaceLoader::create(
          *Context, *static_cast<ModuleInterfaceCheckerImpl*>(Context
            ->getModuleInterfaceChecker()), getDependencyTracker(), MLM,
          FEOpts.PreferInterfaceForModules, IgnoreSourceInfoFile);
      Context->addModuleLoader(std::move(PIML), false, false, true);
    }
    std::unique_ptr<ImplicitSerializedModuleLoader> ISML =
    ImplicitSerializedModuleLoader::create(*Context, getDependencyTracker(), MLM,
                                   IgnoreSourceInfoFile);
    this->DefaultSerializedLoader = ISML.get();
    Context->addModuleLoader(std::move(ISML));
  }

  Context->addModuleLoader(std::move(clangImporter), /*isClang*/ true);

  // When scanning for dependencies, we must add the scanner placeholder loader in order to
  // handle ASTContext operations such as canImportModule
  if (Invocation.getFrontendOptions().RequestedAction ==
      FrontendOptions::ActionType::ScanDependencies) {
    auto ClangModuleCachePath = getModuleCachePathFromClang(
        Context->getClangModuleLoader()->getClangInstance());
    auto &FEOpts = Invocation.getFrontendOptions();
    ModuleInterfaceLoaderOptions LoaderOpts(FEOpts);
    InterfaceSubContextDelegateImpl ASTDelegate(
        Context->SourceMgr, &Context->Diags, Context->SearchPathOpts,
        Context->LangOpts, Context->ClangImporterOpts, Context->CASOpts,
        LoaderOpts,
        /*buildModuleCacheDirIfAbsent*/ false, ClangModuleCachePath,
        FEOpts.PrebuiltModuleCachePath, FEOpts.BackupModuleInterfaceDir,
        FEOpts.CacheReplayPrefixMap,
        FEOpts.SerializeModuleInterfaceDependencyHashes,
        FEOpts.shouldTrackSystemDependencies(),
        getSharedCASInstance(), getSharedCacheInstance());
  }

  return false;
}

bool CompilerInstance::setUpPluginLoader() {
  /// FIXME: If Invocation has 'PluginRegistry', we can set it. But should we?
  auto loader = std::make_unique<PluginLoader>(
      *Context, getDependencyTracker(),
      Invocation.getFrontendOptions().CacheReplayPrefixMap,
      Invocation.getFrontendOptions().DisableSandbox);
  Context->setPluginLoader(std::move(loader));
  return false;
}

std::optional<unsigned> CompilerInstance::setUpIDEInspectionTargetBuffer() {
  std::optional<unsigned> ideInspectionTargetBufferID;
  auto ideInspectionTarget = Invocation.getIDEInspectionTarget();
  if (ideInspectionTarget.first) {
    auto memBuf = ideInspectionTarget.first;
    // CompilerInvocation doesn't own the buffers, copy to a new buffer.
    ideInspectionTargetBufferID = SourceMgr.addMemBufferCopy(memBuf);
    InputSourceCodeBufferIDs.push_back(*ideInspectionTargetBufferID);
    SourceMgr.setIDEInspectionTarget(*ideInspectionTargetBufferID,
                                    ideInspectionTarget.second);
  }
  return ideInspectionTargetBufferID;
}

SourceFile *CompilerInstance::getIDEInspectionFile() const {
  ASSERT(SourceMgr.hasIDEInspectionTargetBuffer() &&
         "Not in IDE inspection mode?");

  auto *mod = getMainModule();
  auto bufferID = SourceMgr.getIDEInspectionTargetBufferID();
  for (auto *SF : SourceMgr.getSourceFilesForBufferID(bufferID)) {
    if (SF->getParentModule() == mod)
      return SF;
  }
  llvm_unreachable("Couldn't find IDE inspection file?");
}

std::string CompilerInstance::getBridgingHeaderPath() const {
  const FrontendOptions &opts = Invocation.getFrontendOptions();
  if (!opts.ModuleHasBridgingHeader)
    return std::string();

  if (!opts.ImplicitObjCHeaderPath.empty())
    return opts.ImplicitObjCHeaderPath;

  auto clangImporter =
      static_cast<ClangImporter *>(getASTContext().getClangModuleLoader());

  // No clang importer created. Report error?
  if (!clangImporter || opts.ImplicitObjCPCHPath.empty())
    return std::string();

  return clangImporter->getOriginalSourceFile(opts.ImplicitObjCPCHPath);
}

bool CompilerInstance::setUpInputs() {
  // There is no need to setup input when emit PCM. Let ClangImporter and the
  // underlying clang CompilerInstance to handle inputs.
  if (Invocation.getFrontendOptions().RequestedAction ==
      FrontendOptions::ActionType::EmitPCM)
    return false;

  // Adds to InputSourceCodeBufferIDs, so may need to happen before the
  // per-input setup.
  const std::optional<unsigned> ideInspectionTargetBufferID =
      setUpIDEInspectionTargetBuffer();

  const auto &Inputs =
      Invocation.getFrontendOptions().InputsAndOutputs.getAllInputs();
  const bool shouldRecover = Invocation.getFrontendOptions()
                                 .InputsAndOutputs.shouldRecoverMissingInputs();

  bool hasFailed = false;
  for (const InputFile &input : Inputs) {
    bool failed = false;
    std::optional<unsigned> bufferID =
        getRecordedBufferID(input, shouldRecover, failed);
    hasFailed |= failed;

    if (!bufferID.has_value() || !input.isPrimary())
      continue;

    recordPrimaryInputBuffer(*bufferID);
  }
  if (hasFailed)
    return true;

  // Set the primary file to the IDE inspection point if one exists.
  if (ideInspectionTargetBufferID.has_value() &&
      !isPrimaryInput(*ideInspectionTargetBufferID)) {
    assert(PrimaryBufferIDs.empty() && "re-setting PrimaryBufferID");
    recordPrimaryInputBuffer(*ideInspectionTargetBufferID);
  }

  return false;
}

std::optional<unsigned>
CompilerInstance::getRecordedBufferID(const InputFile &input,
                                      const bool shouldRecover, bool &failed) {
  if (!input.getBuffer()) {
    if (std::optional<unsigned> existingBufferID =
            SourceMgr.getIDForBufferIdentifier(input.getFileName())) {
      return existingBufferID;
    }
  }
  auto buffers = getInputBuffersIfPresent(input);

  // Recover by dummy buffer if requested.
  if (!buffers.has_value() && shouldRecover &&
      input.getType() == file_types::TY_Swift) {
    buffers = ModuleBuffers(llvm::MemoryBuffer::getMemBuffer(
        "// missing file\n", input.getFileName()));
  }

  if (!buffers.has_value()) {
    failed = true;
    return std::nullopt;
  }

  // FIXME: The fact that this test happens twice, for some cases,
  // suggests that setupInputs could use another round of refactoring.
  if (serialization::isSerializedAST(buffers->ModuleBuffer->getBuffer())) {
    PartialModules.push_back(std::move(*buffers));
    return std::nullopt;
  }
  assert(buffers->ModuleDocBuffer.get() == nullptr);
  assert(buffers->ModuleSourceInfoBuffer.get() == nullptr);
  // Transfer ownership of the MemoryBuffer to the SourceMgr.
  unsigned bufferID = SourceMgr.addNewSourceBuffer(std::move(buffers->ModuleBuffer));

  InputSourceCodeBufferIDs.push_back(bufferID);
  return bufferID;
}

std::optional<ModuleBuffers>
CompilerInstance::getInputBuffersIfPresent(const InputFile &input) {
  if (auto b = input.getBuffer()) {
    return ModuleBuffers(llvm::MemoryBuffer::getMemBufferCopy(b->getBuffer(),
                                                              b->getBufferIdentifier()));
  }
  // FIXME: Working with filenames is fragile, maybe use the real path
  // or have some kind of FileManager.
  using FileOrError = llvm::ErrorOr<std::unique_ptr<llvm::MemoryBuffer>>;
  // Avoid memory-mapping when the compiler is run for IDE inspection,
  // since that would prevent the user from saving the file.
  FileOrError inputFileOrErr =
    swift::vfs::getFileOrSTDIN(getFileSystem(), input.getFileName(),
                              /*FileSize*/-1,
                              /*RequiresNullTerminator*/true,
                              /*IsVolatile*/getInvocation().isIDEInspection(),
      /*Bad File Descriptor Retry*/getInvocation().getFrontendOptions()
                               .BadFileDescriptorRetryCount);
  if (!inputFileOrErr) {
    Diagnostics.diagnose(SourceLoc(), diag::error_open_input_file,
                         input.getFileName(),
                         inputFileOrErr.getError().message());
    return std::nullopt;
  }
  if (!serialization::isSerializedAST((*inputFileOrErr)->getBuffer()))
    return ModuleBuffers(std::move(*inputFileOrErr));

  auto swiftdoc = openModuleDoc(input);
  auto sourceinfo = openModuleSourceInfo(input);
  return ModuleBuffers(std::move(*inputFileOrErr),
                       swiftdoc.has_value() ? std::move(swiftdoc.value()) : nullptr,
                       sourceinfo.has_value() ? std::move(sourceinfo.value()) : nullptr);
}

std::optional<std::unique_ptr<llvm::MemoryBuffer>>
CompilerInstance::openModuleSourceInfo(const InputFile &input) {
  llvm::SmallString<128> pathWithoutProjectDir(input.getFileName());
  llvm::sys::path::replace_extension(pathWithoutProjectDir,
                  file_types::getExtension(file_types::TY_SwiftSourceInfoFile));
  llvm::SmallString<128> pathWithProjectDir = pathWithoutProjectDir.str();
  StringRef fileName = llvm::sys::path::filename(pathWithoutProjectDir);
  llvm::sys::path::remove_filename(pathWithProjectDir);
  llvm::sys::path::append(pathWithProjectDir, "Project");
  llvm::sys::path::append(pathWithProjectDir, fileName);
  if (auto sourceInfoFileOrErr = swift::vfs::getFileOrSTDIN(getFileSystem(),
                                                            pathWithProjectDir))
    return std::move(*sourceInfoFileOrErr);
  if (auto sourceInfoFileOrErr = swift::vfs::getFileOrSTDIN(getFileSystem(),
                                                            pathWithoutProjectDir))
    return std::move(*sourceInfoFileOrErr);
  return std::nullopt;
}

std::optional<std::unique_ptr<llvm::MemoryBuffer>>
CompilerInstance::openModuleDoc(const InputFile &input) {
  llvm::SmallString<128> moduleDocFilePath(input.getFileName());
  llvm::sys::path::replace_extension(
      moduleDocFilePath,
      file_types::getExtension(file_types::TY_SwiftModuleDocFile));
  using FileOrError = llvm::ErrorOr<std::unique_ptr<llvm::MemoryBuffer>>;
  FileOrError moduleDocFileOrErr =
      swift::vfs::getFileOrSTDIN(getFileSystem(), moduleDocFilePath);
  if (moduleDocFileOrErr)
    return std::move(*moduleDocFileOrErr);

  if (moduleDocFileOrErr.getError() == std::errc::no_such_file_or_directory)
    return std::unique_ptr<llvm::MemoryBuffer>();

  Diagnostics.diagnose(SourceLoc(), diag::error_open_input_file,
                       moduleDocFilePath,
                       moduleDocFileOrErr.getError().message());
  return std::nullopt;
}

/// Enable Swift concurrency on a per-target basis
static bool shouldImportConcurrencyByDefault(const llvm::Triple &target) {
  if (target.isOSDarwin())
    return true;
  if (target.isOSWindows())
    return true;
  if (target.isOSLinux())
    return true;
#if SWIFT_IMPLICIT_CONCURRENCY_IMPORT
  if (target.isOSWASI())
    return true;
  if (target.isOSOpenBSD())
    return true;
  if (target.isOSFreeBSD())
    return true;
#endif
  return false;
}

bool CompilerInvocation::shouldImportSwiftConcurrency() const {
  return shouldImportConcurrencyByDefault(getLangOptions().Target) &&
      !getLangOptions().DisableImplicitConcurrencyModuleImport &&
      getFrontendOptions().InputMode !=
        FrontendOptions::ParseInputMode::SwiftModuleInterface;
}

bool CompilerInvocation::shouldImportSwiftStringProcessing() const {
  return getLangOptions().EnableExperimentalStringProcessing &&
      !getLangOptions().DisableImplicitStringProcessingModuleImport &&
      getFrontendOptions().InputMode !=
        FrontendOptions::ParseInputMode::SwiftModuleInterface;
}

bool CompilerInvocation::shouldImportCxx() const {
  // C++ Interop is disabled
  if (!getLangOptions().EnableCXXInterop)
    return false;
  // Avoid C++ stdlib when building Swift stdlib
  if (getImplicitStdlibKind() == ImplicitStdlibKind::Builtin)
    return false;
  // Avoid importing Cxx when building Cxx itself
  if (getFrontendOptions().ModuleName == CXX_MODULE_NAME)
    return false;
  // Cxx cannot be imported when Library evolution is enabled
  if (getLangOptions().hasFeature(Feature::LibraryEvolution))
    return false;
  // Implicit import of Cxx is disabled
  if (getLangOptions().DisableImplicitCxxModuleImport)
    return false;

  return true;
}

/// Implicitly import the SwiftOnoneSupport module in non-optimized
/// builds. This allows for use of popular specialized functions
/// from the standard library, which makes the non-optimized builds
/// execute much faster.
bool CompilerInvocation::shouldImportSwiftONoneSupport() const {
  if (getImplicitStdlibKind() != ImplicitStdlibKind::Stdlib)
    return false;
  if (getSILOptions().shouldOptimize())
    return false;
  if (LangOpts.hasFeature(Feature::Embedded))
    return false;

  // If we are not executing an action that has a dependency on
  // SwiftOnoneSupport, don't load it.
  //
  // FIXME: Knowledge of SwiftOnoneSupport loading in the Frontend is a layering
  // violation. However, SIL currently does not have a way to express this
  // dependency itself for the benefit of autolinking.  In the mean time, we
  // will be conservative and say that actions like -emit-silgen and
  // -emit-sibgen - that don't really involve the optimizer - have a
  // strict dependency on SwiftOnoneSupport.
  //
  // This optimization is disabled by -track-system-dependencies to preserve
  // the explicit dependency.
  const auto &options = getFrontendOptions();
  return options.shouldTrackSystemDependencies() ||
         FrontendOptions::doesActionGenerateSIL(options.RequestedAction);
}

void CompilerInstance::verifyImplicitConcurrencyImport() {
  if (Invocation.shouldImportSwiftConcurrency() &&
      !canImportSwiftConcurrency()) {
    Diagnostics.diagnose(SourceLoc(),
                         diag::warn_implicit_concurrency_import_failed);
  }
}

bool CompilerInstance::canImportSwiftConcurrency() const {
  ImportPath::Module::Builder builder(
      getASTContext().getIdentifier(SWIFT_CONCURRENCY_NAME));
  auto modulePath = builder.get();
  return getASTContext().testImportModule(modulePath);
}

bool CompilerInstance::canImportSwiftConcurrencyShims() const {
  ImportPath::Module::Builder builder(
      getASTContext().getIdentifier(SWIFT_CONCURRENCY_SHIMS_NAME));
  auto modulePath = builder.get();
  return getASTContext().testImportModule(modulePath);
}

void CompilerInstance::verifyImplicitStringProcessingImport() {
  if (Invocation.shouldImportSwiftStringProcessing() &&
      !canImportSwiftStringProcessing()) {
    Diagnostics.diagnose(SourceLoc(),
                         diag::warn_implicit_string_processing_import_failed);
  }
}

bool CompilerInstance::canImportSwiftStringProcessing() const {
  ImportPath::Module::Builder builder(
      getASTContext().getIdentifier(SWIFT_STRING_PROCESSING_NAME));
  auto modulePath = builder.get();
  return getASTContext().testImportModule(modulePath);
}

bool CompilerInstance::canImportCxx() const {
  ImportPath::Module::Builder builder(
      getASTContext().getIdentifier(CXX_MODULE_NAME));
  auto modulePath = builder.get();
  return getASTContext().testImportModule(modulePath);
}

bool CompilerInstance::canImportCxxShim() const {
  ImportPath::Module::Builder builder(
      getASTContext().getIdentifier(CXX_SHIM_NAME));
  auto modulePath = builder.get();
  // Currently, Swift interfaces are not to expose their
  // C++ dependencies. Which means that when scanning them we should not
  // bring in such dependencies, including CxxShims.
  return getASTContext().testImportModule(modulePath) &&
         !Invocation.getFrontendOptions()
              .InputsAndOutputs.hasModuleInterfaceOutputPath() &&
         !Invocation.getFrontendOptions()
              .DependencyScanningSubInvocation;
}

bool CompilerInstance::supportCaching() const {
  if (!Invocation.getCASOptions().EnableCaching)
    return false;

  return FrontendOptions::supportCompilationCaching(
      Invocation.getFrontendOptions().RequestedAction);
}

bool CompilerInstance::downgradeInterfaceVerificationErrors() const {
  auto &FrontendOpts = Invocation.getFrontendOptions();
  if (Context->blockListConfig.hasBlockListAction(FrontendOpts.ModuleName,
                                             BlockListKeyKind::ModuleName,
                        BlockListAction::DowngradeInterfaceVerificationFailure)) {
    Context->Diags.diagnose(SourceLoc(), diag::interface_block_listed_broken,
                            FrontendOpts.ModuleName);
    return true;
  }
  return FrontendOpts.DowngradeInterfaceVerificationError;
}

ImplicitImportInfo CompilerInstance::getImplicitImportInfo() const {
  auto &frontendOpts = Invocation.getFrontendOptions();

  ImplicitImportInfo imports;
  imports.StdlibKind = Invocation.getImplicitStdlibKind();

  auto pushImport = [&](StringRef moduleStr,
                        ImportOptions options = ImportOptions()) {
    ImportPath::Builder importPath(Context->getIdentifier(moduleStr));
    UnloadedImportedModule import(importPath.copyTo(*Context),
                                  /*isScoped=*/false);
    imports.AdditionalUnloadedImports.emplace_back(
        import, SourceLoc(), options);
  };

  for (auto &moduleStrAndTestable : frontendOpts.getImplicitImportModuleNames()) {
    pushImport(moduleStrAndTestable.first,
               moduleStrAndTestable.second ? ImportFlags::Testable
                                           : ImportOptions());
  }

  if (Invocation.shouldImportSwiftONoneSupport()) {
    pushImport(SWIFT_ONONE_SUPPORT);
  }

  // FIXME: The canImport check is required for compatibility
  // with older SDKs. Longer term solution is to have the driver make
  // the decision on the implicit import: rdar://76996377
  if (Invocation.shouldImportSwiftConcurrency()) {
    switch (imports.StdlibKind) {
    case ImplicitStdlibKind::Builtin:
    case ImplicitStdlibKind::None:
      break;

    case ImplicitStdlibKind::Stdlib:
      if (canImportSwiftConcurrency())
        pushImport(SWIFT_CONCURRENCY_NAME);
      if (canImportSwiftConcurrencyShims())
        pushImport(SWIFT_CONCURRENCY_SHIMS_NAME);
      break;
    }
  }

  if (Invocation.shouldImportSwiftStringProcessing()) {
    switch (imports.StdlibKind) {
    case ImplicitStdlibKind::Builtin:
    case ImplicitStdlibKind::None:
      break;

    case ImplicitStdlibKind::Stdlib:
      if (canImportSwiftStringProcessing())
        pushImport(SWIFT_STRING_PROCESSING_NAME);
      break;
    }
  }

  if (Invocation.getLangOptions().EnableCXXInterop) {
    if (Invocation.shouldImportCxx() && canImportCxx())
      pushImport(CXX_MODULE_NAME);
    if (canImportCxxShim())
      pushImport(CXX_SHIM_NAME, {ImportFlags::ImplementationOnly});
  }

  imports.ShouldImportUnderlyingModule = frontendOpts.ImportUnderlyingModule;
  if (frontendOpts.ModuleHasBridgingHeader) {
    if (frontendOpts.ImplicitObjCPCHPath.empty())
      imports.BridgingHeaderPath = frontendOpts.ImplicitObjCHeaderPath;
    else
      imports.BridgingHeaderPath = frontendOpts.ImplicitObjCPCHPath;
  }
  return imports;
}

static std::optional<SourceFileKind>
tryMatchInputModeToSourceFileKind(FrontendOptions::ParseInputMode mode) {
  switch (mode) {
  case FrontendOptions::ParseInputMode::SwiftLibrary:
      // A Swift file in -parse-as-library mode is a library file.
    return SourceFileKind::Library;
  case FrontendOptions::ParseInputMode::SIL:
      // A Swift file in -parse-sil mode is a SIL file.
    return SourceFileKind::SIL;
  case FrontendOptions::ParseInputMode::SwiftModuleInterface:
    return SourceFileKind::Interface;
  case FrontendOptions::ParseInputMode::Swift:
    return SourceFileKind::Main;
  }
  llvm::outs() << (unsigned)mode;
  llvm_unreachable("Unhandled input parsing mode!");
}

SourceFile *
CompilerInstance::computeMainSourceFileForModule(ModuleDecl *mod) const {
  // Swift libraries cannot have a 'main'.
  const auto &FOpts = getInvocation().getFrontendOptions();
  const auto &Inputs = FOpts.InputsAndOutputs.getAllInputs();
  if (FOpts.InputMode == FrontendOptions::ParseInputMode::SwiftLibrary) {
    return nullptr;
  }

  // Try to pull out a file called 'main.swift'.
  auto MainInputIter =
      std::find_if(Inputs.begin(), Inputs.end(), [](const InputFile &input) {
        return input.getType() == file_types::TY_Swift &&
               llvm::sys::path::filename(input.getFileName()) == "main.swift";
      });

  std::optional<unsigned> MainBufferID = std::nullopt;
  if (MainInputIter != Inputs.end()) {
    MainBufferID =
        getSourceMgr().getIDForBufferIdentifier(MainInputIter->getFileName());
  } else if (InputSourceCodeBufferIDs.size() == 1) {
    // Barring that, just nominate a single Swift file as the main file.
    MainBufferID.emplace(InputSourceCodeBufferIDs.front());
  }

  if (!MainBufferID.has_value()) {
    return nullptr;
  }

  auto SFK = tryMatchInputModeToSourceFileKind(FOpts.InputMode);
  if (!SFK.has_value()) {
    return nullptr;
  }

  return createSourceFileForMainModule(mod, *SFK,
                                       *MainBufferID, /*isMainBuffer*/true);
}

bool CompilerInstance::createFilesForMainModule(
    ModuleDecl *mod, SmallVectorImpl<FileUnit *> &files) const {
  // Try to pull out the main source file, if any. This ensures that it
  // is at the start of the list of files.
  std::optional<unsigned> MainBufferID = std::nullopt;
  if (SourceFile *mainSourceFile = computeMainSourceFileForModule(mod)) {
    MainBufferID = mainSourceFile->getBufferID();
    files.push_back(mainSourceFile);
  }

  // If we have partial modules to load, do so now, bailing if any failed to
  // load.
  if (!PartialModules.empty()) {
    if (loadPartialModulesAndImplicitImports(mod, files))
      return true;
  }

  // Finally add the library files.
  // FIXME: This is the only demand point for InputSourceCodeBufferIDs. We
  // should compute this list of source files lazily.
  for (auto BufferID : InputSourceCodeBufferIDs) {
    // Skip the main buffer, we've already handled it.
    if (BufferID == MainBufferID)
      continue;

    auto *libraryFile =
        createSourceFileForMainModule(mod, SourceFileKind::Library, BufferID);
    files.push_back(libraryFile);
  }
  return false;
}

static void configureAvailabilityDomains(const ASTContext &ctx,
                                         const FrontendOptions &opts,
                                         ModuleDecl *mainModule) {
  llvm::SmallDenseMap<Identifier, const CustomAvailabilityDomain *> domainMap;
  auto createAndInsertDomain = [&](const std::string &name,
                                   CustomAvailabilityDomain::Kind kind) {
    auto *domain = CustomAvailabilityDomain::get(name, kind, mainModule,
                                                 nullptr, nullptr, ctx);
    bool inserted = domainMap.insert({domain->getName(), domain}).second;
    ASSERT(inserted); // Domains must be unique.
  };

  for (auto enabled : opts.AvailabilityDomains.EnabledDomains)
    createAndInsertDomain(enabled, CustomAvailabilityDomain::Kind::Enabled);
  for (auto alwaysEnabled : opts.AvailabilityDomains.AlwaysEnabledDomains)
    createAndInsertDomain(alwaysEnabled,
                          CustomAvailabilityDomain::Kind::AlwaysEnabled);
  for (auto disabled : opts.AvailabilityDomains.DisabledDomains)
    createAndInsertDomain(disabled, CustomAvailabilityDomain::Kind::Disabled);
  for (auto dynamic : opts.AvailabilityDomains.DynamicDomains)
    createAndInsertDomain(dynamic, CustomAvailabilityDomain::Kind::Dynamic);

  // If we didn't see the UnicodeNormalization availability domain, set it
  // appropriately.
  if (domainMap.count(ctx.getIdentifier("UnicodeNormalization")) == 0) {
    if (ctx.LangOpts.hasFeature(Feature::Embedded)) {
      // Embedded Swift disables this domain by default.
      createAndInsertDomain("UnicodeNormalization",
                            CustomAvailabilityDomain::Kind::Enabled);
    } else {
      // Non-Embedded Swift always enables the Unicode tables.
      createAndInsertDomain("UnicodeNormalization",
                            CustomAvailabilityDomain::Kind::AlwaysEnabled);
    }
  }


  mainModule->setAvailabilityDomains(std::move(domainMap));
}

ModuleDecl *CompilerInstance::getMainModule() const {
  if (MainModule)
    return MainModule;

  Identifier ID = Context->getIdentifier(Invocation.getModuleName());
  MainModule = ModuleDecl::createMainModule(
      *Context, ID, getImplicitImportInfo(),
      [&](ModuleDecl *MainModule, auto addFile) {
    if (Invocation.getFrontendOptions().EnableTesting)
      MainModule->setTestingEnabled();
    if (Invocation.getFrontendOptions().EnablePrivateImports)
      MainModule->setPrivateImportsEnabled();
    if (Invocation.getFrontendOptions().EnableImplicitDynamic)
      MainModule->setImplicitDynamicEnabled();
    if (Invocation.getLangOptions().BypassResilienceChecks)
      MainModule->setBypassResilience();
    if (!Invocation.getFrontendOptions().ModuleABIName.empty()) {
      MainModule->setABIName(getASTContext().getIdentifier(
          Invocation.getFrontendOptions().ModuleABIName));
    }
    if (!Invocation.getLangOptions().PackageName.empty()) {
      auto pkgName = Invocation.getLangOptions().PackageName;
      MainModule->setPackageName(getASTContext().getIdentifier(pkgName));
    }
    if (!Invocation.getFrontendOptions().ExportAsName.empty()) {
      MainModule->setExportAsName(getASTContext().getIdentifier(
          Invocation.getFrontendOptions().ExportAsName));
    }
    if (!Invocation.getFrontendOptions().PublicModuleName.empty()) {
      MainModule->setPublicModuleName(getASTContext().getIdentifier(
          Invocation.getFrontendOptions().PublicModuleName));
    }
    if (Invocation.getLangOptions().hasFeature(Feature::LibraryEvolution))
      MainModule->setResilienceStrategy(ResilienceStrategy::Resilient);
    if (Invocation.getLangOptions().isLanguageModeAtLeast(LanguageMode::v6))
      MainModule->setIsConcurrencyChecked(true);
    if (Invocation.getLangOptions().EnableCXXInterop &&
        Invocation.getLangOptions()
            .RequireCxxInteropToImportCxxInteropModule)
      MainModule->setHasCxxInteroperability();
    if (Invocation.getLangOptions().EnableCXXInterop)
      MainModule->setCXXStdlibKind(Invocation.getLangOptions().CXXStdlib);
    if (Invocation.getLangOptions().AllowNonResilientAccess)
      MainModule->setAllowNonResilientAccess();
    if (Invocation.getSILOptions().EnableSerializePackage)
      MainModule->setSerializePackageEnabled();
    if (Invocation.getLangOptions().hasFeature(Feature::StrictMemorySafety))
      MainModule->setStrictMemorySafety(true);
    if (Invocation.getLangOptions().hasFeature(Feature::Embedded)) {
      bool isImplementation =
          Invocation.getLangOptions().hasFeature(Feature::DeferredCodeGen);
      MainModule->setCodeGenerationModel(
          isImplementation ? CodeGenerationModel::Implementation
                           : CodeGenerationModel::Inlinable);
    } else {
      MainModule->setCodeGenerationModel(CodeGenerationModel::Interface);
    }
    if (Invocation.getSILOptions().CMOMode ==
          CrossModuleOptimizationMode::Aggressive ||
        Invocation.getSILOptions().CMOMode ==
          CrossModuleOptimizationMode::Everything) {
      MainModule->setAggressiveCMOEnabled(true);
    }
    configureAvailabilityDomains(getASTContext(),
                                 Invocation.getFrontendOptions(), MainModule);

    if (!Invocation.getFrontendOptions()
             .SwiftInterfaceCompilerVersion.empty()) {
      auto compilerVersion =
          Invocation.getFrontendOptions().SwiftInterfaceCompilerVersion;
      MainModule->setSwiftInterfaceCompilerVersion(compilerVersion);
    }

    // Register the main module with the AST context.
    Context->addLoadedModule(MainModule);
    Context->MainModule = MainModule;

    // Create and add the module's files.
    SmallVector<FileUnit *, 16> files;
    if (!createFilesForMainModule(MainModule, files)) {
      for (auto *file : files)
        addFile(file);
    } else {
      // If we failed to load a partial module, mark the main module as having
      // "failed to load", as it will contain no files. Note that we don't try
      // to add any of the successfully loaded partial modules. This ensures
      // that we don't encounter cases where we try to resolve a cross-reference
      // into a partial module that failed to load.
      MainModule->setFailedToLoad();
    }
  });
  return MainModule;
}

void CompilerInstance::setMainModule(ModuleDecl *newMod) {
  assert(newMod->isMainModule());
  MainModule = newMod;
  Context->addLoadedModule(newMod);
  Context->MainModule = newMod;
}

bool CompilerInstance::performParseAndResolveImportsOnly() {
  FrontendStatsTracer tracer(getStatsReporter(), "parse-and-resolve-imports");

  // NOTE: Do not add new logic to this function, use the request evaluator to
  // lazily evaluate instead. Once the below computations are requestified we
  // ought to be able to remove this function.

  // Resolve imports for all the source files in the module.
  auto *mainModule = getMainModule();
  performImportResolution(mainModule);

  bindExtensions(*mainModule);
  return Context->hadError();
}

static std::chrono::steady_clock::time_point forkTraceStart = std::chrono::steady_clock::now();
static unsigned forkTraceWorker = 0;
static size_t forkTraceFiles = 0;
static double forkTraceSecs() {
  return std::chrono::duration<double>(std::chrono::steady_clock::now() -
                                       forkTraceStart).count();
}
int (*swift::ForkEmitModuleHook)(CompilerInstance &, llvm::StringRef) = nullptr;

static unsigned long long forkTraceInstructions() {
  struct rusage_info_v4 ru;
  if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&ru) == 0)
    return ru.ri_instructions;
  return 0;
}
static std::string forkTraceFile;
static void forkTraceAtExit() {
  struct rusage ru;
  ::getrusage(RUSAGE_SELF, &ru);
  double cpu = ru.ru_utime.tv_sec + ru.ru_utime.tv_usec / 1e6;
  ::fprintf(stderr, "[fork-trace] worker %u files %zu done at %.2fs (user cpu incl parent %.2fs) instructions %llu%s%s\n",
            forkTraceWorker, forkTraceFiles, forkTraceSecs(), cpu, forkTraceInstructions(),
            forkTraceFile.empty() ? "" : " file ", forkTraceFile.c_str());
}

/// SWIFT_FORK_COSTS=<file>: lines of "<cost> <source path>" (e.g. the
/// instructions one worker took for that file alone, from SWIFT_FORK_PER_FILE
/// with SWIFT_FORK_TRACE). Workers are balanced on these costs; files not
/// listed are costed by size, scaled by the listed files' cost per byte.
static llvm::StringMap<double> loadForkCosts() {
  llvm::StringMap<double> costs;
  const char *path = ::getenv("SWIFT_FORK_COSTS");
  if (!path)
    return costs;
  auto buffer = llvm::MemoryBuffer::getFile(path);
  if (!buffer)
    return costs;
  llvm::StringRef rest = (*buffer)->getBuffer();
  while (!rest.empty()) {
    auto [line, tail] = rest.split('\n');
    rest = tail;
    auto [cost, file] = line.trim().split(' ');
    double value = 0;
    if (!file.empty() && !cost.getAsDouble(value))
      costs[file.trim()] = value;
  }
  return costs;
}

// Level 1: every declaration's signature. Level 2: types, stored
// properties and protocol requirements only, leaving function signatures
// to the workers that need them.
static unsigned precheckLevel = 1;
static void precheckDeclSignatures(Decl *D) {
  if (auto *VD = dyn_cast<ValueDecl>(D)) {
    bool shape = isa<TypeDecl>(VD) ||
                 isa<ProtocolDecl>(VD->getDeclContext()) ||
                 (isa<VarDecl>(VD) && cast<VarDecl>(VD)->hasStorage());
    // Level 3: like 1, but skip private and fileprivate members that do
    // not shape a type: only the worker owning that file can use them.
    bool want = precheckLevel == 1 || shape ||
                (precheckLevel == 3 &&
                 VD->getFormalAccess() >= AccessLevel::Internal);
    if (want)
      (void)VD->getInterfaceType();
  }
  if (auto *IDC = dyn_cast<IterableDeclContext>(D))
    for (auto *member : IDC->getMembers())
      precheckDeclSignatures(member);
}

void CompilerInstance::forkPrimaryWorkersIfRequested() {
  const char *env = ::getenv("SWIFT_FORK_WORKERS");
  if (!env || isWholeModuleCompilation())
    return;
  unsigned workers = (unsigned)::atoi(env);
  std::vector<SourceFile *> primaries(getPrimarySourceFiles().begin(),
                                      getPrimarySourceFiles().end());
  if (workers > primaries.size())
    workers = primaries.size();
  if (workers < 2 && !((::getenv("SWIFT_FORK_EMIT_MODULE") || ::getenv("SWIFT_FORK_EMIT_PARTS")) && ForkEmitModuleHook))
    return;

  bool trace = ::getenv("SWIFT_FORK_TRACE");
  fork_shared::phaseMark("imports resolved");
  if (trace)
    ::fprintf(stderr, "[fork-trace] imports resolved at %.2fs\n", forkTraceSecs());
  if (const char *level = ::getenv("SWIFT_FORK_PRECHECK")) {
    precheckLevel = ::atoi(level) >= 2 && ::atoi(level) <= 3 ? ::atoi(level) : 1;
    FrontendStatsTracer tracer(getStatsReporter(), "fork-precheck");
    forEachSourceFile([&](SourceFile &SF) {
      for (auto *D : SF.getTopLevelDecls())
        precheckDeclSignatures(D);
      return false;
    });
  }

  if (trace)
    ::fprintf(stderr, "[fork-trace] precheck done at %.2fs parent-instructions %llu\n", forkTraceSecs(), forkTraceInstructions());
  // Longest-first onto the least loaded worker, by source size.
  auto &SM = getSourceMgr();
  std::vector<std::pair<size_t, SourceFile *>> sized;
  for (auto *SF : primaries)
    sized.push_back({SM.getEntireTextForBuffer(SF->getBufferID()).size(), SF});
  if (auto costs = loadForkCosts(); !costs.empty()) {
    double knownCost = 0, knownSize = 0;
    std::vector<double> cost(sized.size(), -1);
    for (size_t i = 0; i < sized.size(); ++i) {
      auto found = costs.find(sized[i].second->getFilename());
      if (found == costs.end())
        continue;
      cost[i] = found->second;
      knownCost += found->second;
      knownSize += sized[i].first;
    }
    double perByte = knownSize > 0 ? knownCost / knownSize : 1;
    for (size_t i = 0; i < sized.size(); ++i)
      sized[i].first = size_t((cost[i] >= 0 ? cost[i] : sized[i].first * perByte) / 1000);
  }
  std::stable_sort(sized.begin(), sized.end(),
                   [](auto &a, auto &b) { return a.first > b.first; });
  std::vector<size_t> load(workers, 0);
  std::vector<std::vector<SourceFile *>> share(workers);
  for (auto &entry : sized) {
    unsigned best = 0;
    for (unsigned w = 1; w < workers; ++w)
      if (load[w] < load[best])
        best = w;
    load[best] += entry.first;
    share[best].push_back(entry.second);
  }

  llvm::outs().flush();
  llvm::errs().flush();

  auto becomeWorker = [&](unsigned w, ArrayRef<SourceFile *> files) {
    fork_shared::phaseMark("worker start");
    llvm::SmallPtrSet<SourceFile *, 16> mine(files.begin(), files.end());
    if (trace) {
      forkTraceWorker = w;
      forkTraceFiles = files.size();
      if (files.size() == 1)
        forkTraceFile = files[0]->getFilename().str();
      ::atexit(forkTraceAtExit);
    }
    std::vector<std::string> jobPrimaries;
    for (auto *SF : primaries)
      jobPrimaries.push_back(SF->getFilename().str());
    fork_shared::setForkJobPrimaries(jobPrimaries);
    PrimaryBufferIDs.clear();
    for (auto *SF : primaries) {
      bool keep = mine.count(SF);
      SF->setIsPrimary(keep);
      if (keep)
        PrimaryBufferIDs.insert(SF->getBufferID());
    }
    Context->evaluator.clearCachedOutput(
        PrimarySourceFilesRequest{getMainModule()});
    if (auto *registry = Context->getPluginLoader().getRegistry())
      registry->detachAfterFork();
    if (auto *stats = getStatsReporter())
      stats->appendToFilenamesForFork(w);
    if (const char *n = ::getenv("SWIFT_FORK_WORKER_NICE"))
      ::setpriority(PRIO_PROCESS, 0, ::atoi(n));
  };

  if (::getenv("SWIFT_FORK_SHARE_HELPERS"))
    fork_shared::createHelperTable(1u << 22);

  // SWIFT_FORK_EMIT_PARTS="<files list>=<part module>,...": one forked
  // emitter per interface part (see SWIFT_PART_FILES), else one for the module.
  std::vector<std::pair<std::string, std::string>> emitJobs;
  if (const char *parts = ::getenv("SWIFT_FORK_EMIT_PARTS")) {
    llvm::SmallVector<llvm::StringRef, 8> items;
    llvm::StringRef(parts).split(items, ',', -1, false);
    for (auto item : items) {
      auto [list, path] = item.split('=');
      emitJobs.push_back({list.str(), path.str()});
    }
  } else if (const char *path = ::getenv("SWIFT_FORK_EMIT_MODULE")) {
    emitJobs.push_back({"", path});
  }
  std::vector<pid_t> emitters;
  for (unsigned e = 0; e < emitJobs.size() && ForkEmitModuleHook; ++e) {
    const char *emitPath = emitJobs[e].second.c_str();
    pid_t emitter = ::fork();
    if (emitter > 0)
      emitters.push_back(emitter);
    if (emitter == 0) {
      if (!emitJobs[e].first.empty())
        fork_shared::setPartFiles(emitJobs[e].first.c_str());
      fork_shared::phaseMark("emitter start");
      if (auto *registry = Context->getPluginLoader().getRegistry())
        registry->detachAfterFork();
      if (auto *stats = getStatsReporter())
        stats->appendToFilenamesForFork(9999 + e);
      if (trace) {
        forkTraceWorker = 9999 + e;
        forkTraceFiles = primaries.size();
        ::atexit(forkTraceAtExit);
      }
      typeCheckForForkedModuleEmission(primaries);
      int rc = Context->hadError() ? 1 : ForkEmitModuleHook(*this, emitPath);
      llvm::outs().flush();
      llvm::errs().flush();
      ::exit(rc);
    }
  }


  int failed = 0;
  auto reap = [&](pid_t pid) {
    int status = 0;
    pid_t got;
    while ((got = ::waitpid(pid, &status, 0)) < 0 && errno == EINTR) {}
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0)
      failed = WIFEXITED(status) ? WEXITSTATUS(status) : 1;
  };

  if (::getenv("SWIFT_FORK_PER_FILE")) {
    // One child per primary, largest first, at most `workers` at a time.
    unsigned running = 0, index = 0;
    for (auto &entry : sized) {
      if (running == workers) {
        reap(-1);
        --running;
      }
      pid_t pid = ::fork();
      if (pid == 0) {
        SourceFile *one[] = {entry.second};
        becomeWorker(index, one);
        return;
      }
      if (pid < 0) {
        ::perror("fork");
        ::_exit(1);
      }
      ++running;
      ++index;
    }
    while (running--)
      reap(-1);
    for (pid_t e : emitters)
      reap(e);
    ::_exit(failed);
  }

  std::vector<pid_t> children;
  for (unsigned w = 0; w < workers; ++w) {
    pid_t pid = ::fork();
    if (pid == 0) {
      becomeWorker(w, share[w]);
      return;
    }
    if (pid < 0) {
      ::perror("fork");
      ::_exit(1);
    }
    children.push_back(pid);
  }
  for (pid_t pid : children)
    reap(pid);
  for (pid_t e : emitters)
    reap(e);
  ::_exit(failed);
}

namespace {
struct BodySkipOpener : AbstractFunctionDecl {
  using AbstractFunctionDecl::setBodySkippedStatus;
  using AbstractFunctionDecl::BodySkippedStatus;
};
} // namespace
static void (AbstractFunctionDecl::*resetSkip)(
    AbstractFunctionDecl::BodySkippedStatus) =
    &BodySkipOpener::setBodySkippedStatus;

namespace {
/// One function body of a primary file, for edit-loop reuse.
struct ReuseItem {
  AbstractFunctionDecl *fn;
  StringRef body;
  StringRef head;
};
} // namespace

/// Every function body written in \p SF (not inside another body), in source
/// order, and the hash of the file with those bodies taken out.
static uint64_t collectReuseItems(SourceFile &SF, unsigned bufferID,
                                  std::vector<ReuseItem> &items) {
  auto &SM = SF.getASTContext().SourceMgr;
  StringRef text = SM.getEntireTextForBuffer(bufferID);
  const char *base = text.data();
  auto textOf = [&](SourceLoc start, SourceLoc end) -> StringRef {
    if (start.isInvalid() || end.isInvalid())
      return {};
    const char *b = (const char *)start.getOpaquePointerValue();
    const char *e = (const char *)Lexer::getLocForEndOfToken(SM, end)
                        .getOpaquePointerValue();
    if (b < base || e > base + text.size() || e < b)
      return {};
    return StringRef(b, e - b);
  };
  auto addFunction = [&](AbstractFunctionDecl *AFD, SourceLoc headStart) {
    SourceRange range = AFD->getBodySourceRange();
    StringRef body = textOf(range.Start, range.End);
    if (body.empty())
      return;
    items.push_back({AFD, body, textOf(headStart, range.Start)});
  };
  std::function<void(Decl *)> walk = [&](Decl *D) {
    if (D->isImplicit())
      return;
    if (auto *AFD = dyn_cast<AbstractFunctionDecl>(D))
      if (!isa<AccessorDecl>(AFD))
        addFunction(AFD, AFD->getStartLoc());
    if (auto *ASD = dyn_cast<AbstractStorageDecl>(D))
      for (auto *accessor : ASD->getAllAccessors())
        if (!accessor->isImplicit() ||
            accessor->getBodySourceRange().isValid())
          addFunction(accessor, ASD->getStartLoc());
    if (auto *IDC = dyn_cast<IterableDeclContext>(D))
      for (auto *member : IDC->getParsedMembers())
        walk(member);
  };
  for (auto *D : SF.getTopLevelDecls())
    walk(D);
  llvm::sort(items, [](const ReuseItem &a, const ReuseItem &b) {
    return a.body.data() < b.body.data();
  });
  std::string skeleton;
  const char *cursor = base;
  std::vector<ReuseItem> outer;
  for (auto &item : items) {
    if (item.body.data() < cursor)
      continue; // nested inside an earlier body (accessor of a local var)
    skeleton.append(cursor, item.body.data());
    skeleton += "{}";
    cursor = item.body.data() + item.body.size();
    outer.push_back(item);
  }
  skeleton.append(cursor, base + text.size());
  items = std::move(outer);
  return llvm::xxh3_64bits(skeleton);
}

/// Whether a body may define something only this file can see, so it must be
/// checked even when unchanged: private symbols (unless the module is built
/// with private imports), opaque result types (unless implicit dynamic
/// replacement keeps them opaque), local types, observers, actor inits.
static bool reuseItemDefinesSomething(const ReuseItem &item) {
  StringRef head = item.head;
  auto *AFD = item.fn;
  for (size_t at = head.find("some"); at != StringRef::npos;
       at = head.find("some", at + 4)) {
    bool startsWord = at == 0 || !(isalnum(head[at - 1]) || head[at - 1] == '_');
    bool endsWord = at + 4 >= head.size() ||
                    !(isalnum(head[at + 4]) || head[at + 4] == '_');
    if (startsWord && endsWord &&
        !AFD->getModuleContext()->isImplicitDynamicEnabled())
      return true;
  }
  if (auto *accessor = dyn_cast<AccessorDecl>(AFD))
    if (accessor->getAccessorKind() == AccessorKind::DidSet ||
        accessor->getAccessorKind() == AccessorKind::WillSet)
      return true;
  if (auto *ctor = dyn_cast<ConstructorDecl>(AFD))
    if (auto *nominal = ctor->getParent()->getSelfNominalTypeDecl())
      if (nominal->isAnyActor())
        return true;
  if (AFD->hasNestedTypeDeclarations())
    return true;
  const ValueDecl *owner = AFD;
  if (auto *accessor = dyn_cast<AccessorDecl>(AFD))
    owner = accessor->getStorage();
  return owner->getEffectiveAccess() < AccessLevel::Internal;
}

static void writeReuseHashes(StringRef path, uint64_t skeleton,
                             ArrayRef<uint64_t> hashes) {
  std::error_code ec;
  llvm::raw_fd_ostream out(path, ec);
  out << llvm::format_hex_no_prefix(skeleton, 16) << "\n";
  for (uint64_t h : hashes)
    out << llvm::format_hex_no_prefix(h, 16) << "\n";
}

/// Reads what writeReuseHashes wrote; false if there is nothing to read.
static bool readReuseHashes(StringRef path, uint64_t &skeleton,
                            std::vector<uint64_t> &hashes) {
  auto buffer = llvm::MemoryBuffer::getFile(path);
  if (!buffer)
    return false;
  SmallVector<StringRef, 64> lines;
  (*buffer)->getBuffer().split(lines, '\n', -1, false);
  for (size_t i = 0; i < lines.size(); ++i) {
    uint64_t value = 0;
    if (lines[i].getAsInteger(16, value))
      return false;
    if (i == 0)
      skeleton = value;
    else
      hashes.push_back(value);
  }
  return !lines.empty();
}

/// The warm daemon's view of its primary file (SWIFT_REUSE_BASELINE with
/// SWIFT_WARM_SOCKET). The parent parses the file from a copy with room after
/// every body and checks every declaration with the bodies skipped. A child
/// writes each changed body into its room in place, so no other location
/// moves, and re-parses and checks only those bodies.
static struct {
  bool active = false;
  SourceFile *SF = nullptr;
  char *text = nullptr; // the parent's writable copy of the primary file
  uint64_t skeleton = 0;
  std::vector<AbstractFunctionDecl *> fns;
  std::vector<uint64_t> hashes;
  std::vector<bool> checked;
  std::vector<size_t> offsets, capacities;
  // The last text a request compiled (at first, the parked text) and where
  // its bodies are: a new edit is found by comparing against it.
  std::string lastText;
  std::vector<size_t> lastOffsets, lastSizes;
} WarmDecls;

static void setLastText(StringRef text, const std::vector<ReuseItem> &items) {
  WarmDecls.lastText = text.str();
  WarmDecls.lastOffsets.clear();
  WarmDecls.lastSizes.clear();
  for (auto &item : items) {
    WarmDecls.lastOffsets.push_back(item.body.data() - text.data());
    WarmDecls.lastSizes.push_back(item.body.size());
  }
}

/// An edit inside one body of the last text: its items, without parsing the
/// file. False when the edit reaches outside a single body.
static bool spliceEditedBody(ASTContext &ctx, unsigned bufferID,
                             std::vector<ReuseItem> &items,
                             uint64_t &skeleton) {
  if (::getenv("SWIFT_WARM_NO_SPLICE") || WarmDecls.lastText.empty())
    return false;
  StringRef now = ctx.SourceMgr.getEntireTextForBuffer(bufferID);
  StringRef last = WarmDecls.lastText;
  size_t prefix = 0, limit = std::min(now.size(), last.size());
  while (prefix < limit && now[prefix] == last[prefix])
    ++prefix;
  size_t suffix = 0;
  while (suffix < limit - prefix &&
         now[now.size() - 1 - suffix] == last[last.size() - 1 - suffix])
    ++suffix;
  size_t edited = WarmDecls.lastOffsets.size();
  if (prefix != now.size() || now.size() != last.size()) {
    // The changed text, [prefix, last.size() - suffix) of the last text, must
    // lie strictly inside one body's braces.
    for (size_t i = 0; i < WarmDecls.lastOffsets.size(); ++i) {
      size_t open = WarmDecls.lastOffsets[i];
      size_t close = open + WarmDecls.lastSizes[i] - 1;
      if (prefix > open && last.size() - suffix <= close) {
        edited = i;
        break;
      }
    }
    if (edited == WarmDecls.lastOffsets.size())
      return false;
  }
  ptrdiff_t delta = ptrdiff_t(now.size()) - ptrdiff_t(last.size());
  if (edited < WarmDecls.lastOffsets.size()) {
    // The edited body must still be one balanced pair of braces.
    size_t open = WarmDecls.lastOffsets[edited];
    size_t end = open + WarmDecls.lastSizes[edited] + delta;
    Lexer lexer(ctx.LangOpts, ctx.SourceMgr, bufferID, /*Diags=*/nullptr,
                LexerMode::Swift, HashbangMode::Disallowed,
                CommentRetentionMode::AttachToNextToken, unsigned(open),
                unsigned(end));
    Token tok;
    int depth = 0;
    bool closedEarly = false;
    const char *closedAt = nullptr;
    do {
      lexer.lex(tok);
      if (tok.is(tok::eof))
        break;
      if (closedAt)
        closedEarly = true;
      if (tok.isAny(tok::l_brace))
        ++depth;
      else if (tok.is(tok::r_brace) && --depth == 0)
        closedAt = tok.getText().data();
    } while (!closedEarly);
    if (closedEarly || !closedAt || closedAt != now.data() + end - 1)
      return false;
  }
  items.clear();
  for (size_t i = 0; i < WarmDecls.lastOffsets.size(); ++i) {
    size_t at = WarmDecls.lastOffsets[i], size = WarmDecls.lastSizes[i];
    StringRef body = i == edited ? now.substr(at, size + delta)
                     : i < edited ? now.substr(at, size)
                                  : now.substr(at + delta, size);
    items.push_back({WarmDecls.fns[i], body, StringRef()});
  }
  skeleton = WarmDecls.skeleton;
  return true;
}

/// Parses \p bufferID on its own, outside the main module.
static uint64_t scratchParse(ASTContext &ctx, unsigned bufferID,
                             std::vector<ReuseItem> &items) {
  auto *scratch = ModuleDecl::create(
      ctx.getIdentifier("__warm_scratch"), ctx,
      [&](ModuleDecl *M, auto addFile) {
        addFile(new (ctx) SourceFile(*M, SourceFileKind::Library, bufferID));
      });
  for (auto *unit : scratch->getFiles())
    if (auto *SF = dyn_cast<SourceFile>(unit))
      return collectReuseItems(*SF, bufferID, items);
  return 0;
}

/// Edit-loop reuse (SWIFT_REUSE_BASELINE), cold process: when nothing outside
/// function bodies changed in a primary file since the last compile, bodies
/// whose text is unchanged are not type-checked or emitted; the running image
/// keeps them. State lives in "<baseline>.sema": the skeleton hash, then one
/// body hash per function in source order.
static void skipUnchangedBodiesForReuse(SourceFile &SF) {
  const char *baselinePath = ::getenv("SWIFT_REUSE_BASELINE");
  if (!baselinePath || ::getenv("SWIFT_REUSE_NO_SEMA") || WarmDecls.active)
    return;
  std::vector<ReuseItem> items;
  uint64_t skeletonHash = collectReuseItems(SF, SF.getBufferID(), items);
  std::vector<uint64_t> bodyHashes;
  for (auto &item : items)
    bodyHashes.push_back(llvm::xxh3_64bits(item.body));
  std::string statePath = (Twine(baselinePath) + ".sema").str();
  uint64_t oldSkeleton = 0;
  std::vector<uint64_t> oldHashes;
  bool had = readReuseHashes(statePath, oldSkeleton, oldHashes);
  writeReuseHashes(statePath, skeletonHash, bodyHashes);
  if (!had || oldSkeleton != skeletonHash ||
      oldHashes.size() != bodyHashes.size())
    return;
  fork_shared::ReuseLocalTypes = !::getenv("SWIFT_REUSE_EMIT_TYPES");
  unsigned skipped = 0, checked = 0;
  for (size_t i = 0; i < items.size(); ++i) {
    if (bodyHashes[i] != oldHashes[i] || reuseItemDefinesSomething(items[i])) {
      ++checked;
      continue;
    }
    (items[i].fn->*resetSkip)(AbstractFunctionDecl::BodySkippedStatus::Skipped);
    ++skipped;
  }
  if (::getenv("SWIFT_REUSE_TRACE"))
    llvm::errs() << "[reuse] sema: skipped " << skipped << " bodies, checking "
                 << checked << "\n";
}

bool CompilerInstance::prepareWarmDeclDaemon() {
  bool trace = ::getenv("SWIFT_REUSE_TRACE");
  if (!::getenv("SWIFT_REUSE_BASELINE") || PrimaryBufferIDs.size() != 1 ||
      ::getenv("SWIFT_WARM_NO_DECLS") || MainModule) {
    if (trace)
      llvm::errs() << "[warm] declaration cache off\n";
    return false;
  }
  unsigned inputID = *PrimaryBufferIDs.begin();
  unsigned original = inputID;
  StringRef identifier = SourceMgr.getIdentifierForBuffer(original);
  // SWIFT_WARM_SOURCE: the text the running image was built from, which the
  // file on disk may already have moved past.
  if (const char *snapshot = ::getenv("SWIFT_WARM_SOURCE")) {
    auto buffer = llvm::MemoryBuffer::getFile(snapshot);
    if (!buffer) {
      llvm::errs() << "[warm] cannot read " << snapshot << "\n";
      return false;
    }
    original = SourceMgr.addNewSourceBuffer(std::move(*buffer));
  }
  std::vector<ReuseItem> items;
  WarmDecls.skeleton = scratchParse(*Context, original, items);
  setLastText(SourceMgr.getEntireTextForBuffer(original), items);
  // A copy of the file with room inside every body, before its closing
  // brace: an edited body then keeps the braces where the declarations
  // (accessor braces, storage and scope ranges) recorded them.
  StringRef text = SourceMgr.getEntireTextForBuffer(original);
  std::string padded;
  std::vector<size_t> offsets, capacities;
  const char *cursor = text.data();
  for (auto &item : items) {
    padded.append(cursor, item.body.data());
    offsets.push_back(padded.size());
    size_t room = std::max<size_t>(1024, item.body.size());
    capacities.push_back(item.body.size() + room);
    padded.append(item.body.begin(), item.body.end() - 1);
    padded.append(room, ' ');
    padded.push_back('}');
    cursor = item.body.data() + item.body.size();
  }
  padded.append(cursor, text.data() + text.size());
  auto copy = llvm::WritableMemoryBuffer::getNewUninitMemBuffer(
      padded.size(), identifier);
  memcpy(copy->getBufferStart(), padded.data(), padded.size());
  WarmDecls.text = copy->getBufferStart();
  unsigned bufferID = SourceMgr.addNewSourceBuffer(std::move(copy));
  PrimaryBufferIDs.clear();
  PrimaryBufferIDs.insert(bufferID);
  for (auto &id : InputSourceCodeBufferIDs)
    if (id == inputID)
      id = bufferID;

  performParseAndResolveImportsOnly();
  SourceFile *primary = nullptr;
  for (auto *unit : getMainModule()->getFiles())
    if (auto *SF = dyn_cast<SourceFile>(unit))
      if (SF->getBufferID() == bufferID)
        primary = SF;
  std::vector<ReuseItem> parsed;
  if (primary)
    (void)collectReuseItems(*primary, bufferID, parsed);
  bool same = primary && parsed.size() == items.size();
  for (size_t i = 0; same && i < parsed.size(); ++i)
    same = parsed[i].body.data() == WarmDecls.text + offsets[i] &&
           parsed[i].body.size() == capacities[i];
  if (!same) {
    llvm::errs() << "[warm] could not map the primary file's bodies\n";
    ::_exit(1);
  }
  for (size_t i = 0; i < parsed.size(); ++i) {
    bool check = reuseItemDefinesSomething(parsed[i]);
    WarmDecls.fns.push_back(parsed[i].fn);
    WarmDecls.hashes.push_back(llvm::xxh3_64bits(items[i].body));
    WarmDecls.checked.push_back(check);
    if (!check)
      (parsed[i].fn->*resetSkip)(
          AbstractFunctionDecl::BodySkippedStatus::Skipped);
  }
  WarmDecls.offsets = std::move(offsets);
  WarmDecls.capacities = std::move(capacities);
  performTypeChecking(*primary);
  WarmDecls.SF = primary;
  WarmDecls.active = true;
  if (trace)
    llvm::errs() << "[warm] checked the declarations of "
                 << primary->getFilename() << "; " << parsed.size()
                 << " bodies left for requests\n";
  return true;
}

void CompilerInstance::refreshWarmDiffBase() {
  if (!WarmDecls.active || ::getenv("SWIFT_WARM_NO_SPLICE"))
    return;
  auto file = llvm::MemoryBuffer::getFile(WarmDecls.SF->getFilename());
  if (!file || (*file)->getBuffer() == WarmDecls.lastText)
    return;
  unsigned bufferID = SourceMgr.addNewSourceBuffer(std::move(*file));
  std::vector<ReuseItem> items;
  if (scratchParse(*Context, bufferID, items) == WarmDecls.skeleton &&
      items.size() == WarmDecls.fns.size())
    setLastText(SourceMgr.getEntireTextForBuffer(bufferID), items);
}

int CompilerInstance::applyWarmDeclEdit(
    const CompilerInvocation &newInvocation) {
  Invocation.getFrontendOptions() = newInvocation.getFrontendOptions();
  Invocation.getIRGenOptions() = newInvocation.getIRGenOptions();
  Invocation.getSILOptions() = newInvocation.getSILOptions();
  SourceFile &SF = *WarmDecls.SF;
  bool trace = ::getenv("SWIFT_REUSE_TRACE");
  auto file = llvm::MemoryBuffer::getFile(SF.getFilename());
  if (!file)
    return 1;
  unsigned bufferID = SourceMgr.addNewSourceBuffer(std::move(*file));
  std::vector<ReuseItem> items;
  uint64_t skeleton = 0;
  bool spliced = spliceEditedBody(*Context, bufferID, items, skeleton);
  if (!spliced)
    skeleton = scratchParse(*Context, bufferID, items);
  if (skeleton != WarmDecls.skeleton || items.size() != WarmDecls.fns.size()) {
    if (trace)
      llvm::errs() << "[warm] declarations changed; restart the daemon\n";
    return 223;
  }
  std::string livePath =
      (Twine(::getenv("SWIFT_REUSE_BASELINE")) + ".warm").str();
  uint64_t liveSkeleton = 0;
  std::vector<uint64_t> live;
  if (!readReuseHashes(livePath, liveSkeleton, live) ||
      liveSkeleton != skeleton || live.size() != items.size())
    live = WarmDecls.hashes;
  std::vector<uint64_t> now;
  std::vector<bool> reparse, emit;
  for (size_t i = 0; i < items.size(); ++i) {
    uint64_t h = llvm::xxh3_64bits(items[i].body);
    now.push_back(h);
    emit.push_back(h != live[i]);
    bool stale = h != WarmDecls.hashes[i];
    reparse.push_back((emit[i] || WarmDecls.checked[i]) && stale);
    if (reparse[i] && items[i].body.size() > WarmDecls.capacities[i]) {
      if (trace)
        llvm::errs() << "[warm] a body outgrew its room; restart the daemon\n";
      return 223;
    }
  }
  unsigned reparsed = 0, emitted = 0;
  for (size_t i = 0; i < items.size(); ++i) {
    if (!reparse[i])
      continue;
    char *at = WarmDecls.text + WarmDecls.offsets[i];
    StringRef body = items[i].body;
    size_t capacity = WarmDecls.capacities[i];
    memcpy(at, body.data(), body.size() - 1);
    memset(at + body.size() - 1, ' ', capacity - body.size());
    at[capacity - 1] = '}';
    fork_shared::ReplaceOriginalBodyRange = true;
    WarmDecls.fns[i]->setBodyToBeReparsed(
        SourceRange(SourceLoc::getFromPointer(at),
                    SourceLoc::getFromPointer(at + capacity - 1)));
    fork_shared::ReplaceOriginalBodyRange = false;
    ++reparsed;
  }
  if (reparsed)
    SF.clearScope(); // rebuilt from the new bodies on the next lookup
  for (size_t i = 0; i < items.size(); ++i) {
    AbstractFunctionDecl *fn = WarmDecls.fns[i];
    if (emit[i]) {
      (fn->*resetSkip)(AbstractFunctionDecl::BodySkippedStatus::NotSkipped);
      fork_shared::noteEditedBody(fn);
      ++emitted;
    }
    if ((emit[i] && !WarmDecls.checked[i]) || reparse[i]) {
      auto *checked = fn->getTypecheckedBody();
      if (::getenv("SWIFT_WARM_DUMP") && emit[i] && checked) {
        llvm::errs() << "[warm] body " << i << " at "
                     << (const void *)(WarmDecls.text + WarmDecls.offsets[i])
                     << " parsed from "
                     << checked->getStartLoc().getOpaquePointerValue() << "\n";
        checked->dump(llvm::errs());
      }
    }
  }
  writeReuseHashes(livePath, skeleton, now);
  if (!emitted)
    fork_shared::noteEditedBody(nullptr);
  fork_shared::ReuseLocalTypes = !::getenv("SWIFT_REUSE_EMIT_TYPES");
  if (trace)
    llvm::errs() << "[warm] " << emitted << " of " << items.size()
                 << " bodies changed, " << reparsed << " re-parsed"
                 << (spliced ? ", file not parsed" : "") << "\n";
  return 0;
}

void CompilerInstance::typeCheckForForkedModuleEmission(
    llvm::ArrayRef<SourceFile *> primaries) {
  PrimaryBufferIDs.clear();
  for (auto *SF : primaries)
    SF->setIsPrimary(false);
  Context->evaluator.clearCachedOutput(
      PrimarySourceFilesRequest{getMainModule()});
  const_cast<TypeCheckerOptions &>(Context->TypeCheckerOpts).SkipFunctionBodies =
      FunctionBodySkipping::NonInlinableWithoutTypes;
  // The parent may already have decided "don't skip" for some bodies while
  // skipping was off; forget those decisions.
  std::function<void(Decl *)> forget = [&](Decl *D) {
    if (auto *AFD = dyn_cast<AbstractFunctionDecl>(D))
      (AFD->*resetSkip)(AbstractFunctionDecl::BodySkippedStatus::Unknown);
    if (auto *ASD = dyn_cast<AbstractStorageDecl>(D))
      for (auto *accessor : ASD->getAllAccessors())
        (accessor->*resetSkip)(
            AbstractFunctionDecl::BodySkippedStatus::Unknown);
    if (auto *IDC = dyn_cast<IterableDeclContext>(D))
      for (auto *member : IDC->getMembers())
        forget(member);
    D->visitAuxiliaryDecls([&](Decl *aux) { forget(aux); });
  };
  forEachSourceFile([&](SourceFile &SF) {
    for (auto *D : SF.getTopLevelDecls())
      forget(D);
    return false;
  });
  forEachSourceFile([&](SourceFile &SF) {
    if (fork_shared::inPart(SF.getFilename()))
      performTypeChecking(SF);
    return false;
  });
  // finishTypeChecking() visits primaries only, and there are none here.
  forEachSourceFile([&](SourceFile &SF) {
    if (fork_shared::inPart(SF.getFilename()))
      performWholeModuleTypeChecking(SF);
    loadDerivativeConfigurations(SF);
    return false;
  });
  handleOSLogStringSectionName(*getMainModule());
}

void CompilerInstance::performSema() {
  performParseAndResolveImportsOnly();
  forkPrimaryWorkersIfRequested();

  FrontendStatsTracer tracer(getStatsReporter(), "perform-sema");

  forEachFileToTypeCheck([&](SourceFile &SF) {
    if (SF.isPrimary())
      skipUnchangedBodiesForReuse(SF);
    performTypeChecking(SF);
    return false;
  });

  finishTypeChecking();
}

bool CompilerInstance::loadStdlibIfNeeded() {
  if (!FrontendOptions::doesActionRequireSwiftStandardLibrary(
          Invocation.getFrontendOptions().RequestedAction)) {
    return false;
  }
  // If we aren't expecting an implicit stdlib import, there's nothing to do.
  if (getImplicitImportInfo().StdlibKind != ImplicitStdlibKind::Stdlib)
    return false;

  FrontendStatsTracer tracer(getStatsReporter(), "load-stdlib");
  ModuleDecl *M = Context->getStdlibModule(/*loadIfAbsent*/ true);

  if (!M) {
    Diagnostics.diagnose(SourceLoc(), diag::error_stdlib_not_found,
                         Invocation.getTargetTriple());
    return true;
  }

  verifyImplicitConcurrencyImport();
  verifyImplicitStringProcessingImport();

  // If we failed to load, we should have already diagnosed.
  if (M->failedToLoad()) {
    assert(Diagnostics.hadAnyError() &&
           "stdlib module failed to load but nothing was diagnosed?");
    return true;
  }
  return false;
}

bool CompilerInstance::loadPartialModulesAndImplicitImports(
    ModuleDecl *mod, SmallVectorImpl<FileUnit *> &partialModules) const {
  assert(DefaultSerializedLoader && "Expected module loader in Compiler Instance");
  FrontendStatsTracer tracer(getStatsReporter(),
                             "load-partial-modules-and-implicit-imports");
  // Force loading implicit imports. This is currently needed to allow
  // deserialization to resolve cross references into bridging headers.
  // FIXME: Once deserialization loads all the modules it needs for cross
  // references, this can be removed.
  (void)mod->getImplicitImports();

  // Load in the partial modules.
  bool hadLoadError = false;
  for (auto &PM : PartialModules) {
    assert(PM.ModuleBuffer);
    auto *file = DefaultSerializedLoader->loadAST(
        *mod, /*diagLoc=*/SourceLoc(), /*moduleInterfacePath*/ "",
        /*moduleInterfaceSourcePath=*/"", std::move(PM.ModuleBuffer),
        std::move(PM.ModuleDocBuffer), std::move(PM.ModuleSourceInfoBuffer),
        /*isFramework*/ false);
    if (file) {
      partialModules.push_back(file);
    } else {
      hadLoadError = true;
    }
  }
  return hadLoadError;
}

bool CompilerInstance::forEachFileToTypeCheck(
    llvm::function_ref<bool(SourceFile &)> fn) {
  if (isWholeModuleCompilation()) {
    for (auto fileName : getMainModule()->getFiles()) {
      auto *SF = dyn_cast<SourceFile>(fileName);
      if (!SF) {
        continue;
      }
      if (!fork_shared::inPart(SF->getFilename()))
        continue;
      if (fn(*SF))
        return true;
    }
  } else {
    for (auto *SF : getPrimarySourceFiles()) {
      if (fn(*SF))
        return true;
    }
  }
  return false;
}

bool CompilerInstance::forEachSourceFile(
    llvm::function_ref<bool(SourceFile &)> fn) {
  for (auto fileName : getMainModule()->getFiles()) {
    auto *SF = dyn_cast<SourceFile>(fileName);
    if (!SF) {
      continue;
    }
    if (fn(*SF))
      return true;
    ;
  }

  return false;
}

void CompilerInstance::finishTypeChecking() {
  forEachFileToTypeCheck([](SourceFile &SF) {
    performWholeModuleTypeChecking(SF);
    return false;
  });

  forEachSourceFile([](SourceFile &SF) {
    loadDerivativeConfigurations(SF);
    return false;
  });

  handleOSLogStringSectionName(*getMainModule());
}

SourceFile::ParsingOptions
CompilerInstance::getSourceFileParsingOptions(bool forPrimary) const {
  using ActionType = FrontendOptions::ActionType;
  using ParsingFlags = SourceFile::ParsingFlags;

  const auto &frontendOpts = Invocation.getFrontendOptions();
  const auto action = frontendOpts.RequestedAction;

  auto opts = SourceFile::getDefaultParsingOptions(getASTContext().LangOpts);
  if (FrontendOptions::shouldActionOnlyParse(action)) {
    // Generally in a parse-only invocation, we want to disable #if evaluation.
    // However, there are a couple of modes where we need to know which clauses
    // are active.
    if (action != ActionType::EmitImportedModules &&
        action != ActionType::ScanDependencies) {
      opts |= ParsingFlags::DisablePoundIfEvaluation;
    }
  }

  const auto &typeOpts = getASTContext().TypeCheckerOpts;
  const auto isEffectivelyPrimary = forPrimary || isWholeModuleCompilation();
  if (isEffectivelyPrimary) {
    // Disable delayed body parsing for primaries and in WMO, unless
    // forcefully skipping function bodies
    if (typeOpts.SkipFunctionBodies == FunctionBodySkipping::None)
      opts |= ParsingFlags::DisableDelayedBodies;
  } else {
    // Suppress parse warnings for non-primaries, as they'll get parsed multiple
    // times.
    opts |= ParsingFlags::SuppressWarnings;
  }

  // Turn off new parser round-trip and diagnostics checking for
  //   - secondary files
  //     - Only want to verify on primary files, no point checking more than
  //       once
  //   - IDE inspection
  //     - We don't want to pay the cost of verification for simple IDE
  //       functionality (eg. completion and cursor info)
  //   - dependency scanning
  //     - Same as IDE inspection, this is meant to be a very fast operation.
  //       Don't slow it down
  //   - skipped function bodies
  //     - Swift parser doesn't support function body skipping yet, so this
  //       would result in verification failures when bodies have errors
  if (!isEffectivelyPrimary || SourceMgr.hasIDEInspectionTargetBuffer() ||
      frontendOpts.RequestedAction == ActionType::ScanDependencies ||
      typeOpts.SkipFunctionBodies != FunctionBodySkipping::None) {
    opts -= ParsingFlags::RoundTrip;
    opts -= ParsingFlags::ValidateNewParserDiagnostics;
  }

  // Enable interface hash computation for primaries or emit-module-separately,
  // but not in WMO, as it's only currently needed for incremental mode.
  if (forPrimary ||
      typeOpts.SkipFunctionBodies ==
          FunctionBodySkipping::NonInlinableWithoutTypes ||
      frontendOpts.ReuseFrontendForMultipleCompilations) {
    opts |= ParsingFlags::EnableInterfaceHash;
  }
  const auto &LangOpts = Invocation.getLangOptions();
  if (action == ActionType::Immediate &&
      LangOpts.hasFeature(Feature::LazyImmediate)) {
    opts -= ParsingFlags::DisableDelayedBodies;
    opts -= ParsingFlags::ValidateNewParserDiagnostics;
  }
  return opts;
}

SourceFile *CompilerInstance::createSourceFileForMainModule(
    ModuleDecl *mod, SourceFileKind fileKind, unsigned bufferID,
    bool isMainBuffer) const {
  auto isPrimary = isPrimaryInput(bufferID);
  auto opts = getSourceFileParsingOptions(isPrimary);

  auto *inputFile = new (*Context)
      SourceFile(*mod, fileKind, bufferID, opts, isPrimary);

  return inputFile;
}

void CompilerInstance::freeASTContext() {
  TheSILTypes.reset();
  Context.reset();
  MainModule = nullptr;
  DefaultSerializedLoader = nullptr;
  MemoryBufferLoader = nullptr;
  PrimaryBufferIDs.clear();
}

/// Perform "stable" optimizations that are invariant across compiler versions.
static bool performMandatorySILPasses(CompilerInvocation &Invocation,
                                      SILModule *SM) {
  FrontendStatsTracer tracer(SM->getASTContext().Stats,
                             "SIL-mandatory-passes");
  // Don't run diagnostic passes at all when merging modules.
  if (Invocation.getFrontendOptions().RequestedAction ==
      FrontendOptions::ActionType::MergeModules) {
    return false;
  }
  if (Invocation.getDiagnosticOptions().SkipDiagnosticPasses) {
    // Even if we are not supposed to run the diagnostic passes, we still need
    // to run the ownership evaluator.
    return runSILOwnershipEliminatorPass(*SM);
  }
  return runSILDiagnosticPasses(*SM);
}

/// Perform SIL optimization passes if optimizations haven't been disabled.
/// These may change across compiler versions.
static void performSILOptimizations(CompilerInvocation &Invocation,
                                    SILModule *SM) {
  FrontendStatsTracer tracer(SM->getASTContext().Stats,
                             "SIL optimization");
  if (Invocation.getFrontendOptions().RequestedAction ==
      FrontendOptions::ActionType::MergeModules ||
      !Invocation.getSILOptions().shouldOptimize()) {
    runSILPassesForOnone(*SM);
    return;
  }
  StringRef CustomPipelinePath =
  Invocation.getSILOptions().ExternalPassPipelineFilename;
  if (!CustomPipelinePath.empty()) {
    runSILOptimizationPassesWithFileSpecification(*SM, CustomPipelinePath);
  } else {
    runSILOptimizationPasses(*SM);
  }
  // When building SwiftOnoneSupport.o verify all expected ABI symbols.
  if (Invocation.getFrontendOptions().CheckOnoneSupportCompleteness
       // TODO: handle non-ObjC based stdlib builds, e.g. on linux.
      && Invocation.getLangOptions().EnableObjCInterop
      && Invocation.getFrontendOptions().RequestedAction
             == FrontendOptions::ActionType::EmitObject) {
    checkCompletenessOfPrespecializations(*SM);
  }
}

static void countStatsPostSILOpt(UnifiedStatsReporter &Stats,
                                 const SILModule& Module) {
  auto &C = Stats.getFrontendCounters();
  // FIXME: calculate these in constant time, via the dense maps.
  C.NumSILOptFunctions += Module.getFunctionList().size();
  C.NumSILOptVtables += Module.getVTables().size();
  C.NumSILOptWitnessTables += Module.getWitnessTableList().size();
  C.NumSILOptDefaultWitnessTables += Module.getDefaultWitnessTableList().size();
  C.NumSILOptGlobalVariables += Module.getSILGlobalList().size();
}

bool CompilerInstance::performSILProcessing(SILModule *silModule) {
  FrontendStatsTracer tracer(silModule->getASTContext().Stats,
                             "SIL-processing");

  if (performMandatorySILPasses(Invocation, silModule) &&
      !Invocation.getFrontendOptions().AllowModuleWithCompilerErrors)
    return true;

  {
    FrontendStatsTracer tracer(silModule->getASTContext().Stats,
                               "SIL verification, pre-optimization");
    silModule->verify();
  }

  performSILOptimizations(Invocation, silModule);

  if (auto *stats = getStatsReporter())
    countStatsPostSILOpt(*stats, *silModule);

  {
    FrontendStatsTracer tracer(silModule->getASTContext().Stats,
                               "SIL verification, post-optimization");
    silModule->verify();
  }

  performSILInstCountIfNeeded(silModule);
  return false;
}

void CompilerInstance::emitEndOfPipelineDebuggingOutput() {
  assert(hasASTContext());
  auto &ctx = getASTContext();
  const auto &Invocation = getInvocation();
  const auto &opts = Invocation.getFrontendOptions().CompilerDebuggingOpts;

  if (opts.PrintClangStats && ctx.getClangModuleLoader())
    ctx.getClangModuleLoader()->printStatistics();

  if (opts.DumpAvailabilityScopes)
    getPrimaryOrMainSourceFile().getAvailabilityScope()->dump(llvm::errs(),
                                                              ctx.SourceMgr);

  if (opts.DumpClangLookupTables && ctx.getClangModuleLoader())
    ctx.getClangModuleLoader()->dumpSwiftLookupTables();
}

bool CompilerInstance::isCancellationRequested() const {
  auto flag = getASTContext().CancellationFlag;
  return flag && flag->load(std::memory_order_relaxed);
}

const PrimarySpecificPaths &
CompilerInstance::getPrimarySpecificPathsForWholeModuleOptimizationMode()
    const {
  return getPrimarySpecificPathsForAtMostOnePrimary();
}
const PrimarySpecificPaths &
CompilerInstance::getPrimarySpecificPathsForAtMostOnePrimary() const {
  return Invocation.getPrimarySpecificPathsForAtMostOnePrimary();
}
const PrimarySpecificPaths &
CompilerInstance::getPrimarySpecificPathsForPrimary(StringRef filename) const {
  return Invocation.getPrimarySpecificPathsForPrimary(filename);
}
const PrimarySpecificPaths &
CompilerInstance::getPrimarySpecificPathsForSourceFile(
    const SourceFile &SF) const {
  return Invocation.getPrimarySpecificPathsForSourceFile(SF);
}

bool CompilerInstance::reloadInputsForWarmFork(
    const CompilerInvocation &newInvocation) {
  if (MainModule)
    return true;
  Invocation.getFrontendOptions() = newInvocation.getFrontendOptions();
  Invocation.getIRGenOptions() = newInvocation.getIRGenOptions();
  Invocation.getSILOptions() = newInvocation.getSILOptions();
  InputSourceCodeBufferIDs.clear();
  PrimaryBufferIDs.clear();
  PartialModules.clear();
  SourceMgr.forgetBufferIdentifiers();
  return setUpInputs();
}

void CompilerInstance::preloadImportsForWarmDaemon() {
  llvm::StringSet<> names;
  auto addName = [&](StringRef line) {
    line = line.ltrim();
    // Drop attributes such as @testable, @_exported, @preconcurrency.
    while (line.starts_with("@")) {
      size_t end = line.find_first_of(" \t");
      if (end == StringRef::npos)
        return;
      line = line.drop_front(end).ltrim();
    }
    for (StringRef access : {"public ", "package ", "internal ", "fileprivate ", "private "})
      if (line.starts_with(access))
        line = line.drop_front(access.size()).ltrim();
    if (!line.consume_front("import "))
      return;
    line = line.ltrim();
    for (StringRef kind : {"class ", "struct ", "enum ", "protocol ", "typealias ", "func ", "var ", "let ", "actor "})
      if (line.starts_with(kind))
        line = line.drop_front(kind.size()).ltrim();
    StringRef name = line.take_while([](char c) {
      return isalnum((unsigned char)c) || c == '_';
    });
    if (!name.empty() && name != getInvocation().getModuleName())
      names.insert(name);
  };
  for (unsigned id : InputSourceCodeBufferIDs) {
    StringRef text = SourceMgr.getEntireTextForBuffer(id);
    while (!text.empty()) {
      auto [line, rest] = text.split('\n');
      text = rest;
      if (line.contains("import "))
        addName(line);
    }
  }
  for (auto &entry : names)
    (void)Context->getModuleByName(entry.getKey());
}
