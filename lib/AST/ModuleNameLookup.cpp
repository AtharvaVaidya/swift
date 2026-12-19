//===--- ModuleNameLookup.cpp - Name lookup within a module ---------------===//
//
// This source file is part of the Swift.org open source project
//
// Copyright (c) 2014 - 2017 Apple Inc. and the Swift project authors
// Licensed under Apache License v2.0 with Runtime Library Exception
//
// See https://swift.org/LICENSE.txt for license information
// See https://swift.org/CONTRIBUTORS.txt for the list of Swift project authors
//
//===----------------------------------------------------------------------===//

#include "swift/AST/ModuleNameLookup.h"
#include "swift/AST/ASTContext.h"
#include "swift/AST/ClangModuleLoader.h"
#include "swift/AST/ImportCache.h"
#include "swift/AST/NameLookup.h"
#include "swift/AST/NameLookupRequests.h"
#include "swift/AST/SourceFile.h"
#include "swift/Basic/Assertions.h"
#include "clang/AST/Attr.h"
#include "clang/AST/ExprCXX.h"
#include "llvm/Support/raw_ostream.h"

using namespace swift;
using namespace namelookup;

namespace {

/// Encapsulates the work done for a recursive qualified lookup into a module.
///
/// The \p LookupStrategy handles the non-recursive part of the lookup. It
/// must be a subclass of ModuleNameLookup. It should provide a
/// \c doLocalLookup() method; this method will be passed appropriate
/// \c NLOptions but does not necessarily need to honor them.
template <typename LookupStrategy>
class ModuleNameLookup {
  ASTContext &ctx;
  const ResolutionKind resolutionKind;
  const bool respectAccessControl;

  LookupStrategy *getDerived() {
    static_assert(std::is_base_of<ModuleNameLookup<LookupStrategy>,
                                  LookupStrategy>::value,
                  "ModuleNameLookup is a CRTP class");
    return static_cast<LookupStrategy *>(this);
  }

public:
  ModuleNameLookup(ASTContext &ctx, ResolutionKind resolutionKind)
      : ctx(ctx),
        resolutionKind(resolutionKind),
        respectAccessControl(!ctx.isAccessControlDisabled()) {}

  /// Performs the qualified lookup requested by \p LookupStrategy into the
  /// given module and, if necessary, its reexports.
  ///
  /// If 'moduleOrFile' is a ModuleDecl, we search the module and its
  /// public imports. If 'moduleOrFile' is a SourceFile, we search the
  /// file's parent module, the module's public imports, and the source
  /// file's private imports.
  ///
  /// \param[out] decls Results are appended to this vector.
  /// \param moduleOrFile The module or file unit to search, including imports.
  /// \param accessPath The access path that was imported; if not empty, only
  ///                   the named declaration will be imported.
  /// \param moduleScopeContext The top-level context from which the lookup is
  ///        being performed, for checking access. This must be either a
  ///        FileUnit or a Module.
  /// \param hasModuleSelector Whether \p name was originally qualified by a
  ///        module selector. This information is threaded through to underlying
  ///        lookup calls; the callee is responsible for actually applying the
  ///        module selector.
  /// \param options Lookup options to apply.
  void lookupInModule(SmallVectorImpl<ValueDecl *> &decls,
                      const DeclContext *moduleOrFile,
                      ImportPath::Access accessPath,
                      const DeclContext *moduleScopeContext,
                      bool hasModuleSelector,
                      NLOptions options);
};

// Exclude names introduced by macro expansions.
enum class LocalLookupFlags {
  ExcludeMacroExpansions,
};

/// Encapsulates the work done for a recursive qualified lookup into a module
/// by full name.
class LookupByName : public ModuleNameLookup<LookupByName> {
  using Super = ModuleNameLookup<LookupByName>;
  friend Super;

  const DeclName name;
  const NLKind lookupKind;

public:
  /// \param ctx The AST context that the lookup will be performed in.
  /// \param name The name that will be looked up.
  /// \param lookupKind Whether this lookup is qualified or unqualified.
  /// \param resolutionKind What sort of decl is expected.
  LookupByName(ASTContext &ctx, ResolutionKind resolutionKind,
               DeclName name, NLKind lookupKind)
    : Super(ctx, resolutionKind), name(name),
      lookupKind(lookupKind) {}

  DeclName getName() const { return name; }
  NLKind getLookupKind() const { return lookupKind; }

private:
  /// Returns whether it's okay to stop recursively searching imports, given
  /// that we found something non-overloadable.
  static bool canReturnEarly() {
    return true;
  }

  /// \param module The module to search for declarations in.
  /// \param path The access path that was imported; if not empty, only the
  ///             named declaration will be imported.
  /// \param[out] localDecls Results are appended to this vector.
  void doLocalLookup(ModuleDecl *module, ImportPath::Access path,
                     OptionSet<ModuleLookupFlags> flags,
                     SmallVectorImpl<ValueDecl *> &localDecls) {
    // If this import is specific to some named decl ("import Swift.Int")
    // then filter out any lookups that don't match.
    if (!path.matches(name))
      return;
    module->lookupValue(name, lookupKind, flags, localDecls);
  }
};

/// Encapsulates the work done for a recursive qualified lookup into a module
/// to find all visible decls.
class LookupVisibleDecls : public ModuleNameLookup<LookupVisibleDecls> {
  using Super = ModuleNameLookup<LookupVisibleDecls>;
  friend Super;

  const NLKind lookupKind;

public:
  LookupVisibleDecls(ASTContext &ctx, ResolutionKind resolutionKind,
                     NLKind lookupKind)
    : ModuleNameLookup(ctx, resolutionKind),
      lookupKind(lookupKind) {}

private:
  /// Returns whether it's okay to stop recursively searching imports, given
  /// that we found something non-overloadable.
  static bool canReturnEarly() {
    return false;
  }

  void doLocalLookup(ModuleDecl *module, ImportPath::Access path,
                     OptionSet<ModuleLookupFlags> flags,
                     SmallVectorImpl<ValueDecl *> &localDecls) {
    VectorDeclConsumer consumer(localDecls);
    module->lookupVisibleDecls(path, consumer, lookupKind);
  }
};

} // end anonymous namespace

bool swift::declIsVisibleToNameLookup(
    const ValueDecl *decl, const DeclContext *moduleScopeContext,
    NLOptions options) {
  // NL_IgnoreAccessControl only applies to the current module. If
  // it applies here, the declaration is visible.
  if ((options & NL_IgnoreAccessControl) &&
      moduleScopeContext &&
      moduleScopeContext->getParentModule() ==
          decl->getDeclContext()->getParentModule())
    return true;

  bool includeUsableFromInline = options & NL_IncludeUsableFromInline;
  return decl->isAccessibleFrom(moduleScopeContext, false,
                                includeUsableFromInline);
}

/// Whether the declarations of \p module are fixed for the rest of the
/// compilation, i.e. it is not being built from source in this compilation.
static bool hasFixedContents(const ModuleDecl *module) {
  for (auto *file : module->getFiles())
    if (isa<SourceFile>(file))
      return false;
  return true;
}

/// When set (SWIFT_VERIFY_IMPORTED_LOOKUP_CACHE in the environment), every
/// cache hit is recomputed and compared against the cached result.
namespace {
/// A memoized lookup into the imports of a file while request references
/// are recorded for incremental builds. Besides the results, it remembers the
/// references the lookup added to the active request, so a cached answer
/// records exactly what evaluating the lookup again would have recorded.
struct RecordedImportedLookup {
  unsigned evaluations = 0;
  bool stored = false;
  std::vector<ValueDecl *> results;
  std::vector<evaluator::DependencyRecorder::RecordedItem> refs;
};
} // end anonymous namespace

static llvm::DenseMap<ImportCache::ImportedLookupKey, RecordedImportedLookup> &
getRecordedImportedLookups(ASTContext &ctx) {
  struct Cache {
    ASTContext *ctx = nullptr;
    llvm::DenseMap<ImportCache::ImportedLookupKey, RecordedImportedLookup> map;
  };
  static thread_local Cache cache;
  if (cache.ctx != &ctx) {
    cache.map.clear();
    cache.ctx = &ctx;
    ASTContext *registered = &ctx;
    ctx.addCleanup([registered] {
      if (cache.ctx == registered) {
        cache.map.clear();
        cache.ctx = nullptr;
      }
    });
  }
  return cache.map;
}

static bool sameReferences(
    ArrayRef<evaluator::DependencyRecorder::RecordedItem> lhs,
    ArrayRef<evaluator::DependencyRecorder::RecordedItem> rhs) {
  return std::equal(
      lhs.begin(), lhs.end(), rhs.begin(), rhs.end(),
      [](const evaluator::DependencyRecorder::RecordedItem &a,
         const evaluator::DependencyRecorder::RecordedItem &b) {
        return a.isSameAs(b);
      });
}

static bool verifyImportedLookupCache() {
  static const bool verify =
      ::getenv("SWIFT_VERIFY_IMPORTED_LOOKUP_CACHE") != nullptr;
  return verify;
}

template <typename LookupStrategy>
void ModuleNameLookup<LookupStrategy>::lookupInModule(
    SmallVectorImpl<ValueDecl *> &decls,
    const DeclContext *moduleOrFile,
    ImportPath::Access accessPath,
    const DeclContext *moduleScopeContext,
    bool hasModuleSelector,
    NLOptions options) {
  assert(moduleOrFile->isModuleScopeContext());

  // Does the module scope have any separately-imported overlays shadowing
  // the module we're looking into?
  SmallVector<ModuleDecl *, 4> overlays;
  moduleScopeContext->getSeparatelyImportedOverlays(
      moduleOrFile->getParentModule(), overlays);
  if (!overlays.empty()) {
    // If so, look in each of those overlays.
    bool selfOverlay = false;
    for (auto overlay : overlays) {
      if (overlay == moduleOrFile->getParentModule())
        selfOverlay = true;
      else
        lookupInModule(decls, overlay, accessPath, moduleScopeContext,
                       hasModuleSelector, options);
    }
    // FIXME: This may not work gracefully if more than one of these lookups
    // finds something.
    if (!selfOverlay)
      return;
  }

  const size_t initialCount = decls.size();
  size_t currentCount = decls.size();

  auto shouldFilterOut = [&](ValueDecl *VD,
                             const DeclContext *moduleScopeContext,
                             bool fromScopedImport) {
    if (resolutionKind == ResolutionKind::TypesOnly && !isa<TypeDecl>(VD))
      return true;
    if (resolutionKind == ResolutionKind::MacrosOnly && !isa<MacroDecl>(VD))
      return true;
    // Macros are not scoped-importable.
    if (fromScopedImport && isa<MacroDecl>(VD))
      return true;
    if (respectAccessControl &&
        !declIsVisibleToNameLookup(VD, moduleScopeContext, options))
      return true;
    if (!ABIRoleInfo(VD).matchesOptions(options))
      return true;
    return false;
  };

  auto updateNewDecls = [&](const DeclContext *moduleScopeContext,
                            bool fromScopedImport) {
    if (decls.size() == currentCount)
      return;

    auto newEnd = std::remove_if(
      decls.begin() + currentCount, decls.end(),
      [&](ValueDecl *VD) {
        return shouldFilterOut(VD, moduleScopeContext, fromScopedImport);
      });
    decls.erase(newEnd, decls.end());

    currentCount = decls.size();
  };

  OptionSet<ModuleLookupFlags> currentModuleLookupFlags = {};
  if (options & NL_ExcludeMacroExpansions)
    currentModuleLookupFlags |= ModuleLookupFlags::ExcludeMacroExpansions;
  if (options & NL_ABIProviding)
    currentModuleLookupFlags |= ModuleLookupFlags::ABIProviding;
  if (hasModuleSelector)
    currentModuleLookupFlags |= ModuleLookupFlags::HasModuleSelector;

  // Do the lookup into the current module.
  auto *module = moduleOrFile->getParentModule();
  getDerived()->doLocalLookup(
      module, accessPath, currentModuleLookupFlags, decls);
  // Treat as scoped if the access path is scoped, or the target module is
  // only visible via scoped imports (e.g. `@StructAndMacro.Foo` referenced
  // through `import struct StructAndMacro.Foo`).
  bool fromScopedImport = !accessPath.empty();
  if (!fromScopedImport && module != moduleScopeContext->getParentModule()) {
    auto visiblePaths =
        ctx.getImportCache().getAllVisibleAccessPaths(module, moduleScopeContext);
    if (!visiblePaths.empty() &&
        llvm::all_of(visiblePaths,
                     [](ImportPath::Access p) { return !p.empty(); }))
      fromScopedImport = true;
  }
  updateNewDecls(moduleScopeContext, fromScopedImport);

  bool canReturnEarly = (initialCount != decls.size() &&
                         getDerived()->canReturnEarly());
  if (canReturnEarly &&
      resolutionKind == ResolutionKind::Overloadable) {
    // If we only found top-level functions or macros, keep looking, since
    // we may find additional overloads.
    if (std::all_of(decls.begin() + initialCount, decls.end(),
                    [](ValueDecl *VD) {
      return isa<FuncDecl>(VD) || isa<MacroDecl>(VD);
    }))
      canReturnEarly = false;
  }

  // If needed, search for decls in re-exported modules as well.
  if (!canReturnEarly) {
    auto &importCache = ctx.getImportCache();
    auto &imports = importCache.getImportSet(moduleOrFile);

    // Looking up a name in the imports gives the same answer every time: the
    // import set is fixed after import resolution and the imported modules
    // are already compiled. Unqualified references to imported names
    // (`Text`, `Color`, `max`, ...) would otherwise query every module in the
    // transitive import set on each occurrence, so memoize this part of the
    // lookup at two levels:
    //  - the unfiltered per-import results, which only depend on the import
    //    set, the module doing the lookup, the name and the lookup kind, so
    //    they are shared by all files with the same imports;
    //  - the filtered results for a particular module scope context and set
    //    of options.
    std::optional<ImportCache::ImportedLookupKey> filteredKey;
    std::optional<ImportCache::RawImportedLookupKey> rawKey;
    SmallVector<ValueDecl *, 4> fastResult;
    bool haveFastResult = false;

    // Filter unfiltered per-import results like updateNewDecls does.
    auto filterRaw = [&](ArrayRef<ImportCache::RawImportedResult> raw,
                         SmallVectorImpl<ValueDecl *> &out) {
      for (auto entry : raw) {
        auto origin = ImportCache::RawImportedOrigin(entry.getInt());
        const DeclContext *checkContext =
            origin == ImportCache::RawImportedOrigin::HeaderModule
                ? nullptr
                : moduleScopeContext;
        bool fromScoped =
            origin == ImportCache::RawImportedOrigin::ScopedImport;
        if (!shouldFilterOut(entry.getPointer(), checkContext, fromScoped))
          out.push_back(entry.getPointer());
      }
    };

    auto &recorder = ctx.evaluator.getDependencyRecorder();
    static const bool noRecordedLookups =
        ::getenv("SWIFT_NO_RECORDED_LOOKUPS") != nullptr;
    const bool recording = recorder.isRecordingEnabled() && !noRecordedLookups;
    RecordedImportedLookup *recorded = nullptr;

    if constexpr (std::is_same_v<LookupStrategy, LookupByName>) {
      if (accessPath.empty()) {
        auto nameKey = getDerived()->getName().getOpaqueValue();
        auto kind = unsigned(getDerived()->getLookupKind());
        uint64_t packed = uint64_t(unsigned(options)) |
                          (uint64_t(kind) << 32) |
                          (uint64_t(resolutionKind) << 40);
        filteredKey = ImportCache::ImportedLookupKey(
            moduleOrFile, moduleScopeContext, nameKey, packed);
        rawKey = ImportCache::RawImportedLookupKey(&imports, module, nameKey,
                                                   kind);
        if (recording) {
          // The per-file cache below would skip recording the references of
          // the lookup, so use a cache that also replays them. An entry is
          // only filled by a repeated lookup, because the first one can also
          // record the references of work that is only done once.
          recorded = &getRecordedImportedLookups(ctx)[*filteredKey];
          if (recorded->stored) {
            fastResult.append(recorded->results.begin(),
                              recorded->results.end());
            haveFastResult = true;
            if (!verifyImportedLookupCache())
              recorder.replayReferences(recorded->refs);
          }
        } else if (auto cached =
                       importCache.getCachedImportedLookup(*filteredKey)) {
          fastResult.append(cached->begin(), cached->end());
          haveFastResult = true;
        } else if (auto raw = importCache.getCachedRawImportedLookup(*rawKey)) {
          filterRaw(*raw, fastResult);
          importCache.setCachedImportedLookup(ctx, *filteredKey, fastResult);
          haveFastResult = true;
        }
      }
    }

    if (haveFastResult && !verifyImportedLookupCache()) {
      decls.append(fastResult.begin(), fastResult.end());
    } else {
    const size_t importsStart = decls.size();
    bool cacheable = filteredKey.has_value();
    std::vector<evaluator::DependencyRecorder::RecordedItem> capturedRefs;
    const bool capturing = recorded && recorded->evaluations > 0 &&
                           recorder.hasActiveReferences();
    if (capturing)
      recorder.beginCapture(capturedRefs);
    SmallVector<ImportCache::RawImportedResult, 8> rawResults;

    OptionSet<ModuleLookupFlags> importedModuleLookupFlags = {};
    if (options & NL_ABIProviding)
      currentModuleLookupFlags |= ModuleLookupFlags::ABIProviding;
    // Do not propagate HasModuleSelector here; the selector wasn't specific.

    auto visitImport = [&](ImportedModule import,
                           const DeclContext *moduleScopeContext) {
      if (import.accessPath.empty())
        import.accessPath = accessPath;
      else if (!accessPath.empty() &&
               !import.accessPath.isSameAs(accessPath))
        return;

      if (cacheable && !hasFixedContents(import.importedModule))
        cacheable = false;
      getDerived()->doLocalLookup(import.importedModule, import.accessPath,
                                  importedModuleLookupFlags, decls);
      if (cacheable) {
        auto origin =
            !moduleScopeContext ? ImportCache::RawImportedOrigin::HeaderModule
            : import.accessPath.empty()
                ? ImportCache::RawImportedOrigin::Import
                : ImportCache::RawImportedOrigin::ScopedImport;
        for (auto *VD : llvm::make_range(decls.begin() + currentCount,
                                         decls.end()))
          rawResults.push_back({VD, unsigned(origin)});
      }
      updateNewDecls(moduleScopeContext,
                     /*fromScopedImport=*/!import.accessPath.empty());
    };

    // If the ClangImporter's special header import module appears in the
    // import set, we must visit it first.
    ModuleDecl *headerImportModule = nullptr;
    if (imports.hasHeaderImportModule()) {
      if (auto *loader = ctx.getClangModuleLoader()) {
        headerImportModule = loader->getImportedHeaderModule();
        if (headerImportModule) {
          visitImport(ImportedModule(headerImportModule), nullptr);
        }
      }
    }

    for (auto import : imports.getTopLevelImports()) {
      // A module appears in its own top-level import list; since we checked
      // it already, skip it.
      if (import.importedModule == module)
        continue;

      // Skip the special import set module; we've already visited it.
      if (import.importedModule == headerImportModule)
        continue;

      visitImport(import, moduleScopeContext);
    }

    for (auto import : imports.getTransitiveImports()) {
      // Skip the special import set module; we've already visited it.
      if (import.importedModule == headerImportModule)
        continue;

      visitImport(import, moduleScopeContext);
    }

    if (capturing)
      recorder.endCapture();

    if (recorded) {
      // Lookups done while visiting the imports can add entries to the map
      // and move its storage, so find this entry again.
      auto *again = &getRecordedImportedLookups(ctx)[*filteredKey];
      if (again != recorded && ::getenv("SWIFT_TRACE_RECORDED_LOOKUP_MOVES"))
        llvm::errs() << "recorded imported lookup entry moved\n";
      recorded = again;
    }

    if (cacheable && recorded) {
      ArrayRef<ValueDecl *> found(decls.begin() + importsStart, decls.end());
      if (recorded->stored) {
        // Verification mode: the cached answer and the references it replays
        // must match a fresh lookup.
        if (!std::equal(fastResult.begin(), fastResult.end(), found.begin(),
                        found.end()) ||
            (capturing && !sameReferences(recorded->refs, capturedRefs))) {
          llvm::errs() << "recorded imported lookup cache mismatch: "
                       << fastResult.size() << " vs " << found.size()
                       << " results, " << recorded->refs.size() << " vs "
                       << capturedRefs.size() << " references\n";
          abort();
        }
      } else {
        if (capturing) {
          recorded->results.assign(found.begin(), found.end());
          recorded->refs = std::move(capturedRefs);
          recorded->stored = true;
        }
        ++recorded->evaluations;
      }
    } else if (cacheable && !recording) {
      ArrayRef<ValueDecl *> found(decls.begin() + importsStart, decls.end());
      if (haveFastResult) {
        // Verification mode: the cached answer must match a fresh lookup.
        if (!std::equal(fastResult.begin(), fastResult.end(), found.begin(),
                        found.end())) {
          llvm::errs() << "imported lookup cache mismatch: cached "
                       << fastResult.size() << " vs fresh " << found.size()
                       << "\n";
          abort();
        }
      } else {
        importCache.setCachedImportedLookup(ctx, *filteredKey, found);
        if (!importCache.getCachedRawImportedLookup(*rawKey))
          importCache.setCachedRawImportedLookup(ctx, *rawKey, rawResults);
      }
    }
    }
  }

  // Nothing more to do if we don't have ambiguous results.
  if (decls.size() - initialCount <= 1)
    return;

  // Some functions like `memchr` are defined both in libc and in libc++.
  // Importing both would result in ambiguities, but there are some attributes
  // that mark the preferred overloads. See _LIBCPP_PREFERRED_OVERLOAD.
  llvm::SmallPtrSet<ValueDecl *, 4> declsToRemove;
  bool hasPreferredOverload = false;
  for (auto decl : decls)
    if (const auto *clangDecl = decl->getClangDecl()) {
      if (clangDecl->hasAttr<clang::EnableIfAttr>()) {
        // FIXME: at some point we might want to call into Clang to implement
        // the full enable_if semantics including the constant evaluation of the
        // conditions. For now, just look for the first enable_if(true, "...")
        // and assume all the rest of the enable_ifs evaluate to true.
        bool thisDeclHasPreferredOverload = false;
        for (auto clangAttr :
             clangDecl->specific_attrs<clang::EnableIfAttr>()) {
          if (auto litExpr =
                  dyn_cast<clang::CXXBoolLiteralExpr>(clangAttr->getCond())) {
            if (litExpr->getValue()) {
              thisDeclHasPreferredOverload = hasPreferredOverload = true;
              break;
            }
          }
        }
        if (!thisDeclHasPreferredOverload)
          declsToRemove.insert(decl);
      } else
        declsToRemove.insert(decl);
    }

  if (hasPreferredOverload) {
    decls.erase(std::remove_if(decls.begin() + initialCount, decls.end(),
                               [&](ValueDecl *d) -> bool {
                                 return declsToRemove.contains(d);
                               }),
                decls.end());
  }

  // Remove duplicated declarations, which can happen when the same module is
  // imported with multiple access paths.
  llvm::SmallPtrSet<ValueDecl *, 4> knownDecls;
  decls.erase(std::remove_if(decls.begin() + initialCount, decls.end(),
                             [&](ValueDecl *d) -> bool {
                               return !knownDecls.insert(d).second;
                             }),
              decls.end());
}

QualifiedLookupResult
LookupInModuleRequest::evaluate(
    Evaluator &evaluator, const DeclContext *moduleOrFile, DeclName name,
    bool hasModuleSelector, NLKind lookupKind, ResolutionKind resolutionKind,
    const DeclContext *moduleScopeContext, NLOptions options) const {
  assert(moduleScopeContext->isModuleScopeContext());

  QualifiedLookupResult decls;
  LookupByName lookup(moduleOrFile->getASTContext(), resolutionKind,
                      name, lookupKind);
  lookup.lookupInModule(decls, moduleOrFile, {}, moduleScopeContext,
                        hasModuleSelector, options);
  return decls;
}

void namelookup::lookupInModule(const DeclContext *moduleOrFile,
                                DeclName name,
                                bool hasModuleSelector,
                                SmallVectorImpl<ValueDecl *> &decls,
                                NLKind lookupKind,
                                ResolutionKind resolutionKind,
                                const DeclContext *moduleScopeContext,
                                SourceLoc loc, NLOptions options) {
  auto &ctx = moduleOrFile->getASTContext();
  LookupInModuleRequest req(moduleOrFile, name, hasModuleSelector, lookupKind,
                            resolutionKind, moduleScopeContext, loc, options);
  auto results = evaluateOrDefault(ctx.evaluator, req, {});
  decls.append(results.begin(), results.end());
}

void namelookup::lookupVisibleDeclsInModule(
    const DeclContext *moduleOrFile,
    ImportPath::Access accessPath,
    SmallVectorImpl<ValueDecl *> &decls,
    NLKind lookupKind,
    ResolutionKind resolutionKind,
    const DeclContext *moduleScopeContext) {
  assert(moduleScopeContext->isModuleScopeContext());
  auto &ctx = moduleOrFile->getASTContext();
  LookupVisibleDecls lookup(ctx, resolutionKind, lookupKind);
  lookup.lookupInModule(decls, moduleOrFile, accessPath, moduleScopeContext,
                        /*hasModuleSelector=*/false,
                        NL_QualifiedDefault);
}

void namelookup::simple_display(llvm::raw_ostream &out, ResolutionKind kind) {
  switch (kind) {
  case ResolutionKind::Overloadable:
    out << "Overloadable";
    return;
  case ResolutionKind::TypesOnly:
    out << "TypesOnly";
    return;
  case ResolutionKind::MacrosOnly:
    out << "MacrosOnly";
    return;
  }
  llvm_unreachable("Unhandled case in switch");
}
