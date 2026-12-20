#define BL_LIBRARY 1
// qs-baseline: a stencil-based debug code generator for arm64 Darwin.
//
// Input: LLVM IR after the -Onone pipeline (coroutines already split).
// Every SSA value lives in an 8-byte frame slot ([x19 + 8k]). Each IR instruction is
// lowered by copying a precompiled machine-code stencil and patching its slot holes.
// Stencils are compiled by the toolchain's own code generator from small IR functions
// built by cloning the instruction, so calling conventions (swiftself, swifterror,
// swiftasync, sret, zero/sign extension) and instruction selection are right by
// construction. Glue (branches, constants, frame setup) is emitted directly.
// Functions the emitter cannot handle stay with the regular code generator.
//
// Modes:
//   qs-baseline gen  <cache> <in.bc>...           build missing stencils into <cache>
//   qs-baseline emit <cache> <in.bc> <outdir> [--full] [--orig-names]
//        writes <outdir>/<name>.base.o (accepted functions), <name>.rest.o (everything
//        else via the regular -O0 pipeline), optional <name>.full.o, and prints JSON stats.
#include "BaselineStencil.h"
#include "BaselineObject.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/Bitcode/BitcodeReader.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/LegacyPassManager.h"
#include "llvm/IR/Mangler.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/IR/Verifier.h"
#include "llvm/MC/MCContext.h"
#include "llvm/MC/MCDisassembler/MCDisassembler.h"
#include "llvm/MC/MCInst.h"
#include "llvm/MC/MCInstrInfo.h"
#include "llvm/MC/MCRegisterInfo.h"
#include "llvm/MC/MCSubtargetInfo.h"
#include "llvm/MC/MCAsmInfo.h"
#include "llvm/MC/MCTargetOptions.h"
#include "llvm/MC/TargetRegistry.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/Support/xxhash.h"
#include "llvm/Object/MachO.h"
#include "llvm/Object/ObjectFile.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/TargetSelect.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/Target/TargetMachine.h"
#include "llvm/Target/TargetLoweringObjectFile.h"
#include "llvm/Target/TargetOptions.h"
#include "llvm/TargetParser/Triple.h"
#include "llvm/Transforms/Utils/Cloning.h"

#include "llvm/Support/Path.h"
#include "llvm/Support/Regex.h"
#include <functional>
#include <chrono>
#include <cstdio>
#include <ctime>
#include <fstream>
#include <fcntl.h>
#include <sys/file.h>
#include <unistd.h>
#include <mutex>
#include <map>
#include <set>
#include <unordered_map>

using namespace llvm;
using namespace bl;

static double cpuNow() {
  timespec ts;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

// ---------------------------------------------------------------- stencil cache
static std::unordered_map<std::string, Stencil> gCache;

static void putU32(std::string &s, uint32_t v) { s.append((const char *)&v, 4); }
static void putStr(std::string &s, const std::string &x) { putU32(s, x.size()); s += x; }
struct Rd {
  const char *p, *e;
  uint32_t u32() { uint32_t v; memcpy(&v, p, 4); p += 4; return v; }
  std::string str() { uint32_t n = u32(); std::string s(p, n); p += n; return s; }
};

// One record: key, ok, why, code, holes, relocs, csrMask, spFrame, outRegs, tail.
static void decodeRecord(Rd &r, Stencil &s) {
  s.ok = r.u32();
  s.why = r.str();
  uint32_t n = r.u32();
  s.code.resize(n);
  for (auto &w : s.code) w = r.u32();
  n = r.u32();
  for (uint32_t i = 0; i < n; i++) { SHole h; h.word = r.u32(); h.idx = r.u32(); s.holes.push_back(h); }
  n = r.u32();
  for (uint32_t i = 0; i < n; i++) {
    SReloc x; x.word = r.u32(); x.kind = r.u32(); x.addend = (int32_t)r.u32(); x.sym = r.str();
    s.relocs.push_back(x);
  }
  s.csrMask = r.u32(); s.spFrame = r.u32(); s.outRegs = r.u32(); s.tail = (int32_t)r.u32();
}

// Lazy mode: the cache file and a sorted (key hash, record offset) index are memory-mapped;
// a record is decoded the first time its key is asked for. The index sits beside the cache
// (<cache>.idx) and records the cache size it was built for; a stale index is rebuilt.
static std::unique_ptr<MemoryBuffer> gCacheBuf, gIdxBuf;
static const uint64_t *gIdx = nullptr; static size_t gIdxN = 0;
static const uint64_t kIdxMagic = 0x31584449424c5351ull; // "QSLBIDX1"

static void loadCache(const std::string &path) {
  auto B = MemoryBuffer::getFile(path, false, false);
  if (!B) return;
  uint64_t size = (*B)->getBufferSize();
  std::string ip = path + ".idx";
  if (auto I = MemoryBuffer::getFile(ip, false, false)) {
    const uint64_t *h = (const uint64_t *)(*I)->getBufferStart();
    if ((*I)->getBufferSize() >= 24 && h[0] == kIdxMagic && h[1] == size && (*I)->getBufferSize() == 24 + h[2] * 16) {
      gIdx = h + 3; gIdxN = h[2]; gIdxBuf = std::move(*I); gCacheBuf = std::move(*B);
      return;
    }
  }
  // full load, then write the index for the next process
  std::vector<std::pair<uint64_t, uint64_t>> idx;
  Rd r{(*B)->getBufferStart(), (*B)->getBufferEnd()};
  while (r.p < r.e) {
    uint64_t off = r.p - (*B)->getBufferStart();
    std::string key = r.str();
    Stencil s;
    decodeRecord(r, s);
    idx.push_back({xxh3_64bits(key), off});
    gCache[key] = std::move(s);
  }
  std::sort(idx.begin(), idx.end());
  std::string out;
  uint64_t hdr[3] = {kIdxMagic, size, idx.size()};
  out.append((const char *)hdr, 24);
  for (auto &[h, o] : idx) { out.append((const char *)&h, 8); out.append((const char *)&o, 8); }
  std::string tmp = ip + ".tmp" + std::to_string(::getpid());
  { std::ofstream f(tmp, std::ios::binary); f.write(out.data(), out.size()); }
  sys::fs::rename(tmp, ip);
}

// find a stencil by key: decoded ones first, then the mapped index
static Stencil *cacheFind(const std::string &key) {
  auto c = gCache.find(key);
  if (c != gCache.end()) return &c->second;
  if (!gIdx) return nullptr;
  uint64_t h = xxh3_64bits(key);
  size_t lo = 0, hi = gIdxN;
  while (lo < hi) { size_t m = (lo + hi) / 2; if (gIdx[m * 2] < h) lo = m + 1; else hi = m; }
  for (; lo < gIdxN && gIdx[lo * 2] == h; lo++) {
    const char *b = gCacheBuf->getBufferStart();
    Rd r{b + gIdx[lo * 2 + 1], gCacheBuf->getBufferEnd()};
    uint32_t n = r.u32();
    if (n != key.size() || memcmp(r.p, key.data(), n)) continue;
    r.p += n;
    Stencil s;
    decodeRecord(r, s);
    return &(gCache[key] = std::move(s));
  }
  return nullptr;
}

static void appendCache(const std::string &path, const std::vector<std::pair<std::string, Stencil>> &v) {
  std::string out;
  for (auto &[key, s] : v) {
    putStr(out, key);
    putU32(out, s.ok); putStr(out, s.why);
    putU32(out, s.code.size()); for (auto w : s.code) putU32(out, w);
    putU32(out, s.holes.size()); for (auto &h : s.holes) { putU32(out, h.word); putU32(out, h.idx); }
    putU32(out, s.relocs.size());
    for (auto &x : s.relocs) { putU32(out, x.word); putU32(out, x.kind); putU32(out, (uint32_t)x.addend); putStr(out, x.sym); }
    putU32(out, s.csrMask); putU32(out, s.spFrame); putU32(out, s.outRegs); putU32(out, (uint32_t)s.tail);
  }
  std::ofstream f(path, std::ios::binary | std::ios::app);
  f.write(out.data(), out.size());
}

// ---------------------------------------------------------------- value leaves
// A value of first-class type T occupies leaves(T) consecutive slots.
static bool leafTypes(Type *T, SmallVectorImpl<Type *> &out) {
  if (auto *ST = dyn_cast<StructType>(T)) {
    for (Type *E : ST->elements()) if (!leafTypes(E, out)) return false;
    return true;
  }
  if (auto *AT = dyn_cast<ArrayType>(T)) {
    if (AT->getNumElements() > 16) return false;
    for (unsigned i = 0; i < AT->getNumElements(); i++) if (!leafTypes(AT->getElementType(), out)) return false;
    return true;
  }
  if (T->isIntegerTy()) {
    unsigned b = T->getIntegerBitWidth();
    if (b <= 64) { out.push_back(T); return true; }
    if (b <= 2048) { out.push_back(T); for (unsigned k = 64; k < b; k += 64) out.push_back(nullptr); return true; } // one slot per 64 bits
    return false;
  }
  if (T->isPointerTy() || T->isFloatTy() || T->isDoubleTy()) { out.push_back(T); return true; }
  return false;
}
static DenseMap<Type *, int> gLeafMemo; // per LLVMContext: cleared for every module
static int numLeaves(Type *T) {
  auto &memo = gLeafMemo;
  auto it = memo.find(T);
  if (it != memo.end()) return it->second;
  SmallVector<Type *, 8> v;
  int n = leafTypes(T, v) ? (int)v.size() : -1;
  memo[T] = n;
  return n;
}

// IR for stencils: slot access as volatile i64 so the code generator never narrows,
// pairs or folds it.
struct SB {
  IRBuilder<> &B; Value *f; unsigned hole = 0; bool overflow = false;
  Value *ptr() {
    if (hole >= SENT_MAX) overflow = true;
    return B.CreateConstGEP1_64(B.getInt8Ty(), f, SENT_BASE + SENT_STEP * (hole++));
  }
  Value *ld64() { return B.CreateLoad(B.getInt64Ty(), ptr(), true); }
  void st64(Value *v) { B.CreateStore(v, ptr(), true); }
  Value *loadT(Type *T) {
    if (auto *ST = dyn_cast<StructType>(T)) {
      Value *agg = PoisonValue::get(T);
      for (unsigned i = 0; i < ST->getNumElements(); i++) agg = B.CreateInsertValue(agg, loadT(ST->getElementType(i)), {i});
      return agg;
    }
    if (auto *AT = dyn_cast<ArrayType>(T)) {
      Value *agg = PoisonValue::get(T);
      for (unsigned i = 0; i < AT->getNumElements(); i++) agg = B.CreateInsertValue(agg, loadT(AT->getElementType()), {i});
      return agg;
    }
    if (T->isIntegerTy() && T->getIntegerBitWidth() > 64) {
      unsigned bits = T->getIntegerBitWidth();
      Value *acc = nullptr;
      for (unsigned k = 0; k < bits; k += 64) {
        Value *part = B.CreateZExt(ld64(), T);
        if (k) part = B.CreateShl(part, k);
        acc = acc ? B.CreateOr(acc, part) : part;
      }
      return acc;
    }
    Value *v = ld64();
    if (T->isIntegerTy(64)) return v;
    if (T->isIntegerTy()) return B.CreateTrunc(v, T);
    if (T->isPointerTy()) return B.CreateIntToPtr(v, T);
    if (T->isDoubleTy()) return B.CreateBitCast(v, T);
    if (T->isFloatTy()) return B.CreateBitCast(B.CreateTrunc(v, B.getInt32Ty()), T);
    overflow = true; return PoisonValue::get(T);
  }
  void storeT(Value *v) {
    Type *T = v->getType();
    if (auto *ST = dyn_cast<StructType>(T)) {
      for (unsigned i = 0; i < ST->getNumElements(); i++) storeT(B.CreateExtractValue(v, {i}));
      return;
    }
    if (auto *AT = dyn_cast<ArrayType>(T)) {
      for (unsigned i = 0; i < AT->getNumElements(); i++) storeT(B.CreateExtractValue(v, {i}));
      return;
    }
    if (T->isIntegerTy() && T->getIntegerBitWidth() > 64) {
      unsigned bits = T->getIntegerBitWidth();
      for (unsigned k = 0; k < bits; k += 64) st64(B.CreateTrunc(k ? B.CreateLShr(v, k) : v, B.getInt64Ty()));
      return;
    }
    if (T->isIntegerTy(64)) return st64(v);
    if (T->isIntegerTy()) return st64(B.CreateZExt(v, B.getInt64Ty()));
    if (T->isPointerTy()) return st64(B.CreatePtrToInt(v, B.getInt64Ty()));
    if (T->isDoubleTy()) return st64(B.CreateBitCast(v, B.getInt64Ty()));
    if (T->isFloatTy()) return st64(B.CreateZExt(B.CreateBitCast(v, B.getInt32Ty()), B.getInt64Ty()));
    overflow = true;
  }
};

// ---------------------------------------------------------------- operand plan
enum OpMode : uint8_t { M_SLOT, M_KEEP, M_SWIFTERR, M_CALLEE };

static bool isSwiftErrorValue(const Value *V) {
  if (auto *A = dyn_cast<Argument>(V)) return A->hasSwiftErrorAttr();
  if (auto *AI = dyn_cast<AllocaInst>(V)) return AI->isSwiftError();
  return false;
}

static void planOperands(Instruction *I, SmallVectorImpl<OpMode> &plan) {
  plan.clear();
  if (auto *CB = dyn_cast<CallBase>(I)) {
    Function *F = CB->getCalledFunction();
    for (unsigned i = 0; i < CB->arg_size(); i++) {
      Value *a = CB->getArgOperand(i);
      if (CB->paramHasAttr(i, Attribute::SwiftError)) plan.push_back(M_SWIFTERR);
      else if (isa<MetadataAsValue>(a)) plan.push_back(M_KEEP);
      else if (F && F->isIntrinsic() && F->getAttributes().hasParamAttr(i, Attribute::ImmArg)) plan.push_back(M_KEEP);
      else plan.push_back(M_SLOT);
    }
    Value *c = CB->getCalledOperand();
    plan.push_back(isa<Function>(c) || isa<InlineAsm>(c) ? M_CALLEE : M_SLOT);
    return;
  }
  for (unsigned i = 0; i < I->getNumOperands(); i++) {
    if (isa<GetElementPtrInst>(I) && i > 0 && isa<ConstantInt>(I->getOperand(i))) plan.push_back(M_KEEP);
    else plan.push_back(M_SLOT);
  }
}

// ---------------------------------------------------------------- stencil IR
enum SKind { SK_OP, SK_ENTRY, SK_RET, SK_TAIL };
static std::map<const Function *, SKind> gKind; // kind of each live stencil function
struct StencilGen {
  LLVMContext &C;
  Module *SM;      // scratch module for stencil functions
  unsigned n = 0;
  StencilGen(LLVMContext &C, const DataLayout &DL, const std::string &TT) : C(C) {
    SM = new Module("stencils", C);
    SM->setDataLayout(DL);
    SM->setTargetTriple(Triple(TT));
  }
  Function *newFn(FunctionType *FTy, CallingConv::ID cc) {
    Function *F = Function::Create(FTy, GlobalValue::ExternalLinkage, "st" + std::to_string(n++), SM);
    F->setCallingConv(cc);
    F->addFnAttr(Attribute::NoUnwind);
    F->addFnAttr("frame-pointer", "none");
    gKind[F] = SK_OP;
    return F;
  }
  Value *frameFromX19(IRBuilder<> &B) {
    auto *IA = InlineAsm::get(FunctionType::get(B.getPtrTy(), false), "mov $0, x19", "=r", true);
    return B.CreateCall(IA, {});
  }
  // op stencil: preserve_none void(ptr f)
  Function *opStencil(Instruction *I, bool &ok) {
    ok = false;
    SmallVector<OpMode, 8> plan;
    planOperands(I, plan);
    Function *F = newFn(FunctionType::get(Type::getVoidTy(C), {PointerType::get(C, 0)}, false), CallingConv::PreserveNone);
    BasicBlock *BB = BasicBlock::Create(C, "", F);
    IRBuilder<> B(BB);
    SB sb{B, F->getArg(0)};
    // i1 in memory: move the whole byte like the regular -O0 path does (only bit 0 is the value)
    if (auto *L = dyn_cast<LoadInst>(I); L && L->getType()->isIntegerTy(1) && L->isSimple()) {
      Value *p = sb.loadT(B.getPtrTy());
      sb.storeT(B.CreateLoad(B.getInt8Ty(), p, L->isVolatile()));
      B.CreateRetVoid();
      ok = !sb.overflow;
      return F;
    }
    if (auto *S = dyn_cast<StoreInst>(I); S && S->getValueOperand()->getType()->isIntegerTy(1) && S->isSimple()) {
      Value *v = sb.loadT(B.getInt8Ty());
      Value *p = sb.loadT(B.getPtrTy());
      B.CreateStore(v, p, S->isVolatile());
      B.CreateRetVoid();
      ok = !sb.overflow;
      return F;
    }
    Instruction *N = I->clone();
    N->dropUnknownNonDebugMetadata();
    N->setDebugLoc(DebugLoc());
    if (isa<FPMathOperator>(N)) N->setFastMathFlags(FastMathFlags());
    N->dropPoisonGeneratingFlags();
    // plain accesses: alignment does not change arm64 code; atomics keep theirs (else libcalls)
    if (auto *L = dyn_cast<LoadInst>(N); L && !L->isAtomic()) L->setAlignment(Align(1));
    if (auto *S = dyn_cast<StoreInst>(N); S && !S->isAtomic()) S->setAlignment(Align(1));
    SmallVector<std::pair<AllocaInst *, unsigned>, 2> errs;
    for (unsigned i = 0; i < plan.size(); i++) {
      Value *op = I->getOperand(i);
      switch (plan[i]) {
      case M_SLOT: N->setOperand(i, sb.loadT(op->getType())); break;
      case M_KEEP: break;
      case M_SWIFTERR: {
        IRBuilder<> EB(BB, BB->begin());
        auto *A = EB.CreateAlloca(B.getPtrTy());
        A->setSwiftError(true);
        unsigned h = sb.hole;
        B.CreateStore(sb.loadT(B.getPtrTy()), A);
        N->setOperand(i, A);
        errs.push_back({A, h});
        break;
      }
      case M_CALLEE: {
        auto *CB = cast<CallBase>(I);
        if (auto *CF = dyn_cast<Function>(op)) {
          Function *D;
          if (CF->isIntrinsic()) {
            D = cast<Function>(SM->getOrInsertFunction(CF->getName(), CF->getFunctionType(), CF->getAttributes()).getCallee());
          } else {
            D = SM->getFunction("__bl_callee." + std::to_string((uintptr_t)CB->getFunctionType()));
            if (!D) {
              D = Function::Create(CB->getFunctionType(), GlobalValue::ExternalLinkage, "__bl_callee", SM);
              D->setName("__bl_callee"); // may get a suffix; fixed below by name check in extraction
            }
            D->setCallingConv(CF->getCallingConv());
          }
          N->setOperand(i, D);
        }
        break;
      }
      }
    }
    if (auto *CI = dyn_cast<CallInst>(N)) CI->setTailCallKind(CallInst::TCK_NoTail);
    B.Insert(N);
    if (!N->getType()->isVoidTy()) sb.storeT(N);
    for (auto &[A, h] : errs) {
      unsigned save = sb.hole;
      sb.hole = h;
      sb.storeT(B.CreateLoad(B.getPtrTy(), A));
      sb.hole = save;
    }
    B.CreateRetVoid();
    ok = !sb.overflow;
    return F;
  }
  // tail stencil: same signature as Fn; loads the musttail call's operands from holes and
  // tail-calls. The emitter splices its epilogue in before the final branch.
  Function *tailStencil(Function *Fn, CallInst *CI, bool &ok) {
    Function *F = newFn(Fn->getFunctionType(), Fn->getCallingConv());
    for (unsigned i = 0; i < Fn->arg_size(); i++) F->addParamAttrs(i, AttrBuilder(C, Fn->getAttributes().getParamAttrs(i)));
    F->addRetAttrs(AttrBuilder(C, Fn->getAttributes().getRetAttrs()));
    BasicBlock *BB = BasicBlock::Create(C, "", F);
    IRBuilder<> B(BB);
    SB sb{B, frameFromX19(B)};
    SmallVector<OpMode, 8> plan;
    planOperands(CI, plan);
    SmallVector<Value *, 12> args;
    Value *callee = nullptr;
    for (unsigned i = 0; i < plan.size(); i++) {
      Value *op = CI->getOperand(i);
      bool isCallee = i == plan.size() - 1;
      Value *v = nullptr;
      switch (plan[i]) {
      case M_SLOT: v = sb.loadT(op->getType()); break;
      case M_KEEP: v = op; break;
      case M_SWIFTERR: {
        Argument *EA = nullptr;
        for (Argument &A : F->args()) if (A.hasSwiftErrorAttr()) EA = &A;
        if (!EA) { ok = false; return F; }
        B.CreateStore(sb.loadT(B.getPtrTy()), EA);
        v = EA;
        break;
      }
      case M_CALLEE: {
        auto *CF = dyn_cast<Function>(op);
        if (!CF || CF->isIntrinsic()) { ok = false; return F; }
        Function *D = Function::Create(CI->getFunctionType(), GlobalValue::ExternalLinkage, "__bl_callee", SM);
        D->setCallingConv(CF->getCallingConv());
        v = D;
        break;
      }
      }
      if (isCallee) callee = v; else args.push_back(v);
    }
    CallInst *N = B.CreateCall(CI->getFunctionType(), callee, args);
    N->setCallingConv(CI->getCallingConv());
    N->setAttributes(CI->getAttributes());
    N->setTailCallKind(CallInst::TCK_MustTail);
    if (F->getReturnType()->isVoidTy()) B.CreateRetVoid(); else B.CreateRet(N);
    ok = !sb.overflow;
    return F;
  }
  // entry stencil: same signature as Fn, stores args to holes 0..
  Function *entryStencil(Function *Fn, bool &ok) {
    Function *F = newFn(Fn->getFunctionType(), Fn->getCallingConv());
    for (unsigned i = 0; i < Fn->arg_size(); i++) F->addParamAttrs(i, AttrBuilder(C, Fn->getAttributes().getParamAttrs(i)));
    F->addRetAttrs(AttrBuilder(C, Fn->getAttributes().getRetAttrs()));
    BasicBlock *BB = BasicBlock::Create(C, "", F);
    IRBuilder<> B(BB);
    SB sb{B, frameFromX19(B)};
    for (Argument &A : F->args()) {
      if (A.hasSwiftErrorAttr()) sb.storeT(B.CreateLoad(B.getPtrTy(), &A));
      else sb.storeT(&A);
    }
    if (F->getReturnType()->isVoidTy()) B.CreateRetVoid();
    else B.CreateRet(PoisonValue::get(F->getReturnType()));
    ok = !sb.overflow;
    return F;
  }
  // return stencil: loads return value leaves from holes 0.., then the swifterror slot
  Function *retStencil(Function *Fn, bool &ok) {
    Function *F = newFn(Fn->getFunctionType(), Fn->getCallingConv());
    for (unsigned i = 0; i < Fn->arg_size(); i++) F->addParamAttrs(i, AttrBuilder(C, Fn->getAttributes().getParamAttrs(i)));
    F->addRetAttrs(AttrBuilder(C, Fn->getAttributes().getRetAttrs()));
    BasicBlock *BB = BasicBlock::Create(C, "", F);
    IRBuilder<> B(BB);
    SB sb{B, frameFromX19(B)};
    Value *rv = nullptr;
    if (!F->getReturnType()->isVoidTy()) rv = sb.loadT(F->getReturnType());
    for (Argument &A : F->args())
      if (A.hasSwiftErrorAttr()) B.CreateStore(sb.loadT(B.getPtrTy()), &A);
    if (rv) B.CreateRet(rv); else B.CreateRetVoid();
    ok = !sb.overflow;
    return F;
  }
};

// Structural signature of named struct types (names alone are not stable across modules).
static void structSig(Type *T, std::string &out, std::set<Type *> &seen) {
  if (auto *ST = dyn_cast<StructType>(T)) {
    if (ST->hasName()) {
      if (!seen.insert(T).second) return;
      out += ST->getName().str() + "={";
      if (ST->isOpaque()) out += "opaque";
      if (ST->isPacked()) out += "packed ";
      for (Type *E : ST->elements()) { std::string s; raw_string_ostream os(s); E->print(os); out += s + ","; }
      out += "}";
    }
    for (Type *E : ST->elements()) structSig(E, out, seen);
  } else if (auto *AT = dyn_cast<ArrayType>(T)) structSig(AT->getElementType(), out, seen);
  else if (auto *FT = dyn_cast<FunctionType>(T)) { structSig(FT->getReturnType(), out, seen); for (Type *P : FT->params()) structSig(P, out, seen); }
}

static std::string printFn(Function *F) {
  std::string s;
  raw_string_ostream os(s);
  F->print(os);
  // strip attribute group refs (#N), callee numbering (@__bl_callee.N) and the stencil name
  std::string r;
  r.reserve(s.size());
  for (size_t i = 0; i < s.size();) {
    if (s[i] == '#' && i + 1 < s.size() && isdigit(s[i + 1])) { i++; while (i < s.size() && isdigit(s[i])) i++; continue; }
    if (s.compare(i, 12, "@__bl_callee") == 0) { r += "@__bl_callee"; i += 12; while (i < s.size() && (s[i] == '.' || isdigit(s[i]))) i++; continue; }
    if (s.compare(i, 3, "@st") == 0 && i + 3 < s.size() && isdigit(s[i + 3])) { r += "@st"; i += 3; while (i < s.size() && isdigit(s[i])) i++; continue; }
    r += s[i++];
  }
  std::string extra = "|" + F->getAttributes().getAsString(AttributeList::FunctionIndex);
  std::set<Type *> seen;
  // struct types an attribute names (byval, sret, elementtype, ...): the text has only the name
  auto attrTypes = [&](AttributeList AL) {
    for (unsigned i : AL.indexes())
      for (Attribute A : AL.getAttributes(i))
        if (A.isTypeAttribute() && A.getValueAsType()) structSig(A.getValueAsType(), extra, seen);
  };
  structSig(F->getFunctionType(), extra, seen);
  attrTypes(F->getAttributes());
  for (auto &BB : *F) for (auto &I : BB) {
    if (auto *CB = dyn_cast<CallBase>(&I)) attrTypes(CB->getAttributes());
    if (auto *AI = dyn_cast<AllocaInst>(&I)) structSig(AI->getAllocatedType(), extra, seen);
    structSig(I.getType(), extra, seen);
    for (auto &O : I.operands()) structSig(O->getType(), extra, seen);
    if (auto *CB = dyn_cast<CallBase>(&I)) { extra += "|" + CB->getAttributes().getFnAttrs().getAsString(); structSig(CB->getFunctionType(), extra, seen); }
    if (auto *G = dyn_cast<GetElementPtrInst>(&I)) structSig(G->getSourceElementType(), extra, seen);
  }
  return r + extra;
}

// ---------------------------------------------------------------- target setup
struct Tgt {
  const Target *T = nullptr;
  std::unique_ptr<MCRegisterInfo> MRI;
  std::unique_ptr<MCAsmInfo> MAI;
  std::unique_ptr<MCSubtargetInfo> STI;
  std::unique_ptr<MCInstrInfo> MII;
  std::unique_ptr<MCContext> Ctx;
  std::unique_ptr<MCDisassembler> Dis;
  std::vector<int> gpr;   // MCRegister -> 0..30 gpr, 31 sp, 32 zr, -1 other
  std::vector<int> fprMask; // MCRegister -> mask of V regs 8..15 touched
  void init(const std::string &TT) {
    std::string err;
    T = TargetRegistry::lookupTarget(TT, err);
    Triple Tr(TT);
#if LLVM_VERSION_MAJOR >= 22
    const Triple &TA = Tr;
#else
    std::string TA = Tr.str();
#endif
    MRI.reset(T->createMCRegInfo(TA));
    MCTargetOptions MO;
    MAI.reset(T->createMCAsmInfo(*MRI, TA, MO));
    STI.reset(T->createMCSubtargetInfo(TA, "apple-a14", ""));
    MII.reset(T->createMCInstrInfo());
    Ctx.reset(new MCContext(Tr, MAI.get(), MRI.get(), STI.get()));
    Dis.reset(T->createMCDisassembler(*STI, *Ctx));
    gpr.assign(MRI->getNumRegs(), -1);
    fprMask.assign(MRI->getNumRegs(), 0);
    for (unsigned r = 1; r < MRI->getNumRegs(); r++) {
      std::string n = MRI->getName(r);
      if (n == "FP" || n == "W29") gpr[r] = 29;
      else if (n == "LR" || n == "W30") gpr[r] = 30;
      else if (n == "SP" || n == "WSP") gpr[r] = 31;
      else if (n == "XZR" || n == "WZR") gpr[r] = 32;
      else if ((n[0] == 'X' || n[0] == 'W') && n.size() > 1 && isdigit(n[1]) && n.find('_') == std::string::npos)
        gpr[r] = atoi(n.c_str() + 1);
      else if (strchr("BHSDQZ", n[0]) && n.size() > 1 && isdigit(n[1])) {
        // tuples like D8_D9 or Q8_Q9_Q10
        int m = 0;
        for (size_t i = 0; i < n.size();) {
          if (isdigit(n[i])) { int v = atoi(n.c_str() + i); if (v >= 8 && v <= 15) m |= 1 << v; while (i < n.size() && isdigit(n[i])) i++; }
          else i++;
        }
        fprMask[r] = m;
      }
    }
  }
};
static Tgt gT;

static std::unique_ptr<TargetMachine> makeTM(const std::string &TT, CodeGenOptLevel OL) {
  TargetOptions O;
  auto *TM = gT.T->createTargetMachine(Triple(TT), "apple-a14", "", O, Reloc::PIC_, std::nullopt, OL);
  return std::unique_ptr<TargetMachine>(TM);
}

// ---------------------------------------------------------------- stencil extraction
static Stencil extract(ArrayRef<uint8_t> bytes, std::vector<std::tuple<uint32_t, uint8_t, int64_t, std::string>> rel, SKind kind) {
  bool opStencil = kind == SK_OP;
  bool seenCall = false;
  Stencil s;
  size_t nw = bytes.size() / 4;
  std::vector<uint32_t> w(nw);
  memcpy(w.data(), bytes.data(), nw * 4);
  std::map<uint32_t, std::tuple<uint8_t, int64_t, std::string>> relAt;
  for (auto &[off, k, a, n] : rel) relAt[off / 4] = {k, a, n};
  uint32_t base = opStencil ? (1u << 20) : (1u << 19); // bit set per gpr holding the frame
  std::vector<int> newIndex(nw, -1);
  auto fail = [&](const std::string &why) { Stencil f; f.why = why; return f; };
  for (size_t i = 0; i < nw; i++) {
    uint32_t x = w[i];
    bool last = (i == nw - 1);
    if (x == 0xD65F03C0) { if (last && kind != SK_TAIL) continue; return fail("inner ret"); }
    if (kind == SK_TAIL && last) {
      bool isB = (x & 0xFC000000) == 0x14000000 && relAt.count(i), isBR = (x & 0xFFFFFC1F) == 0xD61F0000;
      if (!isB && !isBR) return fail("tail without branch");
      if (isBR && (base & (1u << ((x >> 5) & 31)))) return fail("tail through frame");
      newIndex[i] = s.code.size(); s.tail = s.code.size(); s.code.push_back(x);
      continue;
    }
    // incoming stack arguments, load pair form (X or D registers)
    if (kind == SK_ENTRY && ((x & 0xFFC003E0) == 0xA94003E0 || (x & 0xFFC003E0) == 0x6D4003E0)) {
      bool V = (x >> 26) & 1;
      int imm = ((int32_t)(x << 10) >> 25) + 2; // +16 bytes, scaled by 8
      if (imm > 63) return fail("stack arg offset");
      unsigned rt = x & 31, rt2 = (x >> 10) & 31;
      for (unsigned r : {rt, rt2}) {
        if (!V) { base &= ~(1u << r); if (r == 19 || r == 29) return fail("writes x19/x29"); if (r >= 20 && r <= 28) s.csrMask |= 1u << r; }
        else if (r >= 8 && r <= 15) return fail("writes v8-v15");
      }
      newIndex[i] = s.code.size();
      s.code.push_back((x & ~((0x7fu << 15) | (31u << 5))) | ((uint32_t)(imm & 0x7f) << 15) | (29u << 5));
      s.outRegs |= 1u << 31;
      continue;
    }
    // incoming stack arguments (entry stencils): [sp, #k] at entry == [x29, #16+k] after our prologue
    if (kind == SK_ENTRY && (x & 0x3B400000) == 0x39400000 && ((x >> 5) & 31) == 31) {
      unsigned size = x >> 30, V = (x >> 26) & 1, opc = (x >> 22) & 3;
      unsigned scale = (V && size == 0 && (opc & 2)) ? 4 : size;
      unsigned imm = ((x >> 10) & 0xfff) + (16 >> scale);
      if (imm > 0xfff) return fail("stack arg offset");
      newIndex[i] = s.code.size();
      s.code.push_back((x & ~((0xfffu << 10) | (31u << 5))) | (imm << 10) | (29u << 5));
      unsigned rt = x & 31;
      if (!V) { base &= ~(1u << rt); if (rt == 19 || rt == 29) return fail("writes x19/x29"); if (rt >= 20 && rt <= 28) s.csrMask |= 1u << rt; }
      else if (rt >= 8 && rt <= 15) return fail("writes v8-v15");
      s.outRegs |= 1u << 31; // marker: has stack args
      continue;
    }
    // prologue / epilogue pieces
    if ((x & 0xFF8003FF) == 0xD10003FF && seenCall) return fail("sp adjust after call");
    if ((x & 0xFF8003FF) == 0xD10003FF) { uint32_t imm = (x >> 10) & 0xfff; if (x & (1 << 22)) imm <<= 12; s.spFrame = std::max(s.spFrame, imm); continue; }
    if ((x & 0xFF8003FF) == 0x910003FF) continue; // add sp, sp, #imm
    if ((x & 0xFFC07FFF) == 0xA9007BFD || (x & 0xFFC07FFF) == 0xA9407BFD) continue;  // stp/ldp x29,x30,[sp,#imm]
    if ((x & 0xFFC07FFF) == 0xA9807BFD) { int imm = ((int32_t)(x << 10) >> 25) * 8; s.spFrame = std::max<uint32_t>(s.spFrame, -imm); continue; }
    if ((x & 0xFFC07FFF) == 0xA8C07BFD) continue;
    if ((x & 0xFF8003FF) == 0x910003FD) continue; // add x29, sp, #imm
    if ((x & 0xFFFFF000) == 0xF81F0000 && (x & 0x1F) == 30 && ((x >> 5) & 31) == 31) { s.spFrame = std::max(s.spFrame, 16u); continue; } // str x30,[sp,#-n]!
    if ((x & 0xFFE00C00) == 0xF8400400 && (x & 0x1F) == 30 && ((x >> 5) & 31) == 31) continue; // ldr x30,[sp],#n
    // base copies
    if ((x & 0xFFE0FFE0) == 0xAA0003E0) {
      unsigned d = x & 31, m = (x >> 16) & 31;
      if (base & (1u << m)) { base |= 1u << d; continue; }
    }
    if (x == 0xAA1D03FD) { newIndex[i] = s.code.size(); s.code.push_back(x); continue; } // mov x29,x29 marker
    // sentinel slot access
    bool isLdD = (x & 0xFFC00000) == 0xFD400000, isStD = (x & 0xFFC00000) == 0xFD000000;
    bool isLd = (x & 0xFFC00000) == 0xF9400000 || isLdD, isSt = (x & 0xFFC00000) == 0xF9000000 || isStD;
    unsigned rn = (x >> 5) & 31, rt = x & 31;
    if ((isLd || isSt) && (base & (1u << rn)) && !relAt.count(i)) {
      uint32_t off = ((x >> 10) & 0xfff) * 8;
      if (off < SENT_BASE || (off - SENT_BASE) % SENT_STEP) return fail("non-sentinel frame access");
      if (isSt && !isStD && (base & (1u << rt))) return fail("stores frame pointer");
      if (isLdD && rt >= 8 && rt <= 15) return fail("writes v8-v15");
      uint32_t idx = (off - SENT_BASE) / SENT_STEP;
      newIndex[i] = s.code.size();
      s.holes.push_back({(uint32_t)s.code.size(), (uint16_t)idx});
      s.code.push_back((x & ~((0xfffu << 10) | (31u << 5))) | (FRAME_REG << 5));
      if (isLd && !isLdD) { base &= ~(1u << rt); if (rt == 19 || rt == 29) return fail("writes x19/x29"); if (rt >= 20 && rt <= 28) s.csrMask |= 1u << rt; }
      continue;
    }
    // generic instruction: decode and check
    MCInst MI;
    uint64_t sz;
    if (gT.Dis->getInstruction(MI, sz, ArrayRef<uint8_t>(bytes.data() + i * 4, 4), i * 4, nulls()) != MCDisassembler::Success)
      return fail("undecodable");
    const MCInstrDesc &D = gT.MII->get(MI.getOpcode());
    StringRef nm = gT.MII->getName(MI.getOpcode());
    bool hasRel = relAt.count(i);
    if ((D.isBranch() || D.isReturn() || D.isIndirectBranch()) ) return fail(("branch " + nm).str());
    if (D.isCall() && !hasRel && nm != "BLR") return fail(("call " + nm).str());
    if (D.isCall()) seenCall = true;
    if ((nm == "ADR" || nm == "ADRP" || nm.ends_with("l")) && !hasRel && (nm == "ADR" || nm == "ADRP" || nm.starts_with("LDR") || nm.starts_with("PRFM")))
      return fail(("pcrel " + nm).str());
    bool spMem = false;
    for (unsigned k = 0; k < MI.getNumOperands(); k++) {
      const MCOperand &O = MI.getOperand(k);
      if (!O.isReg() || !O.getReg()) continue;
      unsigned r = O.getReg().id();
      int g = gT.gpr[r];
      bool def = k < D.getNumDefs();
      if (g >= 0 && g < 31 && !def && (base & (1u << g))) return fail(("frame use in " + nm).str());
      if (g == 29) return fail("x29 use");
      if (g == 31) { if (def) return fail(("sp write " + nm).str()); spMem = true; }
      if (def && g >= 0 && g < 31) {
        base &= ~(1u << g);
        if (g == 19) return fail("writes x19");
        if (g >= 20 && g <= 28) s.csrMask |= 1u << g;
      }
      if (def && gT.fprMask[r]) return fail("writes v8-v15");
    }
    for (MCPhysReg r : D.implicit_defs()) {
      int g = gT.gpr[r];
      if (g >= 0 && g < 31) { base &= ~(1u << g); if (g == 19 || g == 29) return fail("implicit x19/x29"); if (g >= 20 && g <= 28) s.csrMask |= 1u << g; }
    }
    if (spMem && !opStencil) return fail(std::string(kind == SK_ENTRY ? "entry" : kind == SK_RET ? "ret" : "tail") + " stack access " + nm.str());
    // writeback forms with sp base are sp writes (pre/post index): reject
    if (spMem && (nm.contains("pre") || nm.contains("post"))) return fail("sp writeback");
    newIndex[i] = s.code.size();
    s.code.push_back(x);
  }
  for (auto &[wi, t] : relAt) {
    if (newIndex[wi] < 0) return fail("reloc on dropped insn");
    auto &[k, a, n] = t;
    s.relocs.push_back({(uint32_t)newIndex[wi], k, a, n});
  }
  if (kind == SK_TAIL && s.tail < 0) return fail("tail missing");
  if (!opStencil) {
    // record GPR outputs (return stencils): written x0..x28
    for (size_t i = 0; i < s.code.size(); i++) {
      MCInst MI; uint64_t sz;
      uint8_t b[4]; memcpy(b, &s.code[i], 4);
      if (gT.Dis->getInstruction(MI, sz, ArrayRef<uint8_t>(b, 4), 0, nulls()) != MCDisassembler::Success) continue;
      const MCInstrDesc &D = gT.MII->get(MI.getOpcode());
      for (unsigned k = 0; k < D.getNumDefs() && k < MI.getNumOperands(); k++)
        if (MI.getOperand(k).isReg()) { int g = gT.gpr[MI.getOperand(k).getReg().id()]; if (g >= 0 && g < 29) s.outRegs |= 1u << g; }
      if (D.isCall() && kind != SK_TAIL) return fail("call in entry/ret");
    }
  }
  s.spFrame = (s.spFrame + 15) & ~15u;
  s.ok = true;
  return s;
}

// compile scratch module, extract each stencil
static void compileStencils(Module &SM, const std::string &TT, std::vector<std::pair<std::string, Function *>> &todo,
                            std::vector<std::pair<std::string, Stencil>> &out) {
  if (todo.empty()) return;
  auto TM = makeTM(TT, CodeGenOptLevel::Default);
  SmallVector<char, 0> buf;
  {
    raw_svector_ostream os(buf);
    legacy::PassManager PM;
    if (TM->addPassesToEmitFile(PM, os, nullptr, CodeGenFileType::ObjectFile)) { errs() << "cannot emit\n"; exit(1); }
    PM.run(SM);
  }
  auto Obj = object::ObjectFile::createObjectFile(MemoryBufferRef(StringRef(buf.data(), buf.size()), "st"));
  if (!Obj) { errs() << "bad stencil object\n"; exit(1); }
  auto *MO = cast<object::MachOObjectFile>(Obj->get());
  object::SectionRef text;
  for (auto &S : MO->sections()) { auto n = S.getName(); if (n && *n == "__text") text = S; }
  StringRef data = cantFail(text.getContents());
  std::vector<std::pair<uint64_t, std::string>> syms;
  for (auto &Sym : MO->symbols()) {
    auto sec = Sym.getSection();
    if (!sec || *sec == MO->section_end() || **sec != text) continue;
    syms.push_back({cantFail(Sym.getAddress()), cantFail(Sym.getName()).str()});
  }
  std::sort(syms.begin(), syms.end());
  std::map<std::string, std::pair<uint64_t, uint64_t>> range;
  // end = next symbol at a higher address (local labels such as ltmp0 can share an address)
  for (size_t i = 0; i < syms.size(); i++) {
    size_t j = i + 1;
    while (j < syms.size() && syms[j].first == syms[i].first) j++;
    range[syms[i].second] = {syms[i].first, j < syms.size() ? syms[j].first : data.size()};
  }
  // relocations
  struct R { uint64_t off; uint8_t kind; int64_t add; std::string sym; bool ext; };
  std::vector<R> rels;
  int64_t pendingAdd = 0;
  std::vector<object::RelocationRef> rr(text.relocations().begin(), text.relocations().end());
  // Mach-O relocations are stored in reverse; ADDEND precedes its partner in file order.
  for (auto &Rl : rr) {
    auto RE = MO->getRelocation(Rl.getRawDataRefImpl());
    unsigned type = MO->getAnyRelocationType(RE);
    if (type == 10) { int64_t a = MO->getPlainRelocationSymbolNum(RE); if (a & 0x800000) a -= 0x1000000; pendingAdd = a; continue; }
    R r{Rl.getOffset(), (uint8_t)type, pendingAdd, "", (bool)MO->getPlainRelocationExternal(RE)};
    pendingAdd = 0;
    if (r.ext) { auto si = Rl.getSymbol(); r.sym = cantFail(si->getName()).str(); }
    rels.push_back(r);
  }
  for (auto &[key, F] : todo) {
    std::string nm = "_" + F->getName().str();
    auto it = range.find(nm);
    Stencil s;
    if (it == range.end()) { s.why = "no symbol"; out.push_back({key, s}); continue; }
    auto [b, e] = it->second;
    std::vector<std::tuple<uint32_t, uint8_t, int64_t, std::string>> rl;
    bool bad = false;
    for (auto &r : rels) if (r.off >= b && r.off < e) {
      if (!r.ext) { bad = true; break; }
      std::string sym = r.sym;
      if (StringRef(sym).starts_with("___bl_callee")) sym = "___bl_callee";
      if (r.kind != R_BR26 && r.kind != R_PAGE21 && r.kind != R_PAGEOFF12 && r.kind != R_GOTPAGE && r.kind != R_GOTOFF) { bad = true; break; }
      rl.push_back({(uint32_t)(r.off - b), r.kind, r.add, sym});
    }
    if (bad) s.why = "local/odd reloc";
    else s = extract(ArrayRef<uint8_t>((const uint8_t *)data.data() + b, e - b), rl, gKind.count(F) ? gKind[F] : SK_OP);
    if (getenv("BL_DUMP")) { // debugging aid: raw stencil words and the result
      errs() << "stencil " << nm << " kind " << (gKind.count(F) ? gKind[F] : SK_OP) << " ok " << s.ok << " " << s.why << "\n";
      for (uint64_t o = b; o + 4 <= e; o += 4) errs() << format("  %08x\n", *(const uint32_t *)(data.data() + o));
    }
    out.push_back({key, s});
  }
}

// ---------------------------------------------------------------- emitter
enum FixKind : uint8_t { F_B26, F_B19 };
struct ORel { uint32_t off; uint8_t kind; int64_t addend; const GlobalValue *gv; std::string name; };

struct FuncOut {
  Function *F;
  std::vector<uint32_t> code;
  std::vector<ORel> rels;
  uint32_t enc;
};

// Process-wide lookup state for stable keys (see Emitter::Key). Guarded by the lock split() holds.
static std::unordered_map<std::string, uint32_t> gCanonId;  // canonical text -> number (from 1)
struct StableHit { const Stencil *st; bool buildFailed; };
static std::unordered_map<std::string, StableHit> gStable;  // stable key -> what the full lookup found
static std::unordered_map<std::string, std::string> gStableText; // SWIFT_BASELINE_CHECK_KEYS: stable key -> text at first use
static uint64_t gStableHits = 0;

struct Emitter {
  Module &M;
  const DataLayout &DL;
  StencilGen &SG;
  bool genMode;
  std::vector<std::pair<std::string, Function *>> *todo;
  std::unordered_map<std::string, const Stencil *> fast; // fast key -> stencil
  std::unordered_map<std::string, std::string> pendingFast; // gen mode: fast -> stable key
  std::unordered_map<std::string, std::string> fastText;    // SWIFT_BASELINE_CHECK_KEYS: fast key -> text at first use
  std::map<std::string, unsigned> reasons;
  uint64_t stats_insts = 0;
  double missTime = 0; uint64_t misses = 0;

  Emitter(Module &M, StencilGen &SG, bool gen, std::vector<std::pair<std::string, Function *>> *todo)
      : M(M), DL(M.getDataLayout()), SG(SG), genMode(gen), todo(todo) {}

  // A stencil is found through a key made of the instruction's own state and the identity of the
  // types, attribute lists, constants and intrinsics it names. Two forms are built side by side:
  //   f  identities are pointers: good inside one module (one LLVMContext); as before
  //   s  identities are numbers given to canonical text: good for the whole process, so a later
  //      module of the same compiler process finds the stencil without building and printing
  //      the stencil function again
  // `stable` goes false when something named has no canonical text here; then only f is used.
  struct Key { std::string f, s; bool stable = true; };
  DenseMap<const void *, uint32_t> idOf; // this module: pointer -> number of its canonical text (0: none)
  template <class Text> uint32_t canonId(const void *p, Text text) {
    auto it = idOf.find(p);
    if (it != idOf.end()) return it->second;
    std::string t; uint32_t id = 0;
    if (text(t)) id = gCanonId.try_emplace(std::move(t), (uint32_t)gCanonId.size() + 1).first->second;
    idOf[p] = id;
    return id;
  }
  static void typeText(Type *T, std::string &t) {
    { raw_string_ostream os(t); T->print(os); }
    t += "|";
    std::set<Type *> seen;
    structSig(T, t, seen);
    t += "|";
  }
  static void attrText(AttributeList AL, std::string &t) {
    std::set<Type *> seen;
    for (unsigned i : AL.indexes()) {
      t += std::to_string(i) + "=" + AL.getAsString(i) + ";";
      for (Attribute A : AL.getAttributes(i))
        if (A.isTypeAttribute() && A.getValueAsType()) structSig(A.getValueAsType(), t, seen);
    }
    t += "|";
  }
  static void kRaw(Key &k, const void *d, size_t n) { k.f.append((const char *)d, n); k.s.append((const char *)d, n); }
  static void kByte(Key &k, char c) { k.f.push_back(c); k.s.push_back(c); }
  static void kId(Key &k, const void *p, uint32_t id) {
    k.f.append((const char *)&p, sizeof(p));
    if (!id) k.stable = false;
    k.s.append((const char *)&id, sizeof(id));
  }
  void kType(Key &k, Type *T) { kId(k, T, canonId(T, [&](std::string &t) { t = "T:"; typeText(T, t); return true; })); }
  void kAttrs(Key &k, AttributeList AL) {
    const void *p = AL.getRawPointer();
    if (!p) { kId(k, p, 0xFFFFFFFFu); return; } // the empty list
    kId(k, p, canonId(p, [&](std::string &t) { t = "A:"; attrText(AL, t); return true; }));
  }
  void kConst(Key &k, Value *V) {
    kId(k, V, canonId(V, [&](std::string &t) {
      auto *CI = dyn_cast<ConstantInt>(V);
      if (!CI) return false; // metadata and other kept operands: no canonical text, fast key only
      t = "C:"; typeText(CI->getType(), t);
      SmallString<40> d; CI->getValue().toString(d, 16, false); t += d.str();
      return true;
    }));
  }
  void kIntrinsic(Key &k, Function *CF) {
    kId(k, CF, canonId(CF, [&](std::string &t) {
      t = "I:" + CF->getName().str() + "|"; typeText(CF->getFunctionType(), t); attrText(CF->getAttributes(), t);
      return true;
    }));
  }
  void kAsm(Key &k, InlineAsm *IA) {
    kId(k, IA, canonId(IA, [&](std::string &t) {
      t = "S:" + IA->getAsmString().str(); t.push_back('\1'); t += IA->getConstraintString().str(); t.push_back('\1');
      t.push_back(IA->hasSideEffects() ? '1' : '0'); t.push_back(IA->isAlignStack() ? '1' : '0');
      t.push_back(IA->canThrow() ? '1' : '0'); t += std::to_string((int)IA->getDialect()) + "|";
      typeText(IA->getFunctionType(), t);
      return true;
    }));
  }
  // what the entry, return and tail stencils take from the function: type, return and parameter attributes, convention
  void kFn(Key &k, Function &Fn) {
    kType(k, Fn.getFunctionType());
    AttributeList AL = Fn.getAttributes();
    SmallVector<AttributeSet, 12> ps;
    for (unsigned i = 0; i < Fn.arg_size(); i++) ps.push_back(AL.getParamAttrs(i));
    kAttrs(k, AttributeList::get(Fn.getContext(), AttributeSet(), AL.getRetAttrs(), ps));
    kByte(k, (char)Fn.getCallingConv());
  }

  // Key for an instruction's stencil
  void instKey(Instruction *I, Key &k) {
    kByte(k, (char)I->getOpcode());
    kType(k, I->getType());
    SmallVector<OpMode, 8> plan;
    planOperands(I, plan);
    for (unsigned i = 0; i < plan.size(); i++) {
      kByte(k, (char)plan[i]);
      Value *o = I->getOperand(i);
      kType(k, o->getType());
      if (plan[i] == M_KEEP) kConst(k, o);
      if (plan[i] == M_CALLEE) {
        auto *CF = dyn_cast<Function>(o);
        if (CF && CF->isIntrinsic()) kIntrinsic(k, CF); else if (auto *IA = dyn_cast<InlineAsm>(o)) kAsm(k, IA);
        else { uint64_t cc = CF ? (uint64_t)CF->getCallingConv() : 0; kRaw(k, &cc, sizeof(cc)); }
      }
    }
    if (auto *C = dyn_cast<CmpInst>(I)) kByte(k, (char)C->getPredicate());
    if (auto *CB = dyn_cast<CallBase>(I)) {
      kType(k, CB->getFunctionType()); kAttrs(k, CB->getAttributes());
      kByte(k, (char)CB->getCallingConv());
    }
    // State the stencil's copy of the instruction keeps besides its operands. The list is the one
    // the IR itself uses to tell two instructions apart (Instruction::hasSameSpecialState), minus
    // what opStencil normalises away (alignment of plain loads and stores, tail-call kind, flags).
    auto addU = [&](uint64_t v) { kRaw(k, &v, sizeof(v)); };
    if (auto *L = dyn_cast<LoadInst>(I)) {
      kByte(k, L->isVolatile()); kByte(k, (char)L->getOrdering()); kByte(k, (char)L->getSyncScopeID());
      if (L->isAtomic()) addU(L->getAlign().value());
    }
    if (auto *S = dyn_cast<StoreInst>(I)) {
      kByte(k, S->isVolatile()); kByte(k, (char)S->getOrdering()); kByte(k, (char)S->getSyncScopeID());
      if (S->isAtomic()) addU(S->getAlign().value());
    }
    if (auto *R = dyn_cast<AtomicRMWInst>(I)) {
      kByte(k, (char)R->getOperation()); kByte(k, R->isVolatile()); kByte(k, (char)R->getOrdering());
      kByte(k, (char)R->getSyncScopeID()); addU(R->getAlign().value());
    }
    if (auto *X = dyn_cast<AtomicCmpXchgInst>(I)) {
      kByte(k, X->isVolatile()); kByte(k, X->isWeak()); kByte(k, (char)X->getSuccessOrdering());
      kByte(k, (char)X->getFailureOrdering()); kByte(k, (char)X->getSyncScopeID()); addU(X->getAlign().value());
    }
    if (auto *Fe = dyn_cast<FenceInst>(I)) { kByte(k, (char)Fe->getOrdering()); kByte(k, (char)Fe->getSyncScopeID()); }
    if (auto *A = dyn_cast<AllocaInst>(I)) {
      kType(k, A->getAllocatedType()); addU(A->getAlign().value()); kByte(k, A->isUsedWithInAlloca()); kByte(k, A->isSwiftError());
    }
    if (auto *SV = dyn_cast<ShuffleVectorInst>(I)) for (int x : SV->getShuffleMask()) kRaw(k, &x, 4);
    if (auto *G = dyn_cast<GetElementPtrInst>(I)) kType(k, G->getSourceElementType());
    if (auto *E = dyn_cast<ExtractValueInst>(I)) for (unsigned x : E->indices()) kRaw(k, &x, 4);
    if (auto *E = dyn_cast<InsertValueInst>(I)) for (unsigned x : E->indices()) kRaw(k, &x, 4);
  }

  // keep the scratch module tiny outside gen mode: printing walks the whole module
  void dropDeadDecls() {
    for (auto it = SG.SM->begin(); it != SG.SM->end();) { Function &D = *it++; if (D.isDeclaration() && D.use_empty()) D.eraseFromParent(); }
  }
  // look up (or in gen mode, request) the stencil for a stable-key builder
  template <class Build>
  const Stencil *lookup(const Key &K, Build build, std::string &why) {
    const std::string &fk = K.f;
    auto it = fast.find(fk);
    static Stencil dummy = [] { Stencil d; d.ok = true; return d; }();
    static const bool checkKeys = getenv("SWIFT_BASELINE_CHECK_KEYS") != nullptr;
    // Stable keys are off while a process fills the cache: what a key finds changes as stencils are added.
    static const bool stableOn = !getenv("SWIFT_BASELINE_GEN") && !getenv("SWIFT_BASELINE_NO_STABLE_KEYS");
    const bool useStable = stableOn && !genMode && K.stable;
    auto textNow = [&]() {
      bool ok2;
      Function *SF2 = build(ok2);
      std::string t = ok2 ? printFn(SF2) : std::string("!build");
      SF2->eraseFromParent();
      if (!genMode) dropDeadDecls();
      return t;
    };
    if (checkKeys && it != fast.end()) {
      // Self-check (slow, test runs only): a key must determine the text of the stencil function.
      // Build the function again for this use and compare with the text of the key's first use.
      std::string t = textNow();
      if (fastText[fk] != t) {
        errs() << "baseline: one fast key, two stencil functions\n--- first\n" << fastText[fk] << "\n--- now\n" << t << "\n";
        abort();
      }
    }
    if (it != fast.end()) { if (!it->second && genMode) return &dummy; if (!it->second) why = "stencil pending"; else if (!it->second->ok) why = "stencil: " + it->second->why; return it->second && it->second->ok ? it->second : nullptr; }
    if (useStable) {
      auto st = gStable.find(K.s);
      if (st != gStable.end()) {
        if (checkKeys) {
          std::string t = textNow();
          if (gStableText[K.s] != t) {
            errs() << "baseline: one stable key, two stencil functions\n--- first\n" << gStableText[K.s] << "\n--- now\n" << t << "\n";
            abort();
          }
          fastText[fk] = std::move(t);
        }
        gStableHits++;
        const Stencil *c = st->second.st;
        fast[fk] = c;
        if (!c) { why = st->second.buildFailed ? "stencil build" : "stencil missing"; return nullptr; }
        if (!c->ok) why = "stencil: " + c->why;
        return c->ok ? c : nullptr;
      }
    }
    auto remember = [&](const Stencil *c, bool buildFailed) { if (useStable) gStable[K.s] = {c, buildFailed}; };
    double tm0 = cpuNow();
    struct Acc { double &t; double t0; ~Acc() { t += cpuNow() - t0; } } acc{missTime, tm0};
    misses++;
    bool ok;
    Function *SF = build(ok);
    if (checkKeys) { fastText[fk] = ok ? printFn(SF) : std::string("!build"); if (useStable) gStableText[K.s] = fastText[fk]; }
    if (!ok) { SF->eraseFromParent(); fast[fk] = nullptr; remember(nullptr, true); why = "stencil build"; return nullptr; }
    std::string key = printFn(SF);
    Stencil *c = cacheFind(key);
    // A text found in the cache was verified when its stencil was built; only new text is verified.
    if (!c && verifyFunction(*SF, nullptr)) { SF->eraseFromParent(); fast[fk] = nullptr; remember(nullptr, true); why = "stencil build"; return nullptr; }
    if (c) {
      SF->eraseFromParent();
      if (!genMode) dropDeadDecls();
      fast[fk] = c; remember(c, false);
      if (!c->ok) why = "stencil: " + c->why;
      return c->ok ? c : nullptr;
    }
    if (genMode) {
      if (!pendingFast.count(key)) { todo->push_back({key, SF}); pendingFast[key] = fk; }
      else SF->eraseFromParent();
      fast[fk] = nullptr;
      return &dummy;
    }
    SF->eraseFromParent();
    dropDeadDecls();
    fast[fk] = nullptr; remember(nullptr, false);
    why = "stencil missing";
    return nullptr;
  }

  // ---- per function state
  Function *F;
  std::vector<uint32_t> code;
  std::vector<ORel> rels;
  DenseMap<const Value *, int> slotOf; // first slot
  int nslots = 0, tempBase = 0, tempTop = 0, maxTemp = 0;
  DenseMap<const AllocaInst *, int64_t> allocaOff;
  int64_t allocaBytes = 0;
  uint32_t csr = 0, maxSp = 0;
  std::vector<std::tuple<uint32_t, FixKind, const BasicBlock *, int>> fix; // word, kind, target bb, or stub id
  DenseMap<const BasicBlock *, uint32_t> bbAt;
  std::string why;
  int errSlot = -1;
  DenseMap<const Value *, int> errSlots;

  void w(uint32_t x) { code.push_back(x); }
  // slots 0..4095 via x19, then x28, x27, x26 (each base covers 32 KiB)
  static constexpr unsigned kBases[4] = {19, 28, 27, 26};
  uint32_t basesUsed = 0;
  uint32_t slotRef(int slot) {
    unsigned b = kBases[std::min(slot >> 12, 3)];
    if (slot >= 4 * 4096) b = 19; // checked later (frame too large)
    basesUsed |= 1u << b;
    return ((uint32_t)(slot & 0xfff) << 10) | (b << 5);
  }
  uint32_t ldrX(unsigned rt, int slot) { return 0xF9400000 | slotRef(slot) | rt; }
  uint32_t strX(unsigned rt, int slot) { return 0xF9000000 | slotRef(slot) | rt; }
  void movImm(unsigned rd, uint64_t v) {
    bool first = true;
    for (int hw = 0; hw < 4; hw++) {
      uint32_t part = (v >> (16 * hw)) & 0xffff;
      if (!part && !(first && hw == 3)) continue;
      w((first ? 0xD2800000 : 0xF2800000) | (hw << 21) | (part << 5) | rd);
      first = false;
    }
    if (first) w(0xD2800000 | rd);
  }
  void addImm(unsigned rd, unsigned rn, int64_t v) { // rd = rn + v (rn may be sp=31)
    if (v == 0) { if (rd != rn) w(0x91000000 | (rn << 5) | rd); return; }
    uint64_t a = v < 0 ? -v : v;
    uint32_t op = v < 0 ? 0xD1000000 : 0x91000000;
    if (a < 4096) { w(op | (a << 10) | (rn << 5) | rd); return; }
    if (a < (1u << 24)) {
      w(op | (1 << 22) | ((a >> 12) << 10) | (rn << 5) | rd);
      if (a & 0xfff) w(op | ((a & 0xfff) << 10) | (rd << 5) | rd);
      return;
    }
    movImm(9, v); w(0x8B090000 | (rn << 5) | rd); // add rd, rn, x9 (rn != sp)
  }
  void symAddr(unsigned rd, const GlobalValue *GV, int64_t off) {
    bool got = !GV->isDSOLocal() || GV->hasExternalWeakLinkage();
    if (got) {
      rels.push_back({(uint32_t)code.size() * 4, R_GOTPAGE, 0, GV, ""}); w(0x90000000 | rd);
      rels.push_back({(uint32_t)code.size() * 4, R_GOTOFF, 0, GV, ""}); w(0xF9400000 | (rd << 5) | rd);
      if (off) addImm(rd, rd, off);
    } else {
      int64_t a = (off > -(1 << 23) && off < (1 << 23)) ? off : 0;
      rels.push_back({(uint32_t)code.size() * 4, R_PAGE21, a, GV, ""}); w(0x90000000 | rd);
      rels.push_back({(uint32_t)code.size() * 4, R_PAGEOFF12, a, GV, ""}); w(0x91000000 | (rd << 5) | rd);
      if (off != a) addImm(rd, rd, off - a);
    }
  }
  // materialize a constant leaf into x8; returns false if unsupported
  bool constLeaves(Constant *C, SmallVectorImpl<std::pair<int, uint64_t>> &dummy, std::vector<std::function<void()>> &gen) {
    Type *T = C->getType();
    if (T->isStructTy() || T->isArrayTy()) {
      unsigned n = T->isStructTy() ? T->getStructNumElements() : T->getArrayNumElements();
      for (unsigned i = 0; i < n; i++) {
        Constant *E = C->getAggregateElement(i);
        if (!E || !constLeaves(E, dummy, gen)) return false;
      }
      return true;
    }
    if (isa<UndefValue>(C) || isa<ConstantPointerNull>(C) || isa<ConstantAggregateZero>(C)) {
      int n = numLeaves(T); if (n < 0) return false;
      for (int i = 0; i < n; i++) gen.push_back([this] { w(0xAA1F03E8); }); // mov x8, xzr
      return true;
    }
    if (auto *CI = dyn_cast<ConstantInt>(C)) {
      if (CI->getBitWidth() <= 64) { uint64_t v = CI->getZExtValue(); gen.push_back([this, v] { movImm(8, v); }); return true; }
      if (CI->getBitWidth() <= 2048) {
        APInt a = CI->getValue();
        for (unsigned k = 0; k < CI->getBitWidth(); k += 64) {
          uint64_t v = a.lshr(k).trunc(std::min(64u, CI->getBitWidth() - k)).getZExtValue();
          gen.push_back([this, v] { movImm(8, v); });
        }
        return true;
      }
      return false;
    }
    if (auto *CF = dyn_cast<ConstantFP>(C)) {
      if (!T->isFloatTy() && !T->isDoubleTy()) return false;
      uint64_t v = CF->getValueAPF().bitcastToAPInt().getZExtValue();
      gen.push_back([this, v] { movImm(8, v); });
      return true;
    }
    // pointer-ish: global + offset (possibly through casts)
    APInt off(64, 0);
    Constant *base = C;
    if (auto *CE = dyn_cast<ConstantExpr>(C)) {
      if (CE->getOpcode() == Instruction::IntToPtr) {
        if (auto *I = dyn_cast<ConstantInt>(CE->getOperand(0))) { uint64_t v = I->getZExtValue(); gen.push_back([this, v] { movImm(8, v); }); return true; }
      }
      if (CE->getOpcode() == Instruction::PtrToInt && CE->getType()->isIntegerTy(64)) base = CE->getOperand(0);
    }
    Value *stripped = base->stripAndAccumulateConstantOffsets(DL, off, true);
    if (auto *GV = dyn_cast<GlobalValue>(stripped)) {
      if (isa<GlobalIFunc>(GV)) return false;
      if (!T->isPointerTy() && !T->isIntegerTy(64)) return false;
      int64_t o = off.getSExtValue();
      gen.push_back([this, GV, o] { symAddr(8, GV, o); });
      return true;
    }
    return false;
  }
  // slots holding the leaves of V (materializes constants into temp slots)
  bool leaves(Value *V, SmallVectorImpl<int> &out) {
    int n = numLeaves(V->getType());
    if (n < 0) { why = "type"; return false; }
    if (auto *C = dyn_cast<Constant>(V)) {
      SmallVector<std::pair<int, uint64_t>, 1> d;
      std::vector<std::function<void()>> gen;
      if (!constLeaves(C, d, gen)) { why = "constant"; return false; }
      for (auto &g : gen) { int t = tempTop++; g(); w(strX(8, t)); out.push_back(t); }
      return true;
    }
    if (auto *AI = dyn_cast<AllocaInst>(V); AI && AI->isSwiftError()) { why = "swifterror as value"; return false; }
    auto it = slotOf.find(V);
    if (it == slotOf.end()) { why = "operand without slot"; return false; }
    for (int i = 0; i < n; i++) out.push_back(it->second + i);
    return true;
  }
  void copySlot(int from, int to) { if (from != to) { w(ldrX(8, from)); w(strX(8, to)); } }

  Instruction *curI = nullptr;
  void place(const Stencil *S, ArrayRef<int> holes, const GlobalValue *callee) {
    for (auto &h : S->holes) if (h.idx >= holes.size()) {
      errs() << "hole mismatch " << h.idx << " >= " << holes.size() << " in " << F->getName() << "\n";
      if (curI) errs() << *curI << "\n";
      exit(3);
    }
    uint32_t start = code.size();
    code.insert(code.end(), S->code.begin(), S->code.end());
    for (auto &h : S->holes) code[start + h.word] = (code[start + h.word] & ~(31u << 5)) | slotRef(holes[h.idx]);
    for (auto &r : S->relocs) {
      if (r.sym == "___bl_callee") rels.push_back({(start + r.word) * 4, r.kind, 0, callee, ""});
      else rels.push_back({(start + r.word) * 4, r.kind, r.addend, nullptr, r.sym});
    }
    csr |= S->csrMask;
    maxSp = std::max(maxSp, S->spFrame);
  }

  bool opInst(Instruction *I) {
    SmallVector<OpMode, 8> plan;
    planOperands(I, plan);
    SmallVector<int, 16> holes;
    const GlobalValue *callee = nullptr;
    for (unsigned i = 0; i < plan.size(); i++) {
      Value *o = I->getOperand(i);
      if (plan[i] == M_SLOT) { if (!leaves(o, holes)) return false; }
      else if (plan[i] == M_SWIFTERR) {
        auto it = errSlots.find(o);
        if (it == errSlots.end()) { why = "swifterror operand"; return false; }
        holes.push_back(it->second);
      } else if (plan[i] == M_CALLEE) {
        if (auto *CF = dyn_cast<Function>(o); CF && !CF->isIntrinsic()) callee = CF;
      }
    }
    if (!I->getType()->isVoidTy()) {
      auto it = slotOf.find(I);
      int n = numLeaves(I->getType());
      for (int i = 0; i < n; i++) holes.push_back(it->second + i);
    }
    // swifterror in/out holes come after results in the stencil (their hole index was
    // assigned in operand order); the stencil stores back to the same hole index.
    if (holes.size() > SENT_MAX) { why = "too many holes"; return false; }
    Key fk;
    instKey(I, fk);
    const Stencil *S = lookup(fk, [&](bool &ok) { return SG.opStencil(I, ok); }, why);
    if (!S) return false;
    place(S, holes, callee);
    return true;
  }

  // copies for phis of `to` along edge from `from`
  bool phiCopies(BasicBlock *from, BasicBlock *to) {
    SmallVector<std::pair<SmallVector<int, 4>, int>, 8> moves; // src leaves, dst slot
    bool conflict = false;
    for (PHINode &P : to->phis()) {
      Value *in = P.getIncomingValueForBlock(from);
      if (auto *IP = dyn_cast<PHINode>(in); IP && IP->getParent() == to) conflict = true;
    }
    SmallVector<std::pair<int, int>, 16> pairs; // src slot -> dst slot
    for (PHINode &P : to->phis()) {
      SmallVector<int, 4> src;
      if (!leaves(P.getIncomingValueForBlock(from), src)) return false;
      int d = slotOf[&P];
      for (unsigned i = 0; i < src.size(); i++) pairs.push_back({src[i], d + (int)i});
    }
    if (!conflict) { for (auto &[s, d] : pairs) copySlot(s, d); return true; }
    SmallVector<int, 16> tmp;
    for (auto &[s, d] : pairs) { int t = tempTop++; copySlot(s, t); tmp.push_back(t); }
    for (unsigned i = 0; i < pairs.size(); i++) copySlot(tmp[i], pairs[i].second);
    return true;
  }
  void branchTo(const BasicBlock *bb) { fix.push_back({(uint32_t)code.size(), F_B26, bb, 0}); w(0x14000000); }

  bool fail(const std::string &r) { if (why.empty()) why = r; return false; }

  bool emitFunction(Function &Fn, FuncOut &out) {
    F = &Fn; code.clear(); rels.clear(); slotOf.clear(); allocaOff.clear(); fix.clear(); bbAt.clear(); errSlots.clear();
    nslots = 0; allocaBytes = 0; csr = 0; maxSp = 0; why.clear(); maxTemp = 0; basesUsed = 0; tailKeep = 0; tailSites.clear();
    isAsync = false;
    // extended (async) frame record, as the regular path builds it: a swiftasync function that
    // makes a call other than its final tail call, or asks for the context slot
    for (Argument &A : Fn.args()) if (A.hasAttribute(Attribute::SwiftAsync)) isAsync = true;
    if (isAsync) {
      bool need = false;
      for (BasicBlock &BB : Fn) for (Instruction &I : BB) if (auto *CB = dyn_cast<CallBase>(&I)) {
        auto *CI = dyn_cast<CallInst>(CB);
        if (CI && CI->isMustTailCall()) continue;
        if (isa<InlineAsm>(CB->getCalledOperand())) continue;
        if (auto *CF = CB->getCalledFunction(); CF && CF->isIntrinsic()) {
          auto id = CF->getIntrinsicID();
          if (id == Intrinsic::swift_async_context_addr) need = true;
          if (id == Intrinsic::lifetime_start || id == Intrinsic::lifetime_end || id == Intrinsic::assume || id == Intrinsic::expect) continue;
        }
        need = true;
      }
      isAsync = need;
      hasAsyncArg = true;
    }
    if (Fn.hasPersonalityFn() || Fn.hasPrefixData() || Fn.hasPrologueData() || Fn.isVarArg() || Fn.hasSection())
      return fail("function attrs");
    // Attributes that make the regular code generator add code this emitter does not write
    // (stack canaries, sanitizer and instrumentation hooks, pointer signing, ...): regular path.
    if (Fn.hasGC()) return fail("function attrs");
    for (Attribute::AttrKind k : {Attribute::StackProtect, Attribute::StackProtectReq, Attribute::StackProtectStrong,
                                  Attribute::SafeStack, Attribute::ShadowCallStack, Attribute::Naked, Attribute::ReturnsTwice,
                                  Attribute::SanitizeAddress, Attribute::SanitizeHWAddress, Attribute::SanitizeMemTag,
                                  Attribute::SanitizeMemory, Attribute::SanitizeThread})
      if (Fn.hasFnAttribute(k)) return fail(k == Attribute::StackProtect || k == Attribute::StackProtectReq || k == Attribute::StackProtectStrong ? "stack protector" : "function attrs");
    for (const char *k : {"patchable-function-entry", "patchable-function", "instrument-function-entry", "instrument-function-exit",
                          "instrument-function-entry-inlined", "function-instrument", "fentry-call", "sign-return-address",
                          "branch-target-enforcement", "ptrauth-returns", "ptrauth-calls", "ptrauth-auth-traps", "ptrauth-indirect-gotos"})
      if (Fn.hasFnAttribute(k)) return fail("function attrs");
    if (Fn.getAlign() && Fn.getAlign()->value() > 4) return fail("function align");
    // assign slots
    for (Argument &A : Fn.args()) {
      if (A.hasSwiftErrorAttr()) { errSlots[&A] = nslots++; continue; }
      int n = numLeaves(A.getType()); if (n < 0) return fail("arg type");
      slotOf[&A] = nslots; nslots += n;
    }
    for (BasicBlock &BB : Fn) for (Instruction &I : BB) {
      if (auto *AI = dyn_cast<AllocaInst>(&I)) {
        if (AI->isSwiftError()) { errSlots[AI] = nslots++; continue; }
        if (AI->getAlign().value() > 16) return fail("alloca align");
        if (AI->isStaticAlloca()) {
          int64_t sz = DL.getTypeAllocSize(AI->getAllocatedType()) * cast<ConstantInt>(AI->getArraySize())->getZExtValue();
          int64_t al = AI->getAlign().value();
          allocaBytes = (allocaBytes + al - 1) / al * al;
          allocaOff[AI] = allocaBytes; allocaBytes += std::max<int64_t>(sz, 1);
        } else if (&BB != &Fn.getEntryBlock() && isa<ConstantInt>(AI->getArraySize())) return fail("non-entry alloca");
      }
      if (I.getType()->isVoidTy()) continue;
      int n = numLeaves(I.getType());
      if (n < 0) return fail("value type " + std::string(Instruction::getOpcodeName(I.getOpcode())));
      slotOf[&I] = nslots; nslots += n;
    }
    tempBase = nslots;
    // entry stencil
    Key entKey, retKey;
    kRaw(entKey, "entry", 5); kFn(entKey, Fn);
    kRaw(retKey, "ret", 3); kFn(retKey, Fn);
    const Stencil *ent = lookup(entKey, [&](bool &ok) { Function *SF = SG.entryStencil(&Fn, ok); gKind[SF] = SK_ENTRY; return SF; }, why);
    if (!ent) return false;
    const Stencil *ret = lookup(retKey, [&](bool &ok) { Function *SF = SG.retStencil(&Fn, ok); gKind[SF] = SK_RET; return SF; }, why);
    if (!ret) return false;
    if ((ent->outRegs >> 31) && Fn.getCallingConv() == CallingConv::SwiftTail) return fail("callee-pop stack args");
    // prologue placeholder: 2 + 5 pairs + up to 2 sub + 1 add -> patched after body
    uint32_t prolAt = code.size();
    for (int i = 0; i < 16; i++) w(0xD503201F);
    {
      SmallVector<int, 16> holes;
      for (Argument &A : Fn.args()) {
        if (A.hasSwiftErrorAttr()) { holes.push_back(errSlots[&A]); continue; }
        int s = slotOf[&A], n = numLeaves(A.getType());
        for (int i = 0; i < n; i++) holes.push_back(s + i);
      }
      if (holes.size() > SENT_MAX) return fail("too many args");
      place(ent, holes, nullptr);
    }
    std::vector<uint32_t> retSites; // word index of epilogue placeholders
    for (BasicBlock &BB : Fn) {
      bbAt[&BB] = code.size();
      for (Instruction &I : BB) {
        tempTop = tempBase;
        stats_insts++;
        curI = &I;
        if (!emitInst(&I, ret, retSites)) {
          if (why.empty()) why = std::string("inst ") + I.getOpcodeName();
          return false;
        }
        maxTemp = std::max(maxTemp, tempTop - tempBase);
      }
    }
    int totalSlots = tempBase + maxTemp;
    if (totalSlots >= 4 * 4096) return fail("frame too large");
    // frame layout
    uint32_t scratch = (maxSp + 15) & ~15u;
    int64_t slotBytes = (int64_t)totalSlots * 8;
    int64_t allocBase = (slotBytes + 15) & ~15;
    int64_t frame = scratch + allocBase + ((allocaBytes + 15) & ~15);
    frame = (frame + 15) & ~15;
    if (frame >= (1 << 24)) return fail("frame");
    // resolve alloca offsets: they were emitted relative to x19 with placeholder, see emitInst
    for (auto &[pos, a] : allocaFix) {
      int64_t o = allocBase + a;
      // add x8, x19, #o  (two-instruction form reserved)
      code[pos] = 0x91000000 | (1 << 22) | (((o >> 12) & 0xfff) << 10) | (FRAME_REG << 5) | 8;
      code[pos + 1] = 0x91000000 | ((o & 0xfff) << 10) | (8 << 5) | 8;
    }
    for (auto &pos : scratchFix) code[pos] = 0x91000000 | (scratch << 10) | (31 << 5) | 8; // add x8, sp, #scratch
    if (scratch >= 4096) return fail("scratch");
    // callee-saved registers this function must preserve, by calling convention
    uint32_t calleeSaved = 0x1FF80000; // x19..x28
    if (Fn.getCallingConv() == CallingConv::SwiftTail) calleeSaved &= ~((1u << 20) | (1u << 22));
    for (Argument &A : Fn.args()) if (A.hasSwiftErrorAttr()) calleeSaved &= ~(1u << 21);
    uint32_t extraBases = basesUsed & ~(1u << 19);
    if (csr & extraBases) return fail("stencil clobbers slot base");
    uint32_t save = (csr | (1u << 19) | extraBases) & calleeSaved;
    std::vector<std::pair<int, int>> pairs;
    uint32_t enc = 0x04000000;
    for (int p = 0; p < 5; p++) {
      int a = 19 + 2 * p, b = a + 1;
      if (save & ((1u << a) | (1u << b))) { pairs.push_back({a, b}); enc |= 1u << p; }
    }
    if (isAsync) enc = 0x04000000; // async frame: context at fp-8, saved registers not described
    std::vector<uint32_t> pro;
    if (isAsync) {
      pro.push_back(0xB24403BD); // orr x29, x29, #1<<60
      pro.push_back(0xD10083FF); // sub sp, sp, #32
      pro.push_back(0xA9017BFD); // stp x29, x30, [sp, #16]
      pro.push_back(0xF90007F6); // str x22, [sp, #8]
      pro.push_back(0x910043FD); // add x29, sp, #16
    } else {
      pro.push_back(0xA9BF7BFD); // stp x29, x30, [sp, #-16]!
      pro.push_back(0x910003FD); // mov x29, sp
    }
    for (auto &[a, b] : pairs) pro.push_back(0xA9BF0000 | (a << 10) | (31 << 5) | b); // stp xb, xa, [sp,#-16]!
    if (frame >= 4096) pro.push_back(0xD1000000 | (1 << 22) | ((frame >> 12) << 10) | (31 << 5) | 31);
    if (frame & 0xfff) pro.push_back(0xD1000000 | ((frame & 0xfff) << 10) | (31 << 5) | 31);
    pro.push_back(0x91000000 | (scratch << 10) | (31 << 5) | FRAME_REG); // add x19, sp, #scratch
    for (int k = 1; k < 4; k++) if (basesUsed & (1u << kBases[k]))
      pro.push_back(0x91000000 | (1 << 22) | ((8u * k) << 10) | (FRAME_REG << 5) | kBases[k]); // add xb, x19, #32K*k
    if (pro.size() > 16) return fail("prologue");
    std::vector<char> dead(code.size(), 0);
    for (size_t i = 0; i < 16; i++) { if (i < pro.size()) code[prolAt + i] = pro[i]; else dead[prolAt + i] = 1; }
    // epilogues
    auto epilogue = [&](uint32_t keep, bool withRet, std::vector<uint32_t> &ep) -> bool {
      if (keep & save & ~(1u << 19) & 0x1FF80000) return false; // an output would be overwritten by a restore
      int below = 16 * pairs.size() + (isAsync ? 16 : 0);
      ep.push_back(0xD1000000 | ((uint32_t)below << 10) | (29 << 5) | 31); // sub sp, x29, #below
      for (int i = pairs.size() - 1; i >= 0; i--) {
        auto [a, b] = pairs[i];
        bool ra = save & (1u << a), rb = save & (1u << b);
        if (ra && rb) ep.push_back(0xA8C10000 | (a << 10) | (31 << 5) | b); // ldp xb, xa, [sp], #16
        else {
          if (rb) ep.push_back(0xF9400000 | (31 << 5) | b);
          if (ra) ep.push_back(0xF9400000 | (1 << 10) | (31 << 5) | a);
          ep.push_back(0x910043FF); // add sp, sp, #16
        }
      }
      if (isAsync) ep.push_back(0x910043FF);
      ep.push_back(0xA8C17BFD); // ldp x29, x30, [sp], #16
      if (isAsync) ep.push_back(0x9243FBBD); // and x29, x29, #~(1<<60)
      if (withRet) ep.push_back(0xD65F03C0);
      return ep.size() <= 24;
    };
    for (uint32_t at : retSites) {
      std::vector<uint32_t> ep;
      if (!epilogue(ret->outRegs & 0x1FFFFFFF, true, ep)) return fail("epilogue");
      for (size_t i = 0; i < 24; i++) { if (i < ep.size()) code[at + i] = ep[i]; else dead[at + i] = 1; }
    }
    for (auto &[at, keep] : tailSites) {
      std::vector<uint32_t> ep;
      if (!epilogue(keep & 0x1FFFFFFF, false, ep)) return fail("tail epilogue");
      for (size_t i = 0; i < 24; i++) { if (i < ep.size()) code[at + i] = ep[i]; else dead[at + i] = 1; }
    }
    // drop unused placeholder words; remap every recorded position
    {
      std::vector<uint32_t> ni(code.size() + 1);
      uint32_t k = 0;
      for (size_t i = 0; i < code.size(); i++) { ni[i] = k; if (!dead[i]) code[k++] = code[i]; }
      ni[code.size()] = k;
      code.resize(k);
      for (auto &[bb, at] : bbAt) at = ni[at];
      for (auto &f : fix) std::get<0>(f) = ni[std::get<0>(f)];
      for (auto &[pos, target] : localFix) { pos = ni[pos]; target = ni[target]; }
      for (auto &r : rels) r.off = ni[r.off / 4] * 4;
    }
    // branch fixups
    for (auto &[pos, kind, bb, stub] : fix) {
      int64_t d = (int64_t)bbAt[bb] - pos;
      if (kind == F_B26) code[pos] |= (d & 0x3ffffff);
      else { if (d >= (1 << 18) || d < -(1 << 18)) return fail("branch range"); code[pos] |= (d & 0x7ffff) << 5; }
    }
    for (auto &[pos, target] : localFix) {
      int64_t d = (int64_t)target - pos;
      if (d >= (1 << 18) || d < -(1 << 18)) return fail("branch range");
      code[pos] |= (d & 0x7ffff) << 5;
    }
    out.F = &Fn; out.code = code; out.rels = rels; out.enc = enc;
    return true;
  }
  std::vector<std::pair<uint32_t, int64_t>> allocaFix;
  std::vector<uint32_t> scratchFix;
  std::vector<std::pair<uint32_t, uint32_t>> localFix; // b19 within function: pos -> word target

  void reset() { allocaFix.clear(); scratchFix.clear(); localFix.clear(); }
  bool isAsync = false, afterTail = false, hasAsyncArg = false;
  uint32_t tailKeep = 0;
  std::vector<std::pair<uint32_t, uint32_t>> tailSites; // epilogue placeholder, registers to keep

  bool tailCall(CallInst *CI) {
    SmallVector<OpMode, 8> plan;
    planOperands(CI, plan);
    SmallVector<int, 16> holes;
    const GlobalValue *callee = nullptr;
    for (unsigned i = 0; i < plan.size(); i++) {
      Value *o = CI->getOperand(i);
      if (plan[i] == M_SLOT) { if (!leaves(o, holes)) return false; }
      else if (plan[i] == M_SWIFTERR) {
        auto it = errSlots.find(o);
        if (it == errSlots.end()) return fail("swifterror operand");
        holes.push_back(it->second);
      } else if (plan[i] == M_CALLEE) {
        auto *CF = dyn_cast<Function>(o);
        if (!CF || CF->isIntrinsic()) return fail("tail callee");
        callee = CF;
      }
    }
    if (holes.size() > SENT_MAX) return fail("too many holes");
    Key fk;
    kByte(fk, 'T'); instKey(CI, fk);
    // the tail stencil has the enclosing function's signature
    { Function *FnP = F; fk.f.append((const char *)&FnP, sizeof(FnP)); Key fnk; kFn(fnk, *F); fk.s += fnk.s; if (!fnk.stable) fk.stable = false; }
    const Stencil *S = lookup(fk, [&](bool &ok) { Function *SF = SG.tailStencil(F, CI, ok); gKind[SF] = SK_TAIL; return SF; }, why);
    if (!S) return false;
    if (S->tail < 0) { if (genMode) { afterTail = true; return true; } return fail("tail stencil"); }
    uint32_t start = code.size();
    place(S, holes, callee);
    uint32_t brPos = start + S->tail;
    uint32_t br = code[brPos];
    code.pop_back();
    tailSites.push_back({(uint32_t)code.size(), S->outRegs});
    for (int i = 0; i < 24; i++) w(0xD503201F);
    uint32_t newPos = code.size();
    w(br);
    for (auto &r : rels) if (r.off == brPos * 4) r.off = newPos * 4;
    afterTail = true;
    return true;
  }

  bool condEdge(BasicBlock *from, BasicBlock *to, uint32_t brPos) {
    // brPos branches here (a stub) when `to` has phis
    return true;
  }

  bool emitInst(Instruction *I, const Stencil *ret, std::vector<uint32_t> &retSites) {
    switch (I->getOpcode()) {
    case Instruction::Alloca: {
      auto *AI = cast<AllocaInst>(I);
      if (AI->isSwiftError()) return true;
      int s = slotOf[AI];
      if (AI->isStaticAlloca()) {
        allocaFix.push_back({(uint32_t)code.size(), allocaOff[AI]});
        w(0xD503201F); w(0xD503201F); w(strX(8, s));
        return true;
      }
      SmallVector<int, 1> n;
      if (!leaves(AI->getArraySize(), n)) return false;
      uint64_t esz = DL.getTypeAllocSize(AI->getAllocatedType());
      w(ldrX(8, n[0]));
      if (esz != 1) { movImm(9, esz); w(0x9B097D08); }
      w(0x91003D08); w(0x927CED08); w(0xCB2863FF); // add 15, and ~15, sub sp
      scratchFix.push_back(code.size()); w(0xD503201F); // add x8, sp, #scratch
      w(strX(8, s));
      return true;
    }
    case Instruction::GetElementPtr: {
      auto *G = cast<GetElementPtrInst>(I);
      APInt off(64, 0);
      if (G->accumulateConstantOffset(DL, off)) {
        SmallVector<int, 1> b;
        if (!leaves(G->getPointerOperand(), b)) return false;
        if (b.size() != 1) return fail("vector gep");
        w(ldrX(8, b[0]));
        int64_t o = off.getSExtValue();
        if (o) { if (o > -(1 << 24) && o < (1 << 24)) addImm(8, 8, o); else { movImm(9, o); w(0x8B090108); } }
        w(strX(8, slotOf[I]));
        return true;
      }
      return opInst(I);
    }
    case Instruction::Load:
    case Instruction::Store: {
      Value *p = getLoadStorePointerOperand(I);
      if (isSwiftErrorValue(p)) {
        int e = errSlots[p];
        if (auto *L = dyn_cast<LoadInst>(I)) copySlot(e, slotOf[L]);
        else { SmallVector<int, 1> v; if (!leaves(cast<StoreInst>(I)->getValueOperand(), v)) return false; copySlot(v[0], e); }
        return true;
      }
      return opInst(I);
    }
    case Instruction::ExtractValue: {
      auto *E = cast<ExtractValueInst>(I);
      SmallVector<int, 8> src;
      if (!leaves(E->getAggregateOperand(), src)) return false;
      // leaf offset of the indexed element
      Type *T = E->getAggregateOperand()->getType();
      int skip = 0;
      for (unsigned idx : E->indices()) {
        for (unsigned j = 0; j < idx; j++) skip += numLeaves(T->isStructTy() ? T->getStructElementType(j) : T->getArrayElementType());
        T = T->isStructTy() ? T->getStructElementType(idx) : T->getArrayElementType();
      }
      int n = numLeaves(T), d = slotOf[I];
      for (int i = 0; i < n; i++) copySlot(src[skip + i], d + i);
      return true;
    }
    case Instruction::InsertValue: {
      auto *E = cast<InsertValueInst>(I);
      SmallVector<int, 8> agg, val;
      if (!leaves(E->getAggregateOperand(), agg) || !leaves(E->getInsertedValueOperand(), val)) return false;
      Type *T = E->getAggregateOperand()->getType();
      int skip = 0;
      for (unsigned idx : E->indices()) {
        for (unsigned j = 0; j < idx; j++) skip += numLeaves(T->isStructTy() ? T->getStructElementType(j) : T->getArrayElementType());
        T = T->isStructTy() ? T->getStructElementType(idx) : T->getArrayElementType();
      }
      int d = slotOf[I];
      for (int i = 0; i < (int)agg.size(); i++) if (i < skip || i >= skip + (int)val.size()) copySlot(agg[i], d + i);
      for (int i = 0; i < (int)val.size(); i++) copySlot(val[i], d + skip + i);
      return true;
    }
    case Instruction::ZExt:
      if (I->getOperand(0)->getType()->isIntegerTy(1) && !isa<Constant>(I->getOperand(0))) {
        // zext of i1 is a plain copy: computed i1 slots are 0/1 already, and an i1 loaded from
        // memory is the raw byte, which the IR (and the regular -O0 path) treats as 0/1
        copySlot(slotOf[I->getOperand(0)], slotOf[I]);
        return true;
      }
      return opInst(I);
    case Instruction::Freeze: {
      SmallVector<int, 8> src;
      if (!leaves(I->getOperand(0), src)) return false;
      for (int i = 0; i < (int)src.size(); i++) copySlot(src[i], slotOf[I] + i);
      return true;
    }
    case Instruction::PHI: return true;
    case Instruction::Ret: {
      if (afterTail) { afterTail = false; return true; }
      SmallVector<int, 8> holes;
      if (auto *R = cast<ReturnInst>(I); R->getReturnValue()) if (!leaves(R->getReturnValue(), holes)) return false;
      for (Argument &A : F->args()) if (A.hasSwiftErrorAttr()) holes.push_back(errSlots[&A]);
      place(ret, holes, nullptr);
      if (afterTail) { afterTail = false; return true; } // the ret after a musttail call is unreachable
      retSites.push_back(code.size());
      for (int i = 0; i < 24; i++) w(0xD503201F);
      return true;
    }
    case Instruction::Unreachable: w(0xD4200020); return true;
    case Instruction::Br: {
      auto *B = cast<BranchInst>(I);
      BasicBlock *from = I->getParent();
      if (B->isUnconditional()) {
        if (!phiCopies(from, B->getSuccessor(0))) return false;
        branchTo(B->getSuccessor(0));
        return true;
      }
      SmallVector<int, 1> c;
      if (!leaves(B->getCondition(), c)) return false;
      BasicBlock *T = B->getSuccessor(0), *Fb = B->getSuccessor(1);
      w(ldrX(8, c[0]));
      w(0x92400108); // and x8, x8, #1 (an i1 slot may carry a raw byte loaded from memory)
      bool tPhi = !T->phis().empty();
      uint32_t cb = code.size();
      if (!tPhi) { fix.push_back({cb, F_B19, T, 0}); w(0xB5000008); }
      else w(0xB5000008); // cbnz x8, stub (patched below)
      if (!phiCopies(from, Fb)) return false;
      branchTo(Fb);
      if (tPhi) {
        localFix.push_back({cb, (uint32_t)code.size()});
        if (!phiCopies(from, T)) return false;
        branchTo(T);
      }
      return true;
    }
    case Instruction::Switch: {
      auto *S = cast<SwitchInst>(I);
      SmallVector<int, 1> c;
      if (!leaves(S->getCondition(), c)) return false;
      BasicBlock *from = I->getParent();
      std::vector<std::pair<uint32_t, BasicBlock *>> stubs;
      bool i1 = S->getCondition()->getType()->isIntegerTy(1);
      for (auto &Case : S->cases()) {
        w(ldrX(8, c[0]));
        if (i1) w(0x92400108);
        movImm(9, Case.getCaseValue()->getZExtValue());
        w(0xEB09011F); // cmp x8, x9
        BasicBlock *D = Case.getCaseSuccessor();
        if (D->phis().empty()) { fix.push_back({(uint32_t)code.size(), F_B19, D, 0}); w(0x54000000); }
        else { stubs.push_back({(uint32_t)code.size(), D}); w(0x54000000); }
      }
      if (!phiCopies(from, S->getDefaultDest())) return false;
      branchTo(S->getDefaultDest());
      std::set<BasicBlock *> done;
      std::map<BasicBlock *, uint32_t> stubAt;
      for (auto &[pos, D] : stubs) {
        if (!stubAt.count(D)) {
          stubAt[D] = code.size();
          if (!phiCopies(from, D)) return false;
          branchTo(D);
        }
        localFix.push_back({pos, stubAt[D]});
      }
      return true;
    }
    case Instruction::Call: {
      auto *CI = cast<CallInst>(I);
      if (CI->isMustTailCall()) return tailCall(CI);
      if (CI->hasOperandBundles()) return fail("bundles");
      if (auto *IA = dyn_cast<InlineAsm>(CI->getCalledOperand())) {
        StringRef s = IA->getAsmString();
        if (s.empty()) return true;           // keep-alive fence: values are all in memory
        if (s == "nop") { w(0xD503201F); return true; }
        if (s.starts_with("mov\tfp, fp")) { w(0xAA1D03FD); return true; }
        return fail("inline asm");
      }
      if (auto *Fc = CI->getCalledFunction(); Fc && Fc->isIntrinsic()) {
        switch (Fc->getIntrinsicID()) {
        case Intrinsic::lifetime_start: case Intrinsic::lifetime_end: case Intrinsic::assume:
        case Intrinsic::experimental_noalias_scope_decl: case Intrinsic::donothing:
          return true;
        case Intrinsic::expect: {
          SmallVector<int, 1> s; if (!leaves(CI->getArgOperand(0), s)) return false;
          copySlot(s[0], slotOf[I]); return true;
        }
        case Intrinsic::stacksave: w(0x910003E8); w(strX(8, slotOf[I])); return true;
        case Intrinsic::stackrestore: { SmallVector<int, 1> s; if (!leaves(CI->getArgOperand(0), s)) return false; w(ldrX(8, s[0])); w(0x9100011F); return true; }
        case Intrinsic::trap: w(0xD4200020); return true;
        case Intrinsic::memset: case Intrinsic::memcpy: {
          // The regular code generator writes a memset or memcpy of a known length up to 32 bytes
          // as loads and stores, and calls the library above that; so does this. (The debugger's
          // zeroing of every local is such a memset.)
          bool set = Fc->getIntrinsicID() == Intrinsic::memset;
          auto *L = dyn_cast<ConstantInt>(CI->getArgOperand(2)), *V = set ? dyn_cast<ConstantInt>(CI->getArgOperand(1)) : nullptr;
          auto *Vol = dyn_cast<ConstantInt>(CI->getArgOperand(3));
          if (!L || L->getZExtValue() > 32 || !Vol || !Vol->isZero() || (set && (!V || !V->isZero()))) break;
          SmallVector<int, 2> d; if (!leaves(CI->getArgOperand(0), d)) return false;
          if (!set && !leaves(CI->getArgOperand(1), d)) return false;
          uint64_t n = L->getZExtValue(), o = 0;
          w(ldrX(9, d[0]));
          if (!set) w(ldrX(10, d[1]));
          for (; o + 8 <= n; o += 8) {
            if (set) w(0xF800013F | (uint32_t)(o << 12));               // stur xzr, [x9, #o]
            else { w(0xF8400148 | (uint32_t)(o << 12)); w(0xF8000128 | (uint32_t)(o << 12)); }  // ldur x8, [x10, #o]; stur x8, [x9, #o]
          }
          for (; o < n; o++) {
            if (set) w(0x3800013F | (uint32_t)(o << 12));               // sturb wzr, [x9, #o]
            else { w(0x38400148 | (uint32_t)(o << 12)); w(0x38000128 | (uint32_t)(o << 12)); }  // ldurb w8; sturb w8
          }
          return true;
        }
        case Intrinsic::swift_async_context_addr:
          if (!isAsync) return fail("async context addr");
          w(0xD10023A8); w(strX(8, slotOf[I])); return true; // sub x8, x29, #8
        default: break;
        }
      }
      return opInst(I);
    }
    case Instruction::FMul: {
      // The regular code generator selects fmul(x, fneg y) and fmul(fneg x, y) of one block as
      // fnmul x, y: -(x * y). With a NaN operand that flips the sign of the result, which a
      // separate fneg and fmul do not; so write fnmul here too.
      Type *T = I->getType();
      auto negOf = [&](Value *v) -> Value * {
        auto *N = dyn_cast<UnaryOperator>(v);
        return N && N->getOpcode() == Instruction::FNeg && N->getParent() == I->getParent() ? N->getOperand(0) : nullptr;
      };
      Value *x = I->getOperand(0), *y = I->getOperand(1);
      Value *nx = negOf(x), *ny = negOf(y);
      if ((T->isFloatTy() || T->isDoubleTy()) && (nx != nullptr) != (ny != nullptr)) {
        Value *a = nx ? nx : x, *b = ny ? ny : y;
        SmallVector<int, 1> sa, sb;
        if (!leaves(a, sa) || !leaves(b, sb)) return false;
        bool d = T->isDoubleTy();
        w(ldrX(8, sa[0])); w(d ? 0x9E670100 : 0x1E270100);   // fmov d0/s0, x8/w8
        w(ldrX(8, sb[0])); w(d ? 0x9E670101 : 0x1E270101);   // fmov d1/s1, x8/w8
        w(d ? 0x1E618800 : 0x1E218800);                       // fnmul d0, d0, d1 / s0, s0, s1
        w(d ? 0x9E660008 : 0x1E260008);                       // fmov x8, d0 / w8, s0
        w(strX(8, slotOf[I]));
        return true;
      }
      return opInst(I);
    }
    case Instruction::Invoke: case Instruction::CallBr: case Instruction::IndirectBr:
    case Instruction::LandingPad: case Instruction::Resume: case Instruction::VAArg:
      return fail(std::string("inst ") + I->getOpcodeName());
    default:
      if (I->getType()->isVectorTy()) return fail("vector");
      return opInst(I);
    }
  }
};

// ---------------------------------------------------------------- Mach-O writer
struct MachOWriter {
  struct Sym { std::string name; uint8_t type; uint8_t sect; uint16_t desc; uint64_t value; };
  static std::string build(const std::string &TT, std::vector<FuncOut> &fns,
                    std::function<std::string(const GlobalValue *)> nameOf,
                    std::function<bool(const Function *)> isHidden, std::function<uint16_t(const Function *)> descOf,
                    std::function<bool(const GlobalValue *)> isWeakRef) {
    std::vector<swift_baseline::NFunc> nf;
    nf.reserve(fns.size());
    for (auto &f : fns) {
      swift_baseline::NFunc n;
      n.name = nameOf(f.F); n.hidden = isHidden(f.F); n.desc = descOf(f.F); n.code = f.code; n.unwind = f.enc;
      for (auto &r : f.rels) n.rels.push_back({r.off, r.kind, r.addend, r.gv ? nameOf(r.gv) : r.name, r.gv && isWeakRef(r.gv)});
      nf.push_back(std::move(n));
    }
    Triple Tr(TT);
    uint32_t plat = Tr.isSimulatorEnvironment() ? 7 : (Tr.isiOS() ? 2 : 1);
    VersionTuple V = Tr.getOSVersion();
    return build(plat, (V.getMajor() << 16) | (V.getMinor().value_or(0) << 8), nf);
  }
  static std::string build(uint32_t plat, uint32_t minos, const std::vector<swift_baseline::NFunc> &fns,
                           const std::vector<swift_baseline::NData> &data = {}) {
    std::vector<uint8_t> text;
    struct RI { int32_t addr; uint32_t info; };
    std::vector<RI> trel;
    std::vector<Sym> defs;
    std::map<std::string, unsigned> undefIdx;
    std::vector<Sym> undefs;
    std::vector<std::tuple<uint64_t, uint32_t, uint32_t>> cu; // start, len, enc
    struct PR { uint32_t addr; uint8_t kind; int64_t add; std::string sym; };
    std::vector<PR> prel;
    std::set<std::string> defined;
    std::map<std::string, bool> weakRef;
    for (auto &f : fns) {
      uint64_t start = text.size();
      defined.insert(f.name);
      uint8_t type = f.local ? 0x0e : (0x0e | 0x01 | (f.hidden ? 0x10 : 0));
      defs.push_back({f.name, type, 1, f.desc, start});
      text.insert(text.end(), (const uint8_t *)f.code.data(), (const uint8_t *)(f.code.data() + f.code.size()));
      cu.push_back({start, (uint32_t)(f.code.size() * 4), f.unwind});
      for (auto &r : f.rels) {
        if (r.weakRef) weakRef[r.sym] = true;
        prel.push_back({(uint32_t)(start + r.off), r.kind, r.addend, r.sym});
      }
    }
    // constant data (section 2, after the code): local symbols only
    uint32_t cAlign = 1;
    for (auto &d : data) cAlign = std::max(cAlign, d.align);
    uint64_t cAddr = (text.size() + cAlign - 1) / cAlign * cAlign;
    std::vector<uint8_t> cdata;
    for (auto &d : data) {
      while (cdata.size() % d.align) cdata.push_back(0);
      defined.insert(d.name);
      defs.push_back({d.name, 0x0e, 2, 0, cAddr + cdata.size()});
      cdata.insert(cdata.end(), d.bytes.begin(), d.bytes.end());
    }
    // locals first, then external definitions, each sorted by name
    std::sort(defs.begin(), defs.end(), [](auto &a, auto &b) { bool la = !(a.type & 1), lb = !(b.type & 1); return la != lb ? la : a.name < b.name; });
    uint32_t nlocal = 0;
    for (auto &d : defs) if (!(d.type & 1)) nlocal++;
    std::map<std::string, unsigned> defIdx;
    for (unsigned i = 0; i < defs.size(); i++) defIdx[defs[i].name] = i;
    for (auto &r : prel) if (!defined.count(r.sym) && !undefIdx.count(r.sym)) { undefIdx[r.sym] = 0; }
    for (auto &[n, i] : undefIdx) { i = defs.size() + undefs.size(); undefs.push_back({n, 0x01, 0, (uint16_t)(weakRef.count(n) ? 0x40 : 0), 0}); }
    for (auto &r : prel) {
      unsigned si = defined.count(r.sym) ? defIdx[r.sym] : undefIdx[r.sym];
      if (r.add) trel.push_back({(int32_t)r.addr, (uint32_t)(r.add & 0xffffff) | (2u << 25) | (10u << 28)});
      bool pc = r.kind == R_BR26 || r.kind == R_PAGE21 || r.kind == R_GOTPAGE;
      trel.push_back({(int32_t)r.addr, si | ((pc ? 1u : 0u) << 24) | (2u << 25) | (1u << 27) | ((uint32_t)r.kind << 28)});
    }
    // compact unwind
    std::vector<uint8_t> cus(cu.size() * 32, 0);
    std::vector<RI> crel;
    for (size_t i = 0; i < cu.size(); i++) {
      auto [s, l, e] = cu[i];
      memcpy(&cus[i * 32], &s, 8); memcpy(&cus[i * 32 + 8], &l, 4); memcpy(&cus[i * 32 + 12], &e, 4);
      crel.push_back({(int32_t)(i * 32), 1u | (3u << 25)}); // section 1, length 8, unsigned
    }
    // string table
    std::string strtab(1, '\0');
    std::vector<uint32_t> strx;
    auto addStr = [&](const std::string &s) { strx.push_back(strtab.size()); strtab += s; strtab.push_back('\0'); };
    for (auto &s : defs) addStr(s.name);
    for (auto &s : undefs) addStr(s.name);
    while (strtab.size() % 8) strtab.push_back('\0');
    // layout
    const uint32_t ncmds = 4;
    const uint32_t nsect = data.empty() ? 2 : 3;
    uint32_t segCmd = 72 + nsect * 80, buildCmd = 24, symCmd = 24, dysymCmd = 80;
    uint32_t sizeofcmds = segCmd + buildCmd + symCmd + dysymCmd;
    uint32_t off = 32 + sizeofcmds;
    uint32_t textOff = off; off += text.size();
    uint32_t constOff = textOff + (uint32_t)cAddr; off = data.empty() ? off : constOff + cdata.size();
    off = (off + 7) & ~7u;
    uint32_t cuOff = off; off += cus.size();
    uint32_t trelOff = off; off += trel.size() * 8;
    uint32_t crelOff = off; off += crel.size() * 8;
    uint32_t symOff = off; uint32_t nsyms = defs.size() + undefs.size(); off += nsyms * 16;
    uint32_t strOff = off; off += strtab.size();
    std::string o;
    auto u32 = [&](uint32_t v) { o.append((char *)&v, 4); };
    auto u64 = [&](uint64_t v) { o.append((char *)&v, 8); };
    auto name16 = [&](const char *s) { char b[16] = {0}; strncpy(b, s, 16); o.append(b, 16); };
    u32(0xFEEDFACF); u32(0x0100000C); u32(0); u32(1); u32(ncmds); u32(sizeofcmds); u32(0x2000); u32(0);
    // LC_SEGMENT_64
    uint64_t cuAddr = cuOff - textOff;
    uint64_t vmsize = cuAddr + cus.size();
    u32(0x19); u32(segCmd); name16(""); u64(0); u64(vmsize); u64(textOff); u64(cuOff + cus.size() - textOff); u32(7); u32(7); u32(nsect); u32(0);
    name16("__text"); name16("__TEXT"); u64(0); u64(text.size()); u32(textOff); u32(2); u32(trelOff); u32(trel.size()); u32(0x80000400); u32(0); u32(0); u32(0);
    if (!data.empty()) {
      uint32_t lg = 0; while ((1u << lg) < cAlign) lg++;
      name16("__const"); name16("__TEXT"); u64(cAddr); u64(cdata.size()); u32(constOff); u32(lg); u32(0); u32(0); u32(0); u32(0); u32(0); u32(0);
    }
    name16("__compact_unwind"); name16("__LD"); u64(cuAddr); u64(cus.size()); u32(cuOff); u32(3); u32(crelOff); u32(crel.size()); u32(0x02000000); u32(0); u32(0); u32(0);
    // LC_BUILD_VERSION
    u32(0x32); u32(buildCmd); u32(plat); u32(minos); u32(minos); u32(0);
    // LC_SYMTAB
    u32(0x2); u32(symCmd); u32(symOff); u32(nsyms); u32(strOff); u32(strtab.size());
    // LC_DYSYMTAB
    u32(0xB); u32(dysymCmd); u32(0); u32(nlocal); u32(nlocal); u32(defs.size() - nlocal); u32(defs.size()); u32(undefs.size());
    for (int i = 0; i < 12; i++) u32(0);
    o.append((char *)text.data(), text.size());
    if (!data.empty()) { while (o.size() < constOff) o.push_back('\0'); o.append((char *)cdata.data(), cdata.size()); }
    while (o.size() < cuOff) o.push_back('\0');
    o.append((char *)cus.data(), cus.size());
    for (auto &r : trel) { u32(r.addr); u32(r.info); }
    for (auto &r : crel) { u32(r.addr); u32(r.info); }
    unsigned k = 0;
    for (auto &s : defs) { u32(strx[k++]); o.push_back(s.type); o.push_back(s.sect); o.append((char *)&s.desc, 2); u64(s.value); }
    for (auto &s : undefs) { u32(strx[k++]); o.push_back(s.type); o.push_back(s.sect); o.append((char *)&s.desc, 2); u64(s.value); }
    o += strtab;
    return o;
  }
};


// ---------------------------------------------------------------- object merge
// Merge two MH_OBJECT files (one segment each) into one, as `ld -r` would for our case:
// B's sections are appended after A's (same names allowed), symbols are unified by name.
namespace objmerge {
struct Sect { char sectname[16], segname[16]; uint64_t addr, size; uint32_t align, flags, r1, r2, r3; std::string data; std::vector<std::pair<uint32_t, uint32_t>> rel; };
struct NL { std::string name; uint8_t type, sect; uint16_t desc; uint64_t value; };
struct Obj {
  std::vector<Sect> sects; std::vector<NL> syms; uint32_t ilocal = 0, nlocal = 0, iext = 0, next = 0, iund = 0, nund = 0;
  std::vector<uint32_t> indirect; std::vector<std::string> otherCmds; // verbatim, except blobs below
  std::vector<std::pair<uint32_t, std::string>> blobs; // (cmd index in otherCmds, linkedit data) for LC_DATA_IN_CODE / LOH
  uint32_t cputype = 0, cpusub = 0, flags = 0;
};
static bool isZerofill(uint32_t f) { uint32_t t = f & 0xff; return t == 1 || t == 0xc || t == 0x12; }
template <class T> static T rd(const std::string &b, size_t o) { T v; memcpy(&v, b.data() + o, sizeof v); return v; }
static bool parse(const std::string &b, Obj &o) {
  if (b.size() < 32 || rd<uint32_t>(b, 0) != 0xFEEDFACF || rd<uint32_t>(b, 12) != 1) return false;
  o.cputype = rd<uint32_t>(b, 4); o.cpusub = rd<uint32_t>(b, 8); o.flags = rd<uint32_t>(b, 24);
  uint32_t ncmds = rd<uint32_t>(b, 16); size_t p = 32;
  uint32_t symoff = 0, nsyms = 0, stroff = 0, indoff = 0, nind = 0;
  for (uint32_t c = 0; c < ncmds; c++) {
    uint32_t cmd = rd<uint32_t>(b, p), sz = rd<uint32_t>(b, p + 4);
    if (cmd == 0x19) {
      uint32_t ns = rd<uint32_t>(b, p + 64);
      for (uint32_t k = 0; k < ns; k++) {
        size_t q = p + 72 + k * 80; Sect s;
        memcpy(s.sectname, b.data() + q, 16); memcpy(s.segname, b.data() + q + 16, 16);
        s.addr = rd<uint64_t>(b, q + 32); s.size = rd<uint64_t>(b, q + 40);
        uint32_t off = rd<uint32_t>(b, q + 48); s.align = rd<uint32_t>(b, q + 52);
        uint32_t reloff = rd<uint32_t>(b, q + 56), nrel = rd<uint32_t>(b, q + 60);
        s.flags = rd<uint32_t>(b, q + 64); s.r1 = rd<uint32_t>(b, q + 68); s.r2 = rd<uint32_t>(b, q + 72); s.r3 = rd<uint32_t>(b, q + 76);
        if (!isZerofill(s.flags)) s.data = b.substr(off, s.size);
        for (uint32_t r = 0; r < nrel; r++) s.rel.push_back({rd<uint32_t>(b, reloff + r * 8), rd<uint32_t>(b, reloff + r * 8 + 4)});
        o.sects.push_back(std::move(s));
      }
    } else if (cmd == 0x2) { symoff = rd<uint32_t>(b, p + 8); nsyms = rd<uint32_t>(b, p + 12); stroff = rd<uint32_t>(b, p + 16); }
    else if (cmd == 0xB) {
      o.ilocal = rd<uint32_t>(b, p + 8); o.nlocal = rd<uint32_t>(b, p + 12); o.iext = rd<uint32_t>(b, p + 16); o.next = rd<uint32_t>(b, p + 20);
      o.iund = rd<uint32_t>(b, p + 24); o.nund = rd<uint32_t>(b, p + 28); indoff = rd<uint32_t>(b, p + 56); nind = rd<uint32_t>(b, p + 60);
      if (rd<uint32_t>(b, p + 32) || rd<uint32_t>(b, p + 40) || rd<uint32_t>(b, p + 48) || rd<uint32_t>(b, p + 64) || rd<uint32_t>(b, p + 72)) return false;
    } else if (cmd == 0x29 || cmd == 0x2E) { // LC_DATA_IN_CODE, LC_LINKER_OPTIMIZATION_HINT
      o.blobs.push_back({(uint32_t)o.otherCmds.size(), b.substr(rd<uint32_t>(b, p + 8), rd<uint32_t>(b, p + 12))});
      o.otherCmds.push_back(b.substr(p, sz));
    } else o.otherCmds.push_back(b.substr(p, sz));
    p += sz;
  }
  for (uint32_t i = 0; i < nsyms; i++) {
    size_t q = symoff + i * 16; NL n;
    n.name = std::string(b.data() + stroff + rd<uint32_t>(b, q));
    n.type = (uint8_t)b[q + 4]; n.sect = (uint8_t)b[q + 5]; n.desc = rd<uint16_t>(b, q + 6); n.value = rd<uint64_t>(b, q + 8);
    o.syms.push_back(n);
  }
  for (uint32_t i = 0; i < nind; i++) o.indirect.push_back(rd<uint32_t>(b, indoff + i * 4));
  return true;
}
static std::string merge(const std::string &ab, const std::string &bb, std::string &err) {
  Obj A, B;
  if (!parse(ab, A) || !parse(bb, B)) { err = "unsupported object"; return ""; }
  if (!B.indirect.empty() || !B.blobs.empty()) { err = "unsupported second object"; return ""; }
  // place B's sections after A's address range
  uint64_t end = 0;
  for (auto &s : A.sects) end = std::max(end, s.addr + s.size);
  uint64_t bbase = 0;
  for (auto &s : B.sects) bbase = std::max<uint64_t>(bbase, 1ull << s.align);
  bbase = (end + bbase - 1) & ~(bbase - 1);
  uint32_t nA = A.sects.size();
  // symbols promoted across the split ("___bl.<module>.<original>", private extern) are local again
  std::map<std::string, std::pair<int, uint32_t>> demoted; // original name -> (0 = A, 1 = B, index)
  for (int w = 0; w < 2; w++) {
    auto &V = w ? B.syms : A.syms;
    for (uint32_t i = 0; i < V.size(); i++) {
      auto &n = V[i];
      if (n.name.compare(0, 6, "___bl.") != 0) continue;
      size_t k = n.name.find('.', 6);
      if (k == std::string::npos) continue;
      n.name.erase(0, k + 1);
      if ((n.type & 0x0e) && (n.type & 0x10)) { n.type &= ~0x11; demoted[n.name] = {w, i}; }
    }
  }
  // symbols: locals (A, B), extdefs (A, B), undefs (unified)
  std::vector<NL> out; std::vector<uint32_t> mapA(A.syms.size()), mapB(B.syms.size());
  std::map<std::string, uint32_t> defined;
  auto isUndef = [](const NL &n) { return (n.type & 0x0e) == 0 && !(n.type & 0xe0); };
  auto isExt = [](const NL &n) { return (n.type & 0x01) && !(n.type & 0xe0); };
  auto fixB = [&](NL n) { if (n.sect) { n.sect += nA; n.value += bbase; } return n; };
  for (uint32_t i = 0; i < A.syms.size(); i++) if (!isExt(A.syms[i])) { mapA[i] = out.size(); out.push_back(A.syms[i]); }
  for (uint32_t i = 0; i < B.syms.size(); i++) if (!isExt(B.syms[i])) { mapB[i] = out.size(); out.push_back(fixB(B.syms[i])); }
  uint32_t nlocal = out.size();
  // named local definitions (unique names only): an undefined reference in the other object binds to them
  std::map<std::string, uint32_t> localDef;
  for (uint32_t i = 0; i < nlocal; i++) {
    auto &n = out[i];
    if (n.name.empty() || (n.type & 0xe0) || !(n.type & 0x0e)) continue;
    auto [it, fresh] = localDef.insert({n.name, i});
    if (!fresh) it->second = UINT32_MAX;
  }
  for (uint32_t i = 0; i < A.syms.size(); i++) if (isExt(A.syms[i]) && !isUndef(A.syms[i])) { mapA[i] = out.size(); defined[A.syms[i].name] = out.size(); out.push_back(A.syms[i]); }
  for (uint32_t i = 0; i < B.syms.size(); i++) if (isExt(B.syms[i]) && !isUndef(B.syms[i])) {
    if (defined.count(B.syms[i].name)) { err = "duplicate definition " + B.syms[i].name; return ""; }
    mapB[i] = out.size(); defined[B.syms[i].name] = out.size(); out.push_back(fixB(B.syms[i]));
  }
  uint32_t iext = nlocal, next = out.size() - nlocal;
  std::map<std::string, uint32_t> undef;
  auto addUndef = [&](const NL &n) -> uint32_t {
    if (auto d = defined.find(n.name); d != defined.end()) return d->second;
    if (auto d = demoted.find(n.name); d != demoted.end()) return d->second.first ? mapB[d->second.second] : mapA[d->second.second];
    if (auto d = localDef.find(n.name); d != localDef.end() && d->second != UINT32_MAX) return d->second; // a local of the other object
    auto u = undef.find(n.name);
    if (u != undef.end()) { if (!(n.desc & 0x40)) out[u->second].desc &= ~0x40; return u->second; } // weak only if all refs are weak
    undef[n.name] = out.size(); out.push_back(n); return out.size() - 1;
  };
  for (uint32_t i = 0; i < A.syms.size(); i++) if (isExt(A.syms[i]) && isUndef(A.syms[i])) mapA[i] = addUndef(A.syms[i]);
  for (uint32_t i = 0; i < B.syms.size(); i++) if (isExt(B.syms[i]) && isUndef(B.syms[i])) mapB[i] = addUndef(B.syms[i]);
  uint32_t iund = iext + next, nund = out.size() - iund;
  // sections with remapped relocations
  std::vector<Sect> S = A.sects;
  auto remap = [&](Sect &s, std::vector<uint32_t> &map, uint32_t sectAdd) {
    for (auto &[addr, info] : s.rel) {
      if (addr & 0x80000000) { err = "scattered relocation"; return; }
      uint32_t type = info >> 28, ext = (info >> 27) & 1, sym = info & 0xffffff;
      if (type == 10) continue; // ADDEND: payload is the addend
      if (ext) sym = map[sym]; else sym += sectAdd;
      info = (info & 0xff000000) | sym;
    }
  };
  for (auto &s : S) remap(s, mapA, 0);
  for (auto s : B.sects) {
    s.addr += bbase;
    remap(s, mapB, nA);
    // non-extern pointer relocations hold section addresses in the content
    for (auto &[addr, info] : s.rel)
      if (!((info >> 27) & 1) && (info >> 28) == 0 && ((info >> 25) & 3) == 3) { uint64_t v; memcpy(&v, &s.data[addr], 8); v += bbase; memcpy(&s.data[addr], &v, 8); }
    S.push_back(std::move(s));
  }
  if (!err.empty()) return "";
  for (auto &x : A.indirect) if (!(x & 0xC0000000)) x = mapA[x];
  // string table
  std::string strtab(1, '\0'); std::vector<uint32_t> strx;
  for (auto &n : out) { strx.push_back(n.name.empty() ? 0 : strtab.size()); if (!n.name.empty()) { strtab += n.name; strtab.push_back('\0'); } }
  while (strtab.size() % 8) strtab.push_back('\0');
  // layout
  uint32_t ncmds = 1 + A.otherCmds.size() + 2, segCmd = 72 + 80 * S.size(), other = 0;
  for (auto &c : A.otherCmds) other += c.size();
  bool hasSym = false, hasDy = false; // replaced by our own
  (void)hasSym; (void)hasDy;
  uint32_t sizeofcmds = segCmd + other + 24 + 80;
  // Section contents sit at <start of data> + <section address>, as LLVM's own Mach-O writer lays
  // them out, so the segment's file size can never exceed its memory size. Packing each section at
  // the next aligned file offset let alignment padding grow the file range past the address range
  // (filesize > vmsize: llvm-object and nm reject the object as malformed; ld64 accepted it).
  const uint64_t fstart = 32 + sizeofcmds;
  std::vector<uint64_t> soff(S.size());
  uint64_t fend = fstart;
  for (size_t i = 0; i < S.size(); i++) {
    if (isZerofill(S[i].flags)) { soff[i] = 0; continue; }
    soff[i] = fstart + S[i].addr;
    if (soff[i] > UINT32_MAX - S[i].size) { err = "object too large"; return ""; }
    fend = std::max(fend, soff[i] + S[i].size);
  }
  { // every section with contents must own its bytes
    std::vector<std::pair<uint64_t, uint64_t>> rs;
    for (size_t i = 0; i < S.size(); i++) if (!isZerofill(S[i].flags) && S[i].size) rs.push_back({S[i].addr, S[i].addr + S[i].size});
    std::sort(rs.begin(), rs.end());
    for (size_t i = 1; i < rs.size(); i++) if (rs[i].first < rs[i - 1].second) { err = "overlapping sections"; return ""; }
  }
  uint64_t off = (fend + 7) & ~7ull;
  std::vector<uint64_t> roff(S.size());
  for (size_t i = 0; i < S.size(); i++) { roff[i] = S[i].rel.empty() ? 0 : off; off += S[i].rel.size() * 8; }
  std::vector<uint64_t> boff;
  for (auto &[ci, data] : A.blobs) { boff.push_back(off); off += data.size(); off = (off + 7) & ~7ull; }
  uint64_t indOff = A.indirect.empty() ? 0 : off; off += A.indirect.size() * 4; off = (off + 7) & ~7ull;
  uint64_t symOff = off; off += out.size() * 16;
  uint64_t strOff = off; off += strtab.size();
  uint64_t vmsize = 0;
  for (auto &s : S) vmsize = std::max(vmsize, s.addr + s.size);
  std::string o; o.reserve(off);
  auto u32 = [&](uint32_t v) { o.append((char *)&v, 4); };
  auto u64 = [&](uint64_t v) { o.append((char *)&v, 8); };
  u32(0xFEEDFACF); u32(A.cputype); u32(A.cpusub); u32(1); u32(ncmds); u32(sizeofcmds); u32(A.flags); u32(0);
  u32(0x19); u32(segCmd); o.append(16, '\0'); u64(0); u64(vmsize); u64(fstart); u64(fend - fstart); u32(7); u32(7); u32(S.size()); u32(0);
  for (size_t i = 0; i < S.size(); i++) {
    auto &s = S[i];
    o.append(s.sectname, 16); o.append(s.segname, 16); u64(s.addr); u64(s.size); u32(soff[i]); u32(s.align);
    u32(roff[i]); u32(s.rel.size()); u32(s.flags); u32(s.r1); u32(s.r2); u32(s.r3);
  }
  for (size_t c = 0, bi = 0; c < A.otherCmds.size(); c++) {
    std::string cmd = A.otherCmds[c];
    if (bi < A.blobs.size() && A.blobs[bi].first == c) { uint32_t v = boff[bi]; memcpy(&cmd[8], &v, 4); bi++; }
    o += cmd;
  }
  u32(0x2); u32(24); u32(symOff); u32(out.size()); u32(strOff); u32(strtab.size());
  u32(0xB); u32(80); u32(0); u32(nlocal); u32(iext); u32(next); u32(iund); u32(nund);
  u32(0); u32(0); u32(0); u32(0); u32(0); u32(0); u32(indOff); u32(A.indirect.size()); u32(0); u32(0); u32(0); u32(0);
  for (size_t i = 0; i < S.size(); i++) { if (isZerofill(S[i].flags)) continue; o.resize(soff[i], '\0'); o += S[i].data; }
  for (size_t i = 0; i < S.size(); i++) { if (S[i].rel.empty()) continue; o.resize(roff[i], '\0'); for (auto &[a, inf] : S[i].rel) { u32(a); u32(inf); } }
  for (size_t i = 0; i < A.blobs.size(); i++) { o.resize(boff[i], '\0'); o += A.blobs[i].second; }
  if (indOff) { o.resize(indOff, '\0'); for (auto x : A.indirect) u32(x); }
  o.resize(symOff, '\0');
  for (size_t i = 0; i < out.size(); i++) { auto &n = out[i]; u32(strx[i]); o.push_back(n.type); o.push_back(n.sect); o.append((char *)&n.desc, 2); u64(n.value); }
  o += strtab;
  return o;
}
} // namespace objmerge

// ---------------------------------------------------------------- driver
static std::unique_ptr<Module> parse(LLVMContext &C, MemoryBuffer &B) {
  auto M = parseBitcodeFile(B.getMemBufferRef(), C);
  if (!M) { errs() << toString(M.takeError()) << "\n"; exit(1); }
  // The upstream code generator has no named stack-probe function on arm64; macOS objects
  // ask for one. Drop it for every path alike (iOS simulator objects do not carry it).
  for (Function &F : **M) if (F.getFnAttribute("probe-stack").getValueAsString() == "__chkstk_darwin") F.removeFnAttr("probe-stack");
  return std::move(*M);
}

static double codegen(Module &M, const std::string &TT, const std::string &out) {
  auto TM = makeTM(TT, CodeGenOptLevel::None);
  TM->setGlobalISel(true);
  TM->setFastISel(false);
  SmallVector<char, 0> buf;
  raw_svector_ostream os(buf);
  legacy::PassManager PM;
  if (TM->addPassesToEmitFile(PM, os, nullptr, CodeGenFileType::ObjectFile)) exit(1);
  double t = cpuNow();
  PM.run(M);
  t = cpuNow() - t;
  if (!out.empty()) { std::ofstream f(out, std::ios::binary); f.write(buf.data(), buf.size()); }
  return t;
}

static size_t countInsts(Function &F) { size_t n = 0; for (auto &BB : F) n += BB.size(); return n; }


struct SplitResult {
  std::string baseObj; bool repeatOnly = false;
  size_t nf = 0, ni = 0, af = 0, ai = 0, baseBytes = 0; double te = 0, ts = 0, tw = 0;
  uint64_t misses = 0; double missTime = 0;
  std::map<std::string, std::pair<unsigned, size_t>> reasons;
};
// Emit what the baseline accepts into a Mach-O object (R.baseObj) and leave the module with
// those bodies removed, ready for the regular code generator.
static SplitResult splitModule(Module &M_, const std::string &base, bool origNames, int parity) {
  SplitResult R;
  auto &reasons = R.reasons; auto &nf = R.nf; auto &ni = R.ni; auto &af = R.af; auto &ai = R.ai;
  LLVMContext &C = M_.getContext();
  std::string TT = M_.getTargetTriple().str();
  gT.init(TT);
  StencilGen SG(C, M_.getDataLayout(), TT);
  Emitter E(M_, SG, false, nullptr);
  std::vector<FuncOut> accepted;
  if (getenv("BL_REPEAT")) { // profiling aid: re-run emission N times, then exit
    int n = atoi(getenv("BL_REPEAT"));
    double t = cpuNow();
    size_t ins = 0;
    for (int r = 0; r < n; r++) {
      Emitter E2(M_, SG, false, nullptr);
      for (Function &F : M_) { if (F.isDeclaration()) continue; E2.reset(); FuncOut fo; if (E2.emitFunction(F, fo)) ins += countInsts(F); }
    }
    printf("repeat %d: %.4f s per run, %.3f us/inst\n", n, (cpuNow() - t) / n, (cpuNow() - t) * 1e6 / ins);
    R.repeatOnly = true; return R;
  }
  double te = cpuNow();
  for (Function &F : M_) {
    if (F.isDeclaration()) continue;
    // a function that is an alias target or has blockaddress uses stays with the regular path
    nf++; size_t n = countInsts(F); ni += n;
    E.reset();
    FuncOut fo;
    if (parity >= 0 && (int)(nf % 2) != parity) { reasons["not selected"].first++; continue; }
    if (E.emitFunction(F, fo)) { accepted.push_back(std::move(fo)); af++; ai += n; }
    else { auto &r = reasons[E.why]; r.first++; r.second += n; }
  }
  te = cpuNow() - te;
  // aliases pointing at accepted functions: reject those functions (rare)
  std::set<const Function *> acc;
  for (auto &f : accepted) acc.insert(f.F);
  for (GlobalAlias &GA : M_.aliases())
    if (auto *AF = dyn_cast<Function>(GA.getAliasee()->stripPointerCasts()); AF && acc.count(AF)) {
      acc.erase(AF);
      accepted.erase(std::remove_if(accepted.begin(), accepted.end(), [&](FuncOut &f) { return f.F == AF; }), accepted.end());
      af--; ai -= countInsts(*AF); reasons["alias target"].first++;
    }
  // the linker coalesces local ObjC reference slots and drops their symbols: code that
  // uses one stays with the regular path, in the same object as the slot
  auto objcLocal = [](const GlobalValue *GV) {
    auto *V = dyn_cast<GlobalVariable>(GV);
    return V && V->hasLocalLinkage() && V->hasSection() && V->getSection().contains("__objc_");
  };
  accepted.erase(std::remove_if(accepted.begin(), accepted.end(), [&](FuncOut &f) {
    for (auto &r : f.rels) if (r.gv && objcLocal(r.gv)) {
      af--; size_t n = countInsts(*f.F); ai -= n; auto &rr = reasons["objc reference slot"]; rr.first++; rr.second += n;
      return true;
    }
    return false;
  }), accepted.end());
  // split: promote local symbols crossing the boundary
  double ts = cpuNow();
  Mangler Mg;
  auto nameTM = makeTM(TT, CodeGenOptLevel::None);
  MCContext nameCtx(Triple(TT), nameTM->getMCAsmInfo(), nameTM->getMCRegisterInfo(), nameTM->getMCSubtargetInfo());
  const_cast<TargetLoweringObjectFile *>(nameTM->getObjFileLowering())->Initialize(nameCtx, *nameTM);
  std::set<const GlobalValue *> cross;
  for (auto &f : accepted) {
    if (f.F->hasLocalLinkage()) cross.insert(f.F);
    for (auto &r : f.rels) if (r.gv && r.gv->hasLocalLinkage()) cross.insert(r.gv);
  }
  std::map<const GlobalValue *, std::string> origName;
  for (auto *GVc : cross) {
    auto *GV = const_cast<GlobalValue *>(GVc);
    // the name the regular path would give it (private code gets the linker-visible 'l' prefix)
    SmallString<128> s; nameTM->getNameWithPrefix(s, GV, Mg); origName[GV] = s.str().str();
    if (!origNames) {
      // "\1" keeps the name verbatim. "___bl.<base>.<original>": an ordinary external name even when
      // the original is a linker-private 'l' name; the merge restores <original> and makes it local
      GV->setName("\1___bl." + base + "." + origName[GV]);
      GV->setLinkage(GlobalValue::ExternalLinkage);
      GV->setVisibility(GlobalValue::HiddenVisibility);
      GV->setDSOLocal(true);
    }
  }
  // llvm.used members are marked no-dead-strip, as the regular path does
  std::set<const GlobalValue *> used;
  if (auto *U = M_.getNamedGlobal("llvm.used"))
    if (auto *A = dyn_cast_or_null<ConstantArray>(U->getInitializer()))
      for (auto &op : A->operands()) used.insert(dyn_cast<GlobalValue>(op->stripPointerCasts()));
  std::map<const Function *, std::pair<bool, uint16_t>> fattr; // hidden, n_desc (before body deletion)
  for (auto &f : accepted)
    fattr[f.F] = {f.F->hasHiddenVisibility() || f.F->hasLocalLinkage(),
                  (uint16_t)((f.F->hasWeakLinkage() || f.F->hasLinkOnceLinkage() ? 0x80 : 0) | (used.count(f.F) ? 0x20 : 0))};
  auto nameOf = [&](const GlobalValue *GV) -> std::string {
    if (origNames) { auto it = origName.find(GV); if (it != origName.end()) return it->second; }
    SmallString<128> s; Mg.getNameWithPrefix(s, GV, false); return s.str().str();
  };
  ts = cpuNow() - ts;
  double tw = cpuNow();
  R.baseObj = MachOWriter::build(TT, accepted, nameOf,
                     [&](const Function *F) { return fattr[F].first; }, [&](const Function *F) { return fattr[F].second; },
                     [&](const GlobalValue *GV) { return GV->hasExternalWeakLinkage(); });
  tw = cpuNow() - tw;
  size_t baseBytes = 0;
  for (auto &f : accepted) baseBytes += f.code.size() * 4;
  // residual module
  for (auto &f : accepted) {
    Function *F = f.F;
    // A function of default visibility keeps its dso_local flag as it was: the regular code generator
    // reads the flag to place constants that hold a relative reference to the function
    // (__TEXT,__const when the target is dso_local, __DATA,__const when it is not).
    bool wasLocal = F->isDSOLocal();
    F->deleteBody();
    F->setLinkage(GlobalValue::ExternalLinkage);
    F->setVisibility(fattr[F].first ? GlobalValue::HiddenVisibility : GlobalValue::DefaultVisibility);
    F->setDSOLocal(fattr[F].first ? true : wasLocal);
  }
  R.te = te; R.ts = ts; R.tw = tw; R.baseBytes = baseBytes; R.misses = E.misses; R.missTime = E.missTime;
  return R;
}

// ---------------------------------------------------------------- in-process entry points
// For a compiler that links this file (BL_LIBRARY): before object emission, call split() on the
// optimised module; emit the module as usual into memory; then merge() the two objects.
namespace swift_baseline {
static std::mutex gLock;
bool split(Module &M, const char *cachePath, std::string &baseObj, std::string &stats) {
  std::lock_guard<std::mutex> g(gLock);
  static bool loaded = false;
  double t0 = cpuNow();
  // several compiler processes share one cache file: take a file lock to read or append it
  struct FLock { int fd; FLock(const std::string &p) { fd = ::open(p.c_str(), O_CREAT | O_RDWR, 0644); if (fd >= 0) ::flock(fd, LOCK_EX); }
                 ~FLock() { if (fd >= 0) { ::flock(fd, LOCK_UN); ::close(fd); } } };
  std::string lockPath = std::string(cachePath) + ".lock";
  if (!loaded) { FLock l(lockPath); loadCache(cachePath); loaded = true; }
  double tc = cpuNow() - t0;
  gLeafMemo.clear();
  if (const char *fa = getenv("SWIFT_BASELINE_FNATTRS")) { // census (test runs): every distinct set of function attributes
    static std::set<std::string> seenAttrs;
    std::string add;
    for (Function &F : M) if (!F.isDeclaration()) { std::string a = F.getAttributes().getFnAttrs().getAsString(); if (seenAttrs.insert(a).second) add += a + "\n"; }
    if (!add.empty()) { std::ofstream f(fa, std::ios::app); f << add; }
  }
  for (Function &F : M) if (F.getFnAttribute("probe-stack").getValueAsString() == "__chkstk_darwin") F.removeFnAttr("probe-stack");
  if (getenv("SWIFT_BASELINE_GEN")) { // fill the cache from this module first (cache building runs)
    std::string TT = M.getTargetTriple().str();
    gT.init(TT);
    StencilGen SG(M.getContext(), M.getDataLayout(), TT);
    std::vector<std::pair<std::string, Function *>> todo;
    Emitter E(M, SG, true, &todo);
    for (Function &F : M) { if (F.isDeclaration()) continue; E.reset(); FuncOut fo; E.emitFunction(F, fo); }
    std::vector<std::pair<std::string, Stencil>> out;
    compileStencils(*SG.SM, TT, todo, out);
    for (auto &[k, st] : out) gCache[k] = st;
    { FLock l(lockPath); appendCache(cachePath, out); }
    gLeafMemo.clear();
  }
  std::string base = sys::path::stem(M.getModuleIdentifier()).str();
  for (auto &c : base) if (!isalnum((unsigned char)c) && c != '_') c = '_';
  SplitResult R = splitModule(M, base, false, -1);
  for (auto &f : M) (void)f;
  baseObj = std::move(R.baseObj);
  char buf[1024];
  snprintf(buf, sizeof buf, "{\"mod\":\"%s\",\"fns\":%zu,\"insts\":%zu,\"acc_fns\":%zu,\"acc_insts\":%zu,\"t_emit\":%.4f,\"t_split\":%.4f,\"t_write\":%.4f,\"t_cache\":%.4f,\"misses\":%llu,\"t_miss\":%.4f,\"stable_hits\":%llu}",
           base.c_str(), R.nf, R.ni, R.af, R.ai, R.te, R.ts, R.tw, tc, (unsigned long long)R.misses, R.missTime, (unsigned long long)gStableHits);
  stats = buf;
  std::string rj;
  for (auto &[w, p] : R.reasons) {
    std::string k = w; for (auto &c : k) if (c == '"' || c == '\\') c = '\'';
    rj += (rj.empty() ? "" : ",") + std::string("\"") + k + "\":[" + std::to_string(p.first) + "," + std::to_string(p.second) + "]";
  }
  stats.pop_back(); stats += ",\"reasons\":{" + rj + "}}";
  return R.af > 0;
}
std::string merge(const std::string &rest, const std::string &base, std::string &err) { return objmerge::merge(rest, base, err); }
std::string writeObject(uint32_t platform, uint32_t minos, const std::vector<NFunc> &fns, const std::vector<NData> &data) { return MachOWriter::build(platform, minos, fns, data); }
} // namespace swift_baseline

#ifndef BL_LIBRARY
int main(int argc, char **argv) {
  InitializeAllTargetInfos(); InitializeAllTargets(); InitializeAllTargetMCs(); InitializeAllAsmPrinters(); InitializeAllAsmParsers(); InitializeAllDisassemblers();
  if (argc < 4) { errs() << "usage: qs-baseline gen <cache> <bc>... | emit <cache> <bc> <outdir> [--full] [--orig-names]\n"; return 2; }
  std::string mode = argv[1], cachePath = argv[2];
  double t0 = cpuNow();
  loadCache(cachePath);
  double tLoadCache = cpuNow() - t0;
  bool inited = false;
  if (mode == "gen") {
    size_t total = 0, bad = 0;
    std::map<std::string, unsigned> why;
    for (int a = 3; a < argc; a++) {
      gLeafMemo.clear();
      LLVMContext C;
      auto B = MemoryBuffer::getFile(argv[a]);
      auto M = parse(C, **B);
      std::string TT = M->getTargetTriple().str();
      if (!inited) { gT.init(TT); inited = true; }
      StencilGen SG(C, M->getDataLayout(), TT);
      std::vector<std::pair<std::string, Function *>> todo;
      Emitter E(*M, SG, true, &todo);
      for (Function &F : *M) {
        if (F.isDeclaration()) continue;
        E.reset();
        FuncOut fo;
        E.emitFunction(F, fo);
      }
      std::vector<std::pair<std::string, Stencil>> out;
      compileStencils(*SG.SM, TT, todo, out);
      for (auto &[k, s] : out) { total++; if (!s.ok) { bad++; why[s.why]++; } gCache[k] = s; }
      appendCache(cachePath, out);
      errs() << argv[a] << ": +" << out.size() << " stencils\n";
    }
    errs() << "new stencils " << total << " failed " << bad << "\n";
    for (auto &[w, n] : why) errs() << "  " << n << " " << w << "\n";
    return 0;
  }
  // emit
  std::string in = argv[3], outdir = argv[4];
  bool full = false, origNames = false, mergeOut = false;
  int parity = -1; // --select=even|odd: only every other function goes to the baseline (mixing test)
  for (int a = 5; a < argc; a++) {
    if (!strcmp(argv[a], "--full")) full = true;
    if (!strcmp(argv[a], "--orig-names")) origNames = true;
    if (!strcmp(argv[a], "--merge")) mergeOut = true; // one object <name>.o instead of base + rest
    if (!strcmp(argv[a], "--select=even")) parity = 0;
    if (!strcmp(argv[a], "--select=odd")) parity = 1;
  }
  std::string base = sys::path::stem(in).str();
  auto B = MemoryBuffer::getFile(in);
  LLVMContext C;
  double tp = cpuNow();
  auto M = parse(C, **B);
  tp = cpuNow() - tp;
  std::string TT = M->getTargetTriple().str();
  gT.init(TT);
  SplitResult R = splitModule(*M, base, origNames, parity);
  if (R.repeatOnly) return 0;
  if (!mergeOut || true) { std::ofstream(outdir + "/" + base + ".base.o", std::ios::binary).write(R.baseObj.data(), R.baseObj.size()); }
  auto &reasons = R.reasons; size_t nf = R.nf, ni = R.ni, af = R.af, ai = R.ai, baseBytes = R.baseBytes; double te = R.te, ts = R.ts, tw = R.tw;
  if (verifyModule(*M, &errs())) { errs() << "residual module invalid\n"; }
  double tr = codegen(*M, TT, outdir + "/" + base + ".rest.o");
  double tm = 0;
  if (mergeOut) {
    tm = cpuNow();
    auto slurp = [](const std::string &p) { std::ifstream f(p, std::ios::binary); return std::string(std::istreambuf_iterator<char>(f), {}); };
    std::string rp = outdir + "/" + base + ".rest.o", bp = outdir + "/" + base + ".base.o", err;
    std::string m = objmerge::merge(slurp(rp), slurp(bp), err);
    if (m.empty()) { errs() << "merge failed: " << err << "\n"; return 1; }
    std::ofstream(outdir + "/" + base + ".o", std::ios::binary).write(m.data(), m.size());
    sys::fs::remove(rp); sys::fs::remove(bp);
    tm = cpuNow() - tm;
  }
  double tf = 0;
  if (full) {
    LLVMContext C2;
    auto M2 = parse(C2, **B);
    tf = codegen(*M2, TT, outdir + "/" + base + ".full.o");
  }
  // reasons json
  std::string rj;
  for (auto &[w, p] : reasons) {
    std::string k = w; for (auto &c : k) if (c == '"' || c == '\\') c = '\'';
    rj += (rj.empty() ? "" : ",") + std::string("\"") + k + "\":[" + std::to_string(p.first) + "," + std::to_string(p.second) + "]";
  }
  printf("{\"misses\":%llu,\"t_miss\":%.4f,", (unsigned long long)R.misses, R.missTime);
  printf("\"mod\":\"%s\",\"fns\":%zu,\"insts\":%zu,\"acc_fns\":%zu,\"acc_insts\":%zu,\"t_parse\":%.4f,\"t_emit\":%.4f,"
         "\"t_split\":%.4f,\"t_write\":%.4f,\"t_rest\":%.4f,\"t_full\":%.4f,\"t_cache\":%.4f,\"t_merge\":%.4f,\"base_bytes\":%zu,\"reasons\":{%s}}\n",
         base.c_str(), nf, ni, af, ai, tp, te, ts, tw, tr, tf, tLoadCache, tm, baseBytes, rj.c_str());
  return 0;
}
#endif // BL_LIBRARY
