//
// This file is distributed under the MIT License. See LICENSE for details.
//
#define DEBUG_TYPE "smack-rep"
#include "smack/SmackRep.h"
#include "smack/CodifyStaticInits.h"
#include "smack/SmackOptions.h"
#include "smack/VectorOperations.h"
#include "llvm/ADT/StringExtras.h"

#include "smack/BoogieAst.h"
#include "smack/Debug.h"
#include "smack/Naming.h"
#include "smack/Regions.h"
#include "smack/SmackWarnings.h"
#include "smack/Staged.h"

#include <functional>
#include <list>
#include <queue>
#include <set>

namespace {
using namespace llvm;

std::list<CallInst *> findCallers(Function *F) {
  std::list<CallInst *> callers;

  if (F) {
    std::queue<User *> users;
    std::set<User *> covered;

    users.push(F);
    covered.insert(F);

    while (!users.empty()) {
      auto U = users.front();
      users.pop();

      if (CallInst *CI = dyn_cast<CallInst>(U))
        callers.push_back(CI);

      else
        for (auto V : U->users())
          if (!covered.count(V)) {
            users.push(V);
            covered.insert(V);
          }
    }
  }

  return callers;
}
} // namespace

namespace smack {

std::string indexedName(std::string name,
                        std::initializer_list<std::string> idxs) {
  std::stringstream idxd;
  idxd << name;
  for (auto idx : idxs)
    idxd << "." << idx;
  return idxd.str();
}

std::string indexedName(std::string name,
                        std::initializer_list<unsigned> idxs) {
  std::stringstream idxd;
  idxd << name;
  for (auto idx : idxs)
    idxd << "." << idx;
  return idxd.str();
}

bool isFloat(const llvm::Type *t) { return t->isFloatingPointTy(); }

bool isFloat(const llvm::Value *v) { return isFloat(v->getType()); }

Regex STRING_CONSTANT("^\\.str[0-9]*$");

bool isCodeString(const llvm::Value *V) {
  for (llvm::Value::const_user_iterator U1 = V->user_begin();
       U1 != V->user_end(); ++U1) {
    if (const Constant *C = dyn_cast<const Constant>(*U1)) {
      for (llvm::Value::const_user_iterator U2 = C->user_begin();
           U2 != C->user_end(); ++U2) {
        if (const CallInst *CI = dyn_cast<const CallInst>(*U2)) {
          llvm::Function *F = CI->getCalledFunction();
          std::string name = F && F->hasName() ? F->getName().str() : "";
          if (name.find(Naming::CODE_PROC) != std::string::npos ||
              name.find(Naming::TOP_DECL_PROC) != std::string::npos ||
              name.find(Naming::DECL_PROC) != std::string::npos) {
            return true;
          }
        }
      }
    }
  }
  return false;
}

SmackRep::SmackRep(const DataLayout *L, Naming *N, Program *P, Regions *R)
    : targetData(L), naming(N), program(P), regions(R), globalsOffset(0),
      externsOffset(-32768), uniqueFpNum(0),
      ptrSizeInBits(targetData->getPointerSizeInBits()) {
  if (SmackOptions::MemorySafety)
    initFuncs.push_back("$global_allocations");
  initFuncs.push_back(Naming::STATIC_INIT_PROC);
}

void SmackRep::addAuxiliaryDeclaration(Decl *D) {
  if (auxDecls.count(D->getName()))
    return;
  auxDecls[D->getName()] = D;
}

std::list<Decl *> SmackRep::auxiliaryDeclarations() {
  std::list<Decl *> ds;
  for (auto D : auxDecls)
    ds.push_back(D.second);
  if (!searched.empty())
    ds.push_back(Decl::code(Naming::SCAN_AT, "function " + Naming::SCAN_AT +
                                                 "(p: ref) : bool;\n"));
  return ds;
}

std::string SmackRep::getString(const llvm::Value *v) {
  if (const llvm::ConstantExpr *constantExpr =
          llvm::dyn_cast<const llvm::ConstantExpr>(v))
    if (constantExpr->getOpcode() == llvm::Instruction::GetElementPtr)
      if (const llvm::GlobalValue *cc = llvm::dyn_cast<const llvm::GlobalValue>(
              constantExpr->getOperand(0)))
        if (const llvm::ConstantDataSequential *cds =
                llvm::dyn_cast<const llvm::ConstantDataSequential>(
                    cc->getOperand(0)))
          return cds->getAsCString().str();
  return "";
}

unsigned SmackRep::getElementSize(const llvm::Value *v) {
  return getSize(v->getType()->getPointerElementType());
}

unsigned SmackRep::getIntSize(const llvm::Value *v) {
  return getSize(v->getType());
}

unsigned SmackRep::getIntSize(const llvm::Type *t) {
  return t->getIntegerBitWidth();
}

unsigned SmackRep::getSize(llvm::Type *T) {
  return T->isSingleValueType() ? targetData->getTypeSizeInBits(T)
                                : targetData->getTypeStoreSizeInBits(T);
}

std::string SmackRep::pointerType() {
  std::stringstream s;
  s << (SmackOptions::BitPrecisePointers ? "bv" : "i");
  s << ptrSizeInBits;
  return s.str();
}

std::string SmackRep::intType(unsigned width) {
  if (width == std::numeric_limits<unsigned>::max())
    return "int";
  else
    return (SmackOptions::BitPrecise ? "bv" : "i") + std::to_string(width);
}

std::string SmackRep::vectorType(int n, Type *T) {
  std::stringstream s;
  s << Naming::VECTOR_TYPE << "." << n << "x" << type(T);
  return s.str();
}

// A struct or array value is a datatype with one constructor and one field per
// element, named after its layout, so that types with the same layout share
// it: { i8*, i32 } is $s2.ref.i32 and [4 x i8] is $a4.i8. Element types are
// named the same way, so a nested aggregate names its own datatype.
std::string SmackRep::aggregateType(const llvm::Type *T) {
  std::list<std::string> fields;
  std::stringstream s;
  if (auto ST = llvm::dyn_cast<const llvm::StructType>(T)) {
    s << "$s" << ST->getNumElements();
    for (auto E : ST->elements()) {
      fields.push_back(type(E));
      s << "." << fields.back();
    }
  } else {
    auto AT = llvm::cast<const llvm::ArrayType>(T);
    auto E = type(AT->getElementType());
    s << "$a" << AT->getNumElements() << "." << E;
    fields.assign(AT->getNumElements(), E);
  }
  std::string name = s.str();
  if (!auxDecls.count(name)) {
    std::stringstream d;
    d << "datatype " << name << " { mk." << name << "(";
    unsigned i = 0;
    for (auto &F : fields) {
      d << (i ? ", " : "") << aggregateField(i) << ": " << F;
      i++;
    }
    d << ") }";
    addAuxiliaryDeclaration(Decl::code(name, d.str()));
  }
  return name;
}

std::string SmackRep::aggregateConstructor(const llvm::Type *T) {
  return "mk." + aggregateType(T);
}

std::string SmackRep::aggregateField(unsigned idx) {
  return "f" + std::to_string(idx);
}

const Expr *SmackRep::aggregateValue(const llvm::Type *T,
                                     std::list<const llvm::Value *> elements) {
  std::list<const Expr *> args;
  for (auto E : elements)
    args.push_back(expr(E));
  return Expr::fn(aggregateConstructor(T), args);
}

std::string SmackRep::opName(const std::string &operation,
                             std::list<const llvm::Type *> types) {
  std::stringstream s;
  s << operation;
  for (auto t : types)
    s << "." << type(t);
  return s.str();
}

std::string SmackRep::opName(const std::string &operation,
                             std::initializer_list<unsigned> types) {
  std::stringstream s;
  s << operation;
  for (auto t : types)
    s << "." << intType(t);
  return s.str();
}

std::string SmackRep::procName(const llvm::User &U) {
  if (const llvm::CallInst *CI = llvm::dyn_cast<const llvm::CallInst>(&U))
    return procName(CI->getCalledFunction(), U);
  else
    llvm_unreachable("Unexpected user expression.");
}

std::string SmackRep::procName(llvm::Function *F, const llvm::User &U) {
  std::list<const llvm::Type *> types;
  for (unsigned i = 0; i < U.getNumOperands() - 1; i++)
    types.push_back(U.getOperand(i)->getType());
  return procName(F, types);
}

std::string SmackRep::procName(llvm::Function *F,
                               std::list<const llvm::Type *> types) {
  std::stringstream name;
  name << naming->get(*F);
  if (F->isVarArg())
    for (auto *T : types)
      name << "." << type(T);
  return name.str();
}

std::string SmackRep::type(const llvm::Type *t) {

  if (t->isFloatingPointTy()) {
    if (!SmackOptions::FloatEnabled)
      return Naming::UNINTERPRETED_FLOAT_TYPE;
    if (t->isHalfTy())
      return Naming::HALF_TYPE;
    else if (t->isFloatTy())
      return Naming::FLOAT_TYPE;
    else if (t->isDoubleTy())
      return Naming::DOUBLE_TYPE;
    else if (t->isX86_FP80Ty())
      return Naming::LONG_DOUBLE_TYPE;
    else
      llvm_unreachable("Unsupported floating-point type.");
  }

  else if (t->isIntegerTy())
    return intType(t->getIntegerBitWidth());

  else if (t->isPointerTy())
    return Naming::PTR_TYPE;

  else if (auto VT = dyn_cast<FixedVectorType>(t))
    return vectorType(VT->getNumElements(), VT->getElementType());

  else if (t->isStructTy() || t->isArrayTy())
    return aggregateType(t);

  else
    return Naming::PTR_TYPE;
}

std::string SmackRep::type(const llvm::Value *v) { return type(v->getType()); }

unsigned SmackRep::storageSize(llvm::Type *T) {
  return targetData->getTypeStoreSize(T);
}

unsigned SmackRep::offset(llvm::ArrayType *T, unsigned idx) {
  return storageSize(T->getElementType()) * idx;
}

unsigned SmackRep::offset(llvm::StructType *T, unsigned idx) {
  return targetData->getStructLayout(T)->getElementOffset(idx);
}

std::string SmackRep::memReg(unsigned idx) {
  return indexedName(Naming::MEMORY, {idx});
}

std::string SmackRep::memType(unsigned region) {
  std::stringstream s;
  if (!regions->get(region).isSingleton() ||
      (SmackOptions::BitPrecise && SmackOptions::NoByteAccessInference))
    s << "[" << Naming::PTR_TYPE << "] ";
  const Type *T = regions->get(region).getType();
  s << (T ? type(T) : intType(8));
  return s.str();
}

std::string SmackRep::memPath(unsigned region) { return memReg(region); }

std::string SmackRep::memPath(const llvm::Value *v) {
  return memPath(regions->idx(v));
}

std::list<std::pair<std::string, std::string>> SmackRep::memoryMaps() {
  std::list<std::pair<std::string, std::string>> mms;
  for (unsigned i = 0; i < regions->size(); i++)
    mms.push_back({memReg(i), memType(i)});
  return mms;
}

bool SmackRep::isExternal(const llvm::Value *v) {
  return v->getType()->isPointerTy() &&
         !regions->get(regions->idx(v)).isAllocated();
}

const Stmt *SmackRep::alloca(llvm::AllocaInst &i) {
  const Expr *size = Expr::fn(
      "$mul.ref", pointerLit(storageSize(i.getAllocatedType())),
      integerToPointer(expr(i.getArraySize()), getIntSize(i.getArraySize())));

  // TODO this should not be a pointer type.
  return Stmt::call(Naming::ALLOC, {size}, {naming->get(i)});
}

// The number of bytes that a memcpy or memset writes, if it is a constant.
static unsigned blockLength(const llvm::MemIntrinsic &I) {
  if (auto CI = dyn_cast<ConstantInt>(I.getLength()))
    return CI->getZExtValue();
  return std::numeric_limits<unsigned>::max();
}

const Stmt *SmackRep::memcpy(const llvm::MemCpyInst &mci) {
  unsigned length = blockLength(mci);

  unsigned r1 = regions->idx(mci.getRawDest(), length);
  unsigned r2 = regions->idx(mci.getRawSource(), length);

  const Type *T = regions->get(r1).getType();
  Decl *P = memcpyProc(T ? type(T) : intType(8), length);
  auxDecls[P->getName()] = P;

  const Value *dst = mci.getRawDest(), *src = mci.getRawSource(),
              *len = mci.getLength();

  return Stmt::call(
      P->getName(),
      {Expr::id(memReg(r1)), Expr::id(memReg(r2)), expr(dst), expr(src),
       integerToPointer(expr(len), len->getType()->getIntegerBitWidth()),
       Expr::lit(mci.isVolatile())},
      {memReg(r1)});
}

const Stmt *SmackRep::memset(const llvm::MemSetInst &msi) {
  unsigned length = blockLength(msi);

  unsigned r = regions->idx(msi.getRawDest(), length);

  const Type *T = regions->get(r).getType();
  Decl *P = memsetProc(T ? type(T) : intType(8), length);
  auxDecls[P->getName()] = P;

  const Value *dst = msi.getRawDest(), *val = msi.getValue(),
              *len = msi.getLength();

  return Stmt::call(
      P->getName(),
      {Expr::id(memReg(r)), expr(dst), expr(val),
       integerToPointer(expr(len), len->getType()->getIntegerBitWidth()),
       Expr::lit(msi.isVolatile())},
      {memReg(r)});
}

// --zero-init-lambdas. Whether `si`, a store of __SMACK_static_init, writes
// an element of a global to a region that zeroFill can initialize: a map of
// integers or of pointers, with integer pointers (as for the memory intrinsic
// summaries; see readOverCopy). If so, describes the store in `S`. The zero
// that a fill of the region writes is any integer zero or null pointer, except
// that maps of bit-vectors take only a zero of their own kind (a null pointer
// stored to a byte map goes through $p2i). A store wider than a byte to an
// untyped map of unbounded integers is partial: it writes one address and
// leaves the rest of its bytes as they were.
bool SmackRep::initStore(const llvm::StoreInst &si, InitStore &S) {
  if (SmackOptions::BitPrecisePointers)
    return false;
  const Value *P = si.getPointerOperand();
  const Value *V = si.getValueOperand();
  APInt offset(targetData->getIndexTypeSizeInBits(P->getType()), 0);
  S.global = dyn_cast<GlobalVariable>(
      P->stripAndAccumulateConstantOffsets(*targetData, offset, true));
  if (!S.global || offset.isNegative())
    return false;
  S.region = regions->idx(P);
  const Type *T = regions->get(S.region).getType();
  if (regions->get(S.region).isSingleton() ||
      (T && !T->isIntegerTy() && !T->isPointerTy()))
    return false;
  unsigned long long size =
      targetData->getTypeStoreSize(V->getType()).getFixedSize();
  S.begin = offset.getZExtValue();
  S.end = S.begin + size;
  bool null = isa<ConstantPointerNull>(V);
  const ConstantInt *CI = dyn_cast<ConstantInt>(V);
  bool zeroInt = CI && CI->isZero();
  if (SmackOptions::BitPrecise)
    S.zero = T && T->isPointerTy() ? null : zeroInt;
  else
    S.zero = null || zeroInt;
  S.partial = !SmackOptions::BitPrecise && !T && size > 1;
  return true;
}

// `M := (lambda $x: ref :: if (p1 <= $x && $x < p1 + n1) || (p2 <= $x && ...)
// then 0 else M[$x])` for region R: the map M with its own zero at every
// address of every run, where a run starts at the address p of a global plus
// an offset and has n bytes. All the runs of a region are in one lambda. The
// verifier answers a read through only so many assignments of this kind, and
// with one for each run a region of more than about twenty runs lost what the
// initializer had stored before them.
const Stmt *SmackRep::zeroFill(unsigned R, const std::vector<ZeroRun> &runs) {
  const Type *T = regions->get(R).getType();
  const Expr *zero = T && T->isPointerTy()
                         ? Expr::id(Naming::NULL_VAL)
                         : integerLit(0ULL, T ? T->getIntegerBitWidth() : 8);
  const Expr *M = Expr::id(memPath(R));
  const Expr *x = Expr::id("$x");
  std::vector<const Expr *> inside;
  for (const ZeroRun &run : runs) {
    const Expr *p = pa(expr(run.global), run.offset);
    inside.push_back(
        Expr::and_(Expr::fn("$sle.ref.bool", p, x),
                   Expr::fn("$slt.ref.bool", x, pa(p, run.length))));
  }
  // Joined in pairs, so that many runs do not nest deeply.
  while (inside.size() > 1) {
    std::vector<const Expr *> pairs;
    for (size_t i = 0; i < inside.size(); i += 2)
      pairs.push_back(i + 1 < inside.size()
                          ? Expr::or_(inside[i], inside[i + 1])
                          : inside[i]);
    inside.swap(pairs);
  }
  return Stmt::assign(
      M, Expr::lambda({{"$x", Naming::PTR_TYPE}},
                      Expr::ifThenElse(inside[0], zero, Expr::sel(M, x))));
}

// What an instruction without side effects computes, as an expression over
// its operands.
static const Expr *value(SmackRep &R, const llvm::Instruction &I) {
  if (auto B = dyn_cast<BinaryOperator>(&I))
    return R.bop(B);
  if (auto C = dyn_cast<CmpInst>(&I))
    return R.cmp(C);
  if (auto C = dyn_cast<CastInst>(&I))
    return R.cast(C);
  if (auto G = dyn_cast<GetElementPtrInst>(&I))
    return R.ptrArith(G);
  if (auto S = dyn_cast<SelectInst>(&I))
    return R.select(S);
  if (auto L = dyn_cast<LoadInst>(&I))
    return R.load(L->getPointerOperand());
  llvm_unreachable("Unexpected instruction in a loop summary.");
}

// --summarize-loops: the assumption of a search loop. The instructions from
//   k = __SMACK_scan_index()
// to
//   __SMACK_scan_none(k, x, lo, hi, stride, c1, ..., cn)
// compute, for iteration k of the loop, the address x that it reads and
// whether each early exit leaves (c1, ..., cn). With k == ($x - lo) / stride
// they become
//   assume (forall $x: ref :: lo <= $x && $x < hi ==> !(c1 || ... || cn));
// For a stride above one, only the addresses that the loop reads count. The
// solver uses the assumption at the addresses that scanAt gives it, and the
// first address of the range is one of them.
const Stmt *SmackRep::scanNone(const llvm::CallInst &index,
                               const llvm::CallInst &none) {
  auto X = none.getArgOperand(1);
  const Expr *lo = expr(none.getArgOperand(2));
  const Expr *hi = expr(none.getArgOperand(3));
  auto stride = llvm::cast<ConstantInt>(none.getArgOperand(4))->getZExtValue();
  unsigned width = index.getType()->getIntegerBitWidth();

  const Expr *x = Expr::id("$x");
  const Expr *k = pointerToInteger(Expr::fn("$sub.ref", x, lo), width);
  const Expr *range = Expr::and_(Expr::fn("$sle.ref.bool", lo, x),
                                 Expr::fn("$slt.ref.bool", x, hi));
  if (stride > 1) {
    const Expr *s = integerLit((unsigned long long)stride, width);
    range = Expr::and_(range, Expr::eq(Expr::fn(opName("$urem", {width}), k, s),
                                       integerLit(0ULL, width)));
    k = Expr::fn(opName("$udiv", {width}), k, s);
  }

  bound[&index] = k;
  bound[X] = x;
  for (auto I = index.getNextNode(); I != &none; I = I->getNextNode())
    if (I != X)
      bound[I] = value(*this, *I);
  const Expr *leaves = nullptr;
  for (unsigned i = 5; i < none.arg_size(); i++) {
    const Expr *c = Expr::eq(expr(none.getArgOperand(i)), integerLit(1ULL, 1));
    leaves = leaves ? Expr::or_(leaves, c) : c;
  }
  bound.clear();
  return Stmt::assume(Expr::and_(
      Expr::fn(Naming::SCAN_AT, lo),
      Expr::forall({{"$x", Naming::PTR_TYPE}}, Expr::fn(Naming::SCAN_AT, x),
                   Expr::impl(range, Expr::not_(leaves)))));
}

// --summarize-loops. The solver uses the assumption of a search loop only at
// the addresses that it is given: those x with $scan.at(x). They are the
// addresses that the program itself mentions when it reads or writes a region
// that a search loop walks: each such load and store is followed by its own.
// The other regions give none: the assumption of a loop that looks up a table
// for each element would otherwise be used again at every address of the
// table. The contents of a block also change at addresses that nothing
// mentions: after a store, and at the two ends of a block that is filled,
// copied or searched.
// Returns `assume $scan.at(P + offset)` for an address in the region of P, or
// null when no search loop walks that region.
const Stmt *SmackRep::scanAt(const llvm::Value *P, unsigned long long offset) {
  if (searched.empty())
    return nullptr;
  return scanAt(regions->idx(P), P, offset);
}

const Stmt *SmackRep::scanAt(unsigned region, const llvm::Value *P,
                             unsigned long long offset) {
  if (!searched.count(region))
    return nullptr;
  return Stmt::assume(Expr::fn(Naming::SCAN_AT, pa(expr(P), offset)));
}

// --summarize-loops: the regions that the search loops of the module walk.
// What a region holds may have been copied from another one, and a fact about
// the source is then a fact about the copy, so the sources count as well.
void SmackRep::findSearched(const llvm::Module &M) {
  auto none = M.getFunction(Naming::SCAN_NONE);
  if (!none)
    return;
  for (auto U : none->users())
    if (auto C = dyn_cast<CallInst>(U))
      searched.insert(regions->idx(C->getArgOperand(1)));

  std::vector<std::pair<unsigned, unsigned>> copies;
  for (auto &F : M)
    for (auto &B : F)
      for (auto &I : B)
        if (auto T = dyn_cast<MemTransferInst>(&I)) {
          unsigned length = blockLength(*T);
          copies.push_back({regions->idx(T->getRawDest(), length),
                            regions->idx(T->getRawSource(), length)});
        }
  bool grew;
  do {
    grew = false;
    for (auto &copy : copies)
      if (searched.count(copy.first) && searched.insert(copy.second).second)
        grew = true;
  } while (grew);
}

const Stmt *SmackRep::valueAnnotation(const CallInst &CI) {
  std::string name;
  std::list<const Expr *> args({expr(CI.getArgOperand(0))});
  std::list<std::string> rets({naming->get(CI)});
  std::list<const Attr *> attrs;

  assert(CI.arg_size() > 0 && "Expected at least one argument.");
  assert(CI.arg_size() <= 2 && "Expected at most two arguments.");
  const Value *V = CI.getArgOperand(0)->stripPointerCastsAndAliases();

  if (CI.arg_size() == 1) {
    name = indexedName(Naming::VALUE_PROC, {type(V->getType())});
    if (dyn_cast<const Argument>(V)) {
      attrs.push_back(Attr::attr("name", {Expr::id(naming->get(*V))}));

    } else if (auto LI = dyn_cast<const LoadInst>(V)) {
      auto GEP = dyn_cast<const GetElementPtrInst>(LI->getPointerOperand());
      assert(GEP && "Expected GEP argument to load instruction.");
      auto A = dyn_cast<const Argument>(GEP->getPointerOperand());
      assert(A && "Expected function argument to GEP instruction.");
      auto T = GEP->getResultElementType();
      const unsigned bits = this->getSize(T);
      const unsigned bytes = bits / 8;
      const unsigned R = regions->idx(GEP);
      bool bytewise = regions->get(R).bytewiseAccess();
      attrs.push_back(Attr::attr("name", {Expr::id(naming->get(*A))}));
      attrs.push_back(Attr::attr(
          "field", {
                       Expr::lit(Naming::LOAD + "." +
                                 (bytewise ? "bytes." : "") + intType(bits)),
                       Expr::id(memPath(R)),
                       ptrArith(GEP),
                       Expr::lit(bytes),
                   }));

    } else {
      llvm_unreachable("Unexpected argument type.");
    }

  } else {
    name = Naming::VALUE_PROC + "s";
    const Argument *A;
    Type *T;
    const Expr *addr;

    if ((A = dyn_cast<const Argument>(V))) {
      auto PT = dyn_cast<const PointerType>(A->getType());
      assert(PT && "Expected pointer argument.");
      T = PT->getPointerElementType();
      addr = expr(A);

    } else if (auto GEP = dyn_cast<const GetElementPtrInst>(V)) {
      A = dyn_cast<const Argument>(GEP->getPointerOperand());
      assert(A && "Expected function argument to GEP instruction.");
      T = GEP->getResultElementType();
      addr = ptrArith(GEP);

    } else if (auto LI = dyn_cast<const LoadInst>(V)) {
      auto GEP = dyn_cast<const GetElementPtrInst>(LI->getPointerOperand());
      assert(GEP && "Expected GEP argument to load instruction.");
      A = dyn_cast<const Argument>(GEP->getPointerOperand());
      assert(A && "Expected function argument to GEP instruction.");
      assert(A->hasName() && "Expected named argument.");
      auto PT = dyn_cast<PointerType>(V->getType());
      assert(PT && "Expected pointer type result of load instruction.");
      T = PT->getPointerElementType();
      addr = ptrArith(GEP);

    } else {
      llvm_unreachable("Unexpected argument type.");
    }

    assert(T && "Unkown access type.");
    auto I = dyn_cast<ConstantInt>(CI.getArgOperand(1));
    assert(I && "expected constant size expression.");
    const unsigned count = I->getZExtValue();
    const unsigned bits = this->getSize(T);
    const unsigned bytes = bits / 8;
    const unsigned length = count * bytes;
    const unsigned R = regions->idx(V, length);
    bool bytewise = regions->get(R).bytewiseAccess();
    args.push_back(expr(CI.getArgOperand(1)));
    attrs.push_back(Attr::attr("name", {Expr::id(naming->get(*A))}));
    attrs.push_back(Attr::attr(
        "array",
        {Expr::lit(Naming::LOAD + "." + (bytewise ? "bytes." : "") +
                   intType(bits)),
         Expr::id(memPath(R)), addr, Expr::lit(bytes), Expr::lit(length)}));
  }

  return Stmt::call(name, args, rets, attrs);
}

const Stmt *SmackRep::returnValueAnnotation(const CallInst &CI) {
  assert(CI.arg_size() == 0 && "Expected no operands.");
  Type *T = CI.getParent()->getParent()->getReturnType();
  std::string name = indexedName(Naming::VALUE_PROC, {type(T)});
  return Stmt::call(name, std::list<const Expr *>({Expr::id(Naming::RET_VAR)}),
                    std::list<std::string>({naming->get(CI)}),
                    {Attr::attr("name", {Expr::id(Naming::RET_VAR)})});
}

// TODO work the following into SmackRep::returnValueAnnotation
// const Stmt* SmackRep::returnObjectAnnotation(const CallInst& CI) {
//   assert(CI.arg_size() == 1 && "Expected one operand.");
//   const Value* V = nullptr; // FIXME GET A VALUE HERE
//   assert(V && "Unknown return value.");
//   const Value* N = CI.getArgOperand(0);
//   const PointerType* T =
//     dyn_cast<PointerType>(CI.getParent()->getParent()->getReturnType());
//   assert(T && "Expected pointer return type.");
//
//   if (auto I = dyn_cast<ConstantInt>(N)) {
//     const unsigned bound = I->getZExtValue();
//     const unsigned bits = T->getElementType()->getIntegerBitWidth();
//     const unsigned bytes = bits / 8;
//     const unsigned length = bound * bytes;
//     const unsigned R = regions->idx(V, length);
//     bool bytewise = regions->get(R).bytewiseAccess();
//     std::string L = Naming::LOAD + "." + (bytewise ? "bytes." : "") +
//     intType(bits);
//     return Stmt::call(Naming::OBJECT_PROC,
//       std::vector<const Expr*>({
//         Expr::id(Naming::RET_VAR),
//         Expr::lit(bound)
//       }),
//       std::vector<std::string>({ naming->get(CI) }),
//       std::vector<const Attr*>({
//         Attr::attr(L, {
//           Expr::id(memPath(R)),
//           Expr::lit(bytes),
//           Expr::lit(length)
//         })
//       }));
//
//   } else {
//     llvm_unreachable("Non-constant size expression not yet handled.");
//   }
//
// }

bool SmackRep::isUnsafeFloatAccess(const Type *elemTy, const Type *resultTy) {
  if (elemTy->isFloatingPointTy()) {
    bool isByteMap = !resultTy || (resultTy->isIntegerTy() &&
                                   resultTy->getIntegerBitWidth() == 8UL);
    if (isByteMap && !SmackOptions::BitPrecise)
      return true;
    assert(resultTy->isFloatingPointTy() && "Unsupported map result type.");
  }
  return false;
}

const Expr *SmackRep::load(const llvm::Value *P) {
  const PointerType *T = dyn_cast<PointerType>(P->getType());
  assert(T && "Expected pointer type.");
  const unsigned R = regions->idx(P);
  bool bytewise = regions->get(R).bytewiseAccess();
  bool singleton = regions->get(R).isSingleton();
  const Type *resultTy = regions->get(R).getType();
  const Expr *M = Expr::id(memPath(R));
  std::string N =
      Naming::LOAD + "." +
      (bytewise ? "bytes."
                : (isUnsafeFloatAccess(T->getPointerElementType(), resultTy)
                       ? "unsafe."
                       : "")) +
      type(T->getPointerElementType());
  return singleton ? M : Expr::fn(N, M, SmackRep::expr(P));
}

const Stmt *SmackRep::store(const Value *P, const Value *V) {
  return store(P, expr(V));
}

const Stmt *SmackRep::store(const Value *P, const Expr *V) {
  const PointerType *T = dyn_cast<PointerType>(P->getType());
  assert(T && "Expected pointer type.");
  return store(regions->idx(P), T->getPointerElementType(), expr(P), V);
}

const Stmt *SmackRep::store(unsigned R, const Type *T, const Expr *P,
                            const Expr *V) {
  bool bytewise = regions->get(R).bytewiseAccess();
  bool singleton = regions->get(R).isSingleton();
  const Type *resultTy = regions->get(R).getType();
  std::string N =
      Naming::STORE + "." +
      (bytewise ? "bytes."
                : (isUnsafeFloatAccess(T, resultTy) ? "unsafe." : "")) +
      type(T);
  const Expr *M = Expr::id(memPath(R));
  return Stmt::assign(M, singleton ? V : Expr::fn(N, M, P, V));
}

const Expr *SmackRep::pa(const Expr *base, long long idx, unsigned size) {
  if (idx >= 0) {
    return pa(base, pointerLit(idx), pointerLit(size));
  } else {
    return pa(base,
              Expr::fn("$sub.ref", pointerLit(0ULL),
                       pointerLit((unsigned long long)std::abs(idx))),
              pointerLit(size));
  }
}

const Expr *SmackRep::pa(const Expr *base, const Expr *idx, unsigned size) {
  return pa(base, idx, pointerLit(size));
}

const Expr *SmackRep::pa(const Expr *base, unsigned long long offset) {
  return offset > 0 ? pa(base, pointerLit(offset)) : base;
}

const Expr *SmackRep::pa(const Expr *base, const Expr *idx, const Expr *size) {
  return pa(base, Expr::fn("$mul.ref", idx, size));
}

const Expr *SmackRep::pa(const Expr *base, const Expr *offset) {
  return Expr::fn("$add.ref", base, offset);
}

const Expr *SmackRep::pointerToInteger(const Expr *e, unsigned width) {
  e = bitConversion(e, SmackOptions::BitPrecisePointers,
                    SmackOptions::BitPrecise);
  if (ptrSizeInBits < width)
    e = Expr::fn(opName("$zext", {ptrSizeInBits, width}), e);
  else if (ptrSizeInBits > width)
    e = Expr::fn(opName("$trunc", {ptrSizeInBits, width}), e);
  return e;
}

const Expr *SmackRep::integerToPointer(const Expr *e, unsigned width) {
  if (width < ptrSizeInBits)
    e = Expr::fn(opName("$zext", {width, ptrSizeInBits}), e);
  else if (width > ptrSizeInBits)
    e = Expr::fn(opName("$trunc", {width, ptrSizeInBits}), e);
  e = bitConversion(e, SmackOptions::BitPrecise,
                    SmackOptions::BitPrecisePointers);
  return e;
}

const Expr *SmackRep::bitConversion(const Expr *e, bool src, bool dst) {
  if (src == dst)
    return e;
  std::stringstream fn;
  fn << (src ? "$bv2int" : "$int2bv") << "." << ptrSizeInBits;
  return Expr::fn(fn.str(), e);
}

const Expr *SmackRep::pointerLit(unsigned long long v) {
  return SmackOptions::BitPrecisePointers ? Expr::lit(v, ptrSizeInBits)
                                          : Expr::lit(v);
}

const Expr *SmackRep::pointerLit(long long v) {
  if (v >= 0)
    return pointerLit((unsigned long long)v);
  else
    return Expr::fn("$sub.ref", pointerLit(0ULL),
                    pointerLit((unsigned long long)std::abs(v)));
}

const Expr *SmackRep::integerLit(unsigned long long v, unsigned width) {
  return SmackOptions::BitPrecise ? Expr::lit(v, width) : Expr::lit(v);
}

const Expr *SmackRep::integerLit(long long v, unsigned width) {
  if (v >= 0)
    return integerLit((unsigned long long)v, width);
  else {
    std::stringstream op;
    op << "$sub." << (SmackOptions::BitPrecise ? "bv" : "i") << width;
    return Expr::fn(op.str(), integerLit(0ULL, width),
                    integerLit((unsigned long long)std::abs(v), width));
  }
}

const Expr *SmackRep::lit(const llvm::Value *v, bool isUnsigned,
                          bool isUnsignedInst) {
  using namespace llvm;

  if (const ConstantInt *ci = llvm::dyn_cast<const ConstantInt>(v)) {
    const APInt &API = ci->getValue();
    unsigned width = ci->getBitWidth();

    // This is heuristics for choosing between generating an unsigned vs
    // signed constant (since LLVM does not keep track of that).
    // Signed values -1 is special since it appears often because i--
    // gets translated into i + (-1), and so in that context it should
    // be a signed integer.
    bool neg =
        width > 1 && (isUnsigned ? (isUnsignedInst ? false : API.isAllOnes())
                                 : ci->isNegative());
    SmallString<32> str;
    (neg ? API.abs() : API).toString(str, 10, false);
    const Expr *e = SmackOptions::BitPrecise
                        ? Expr::lit(std::string(str), width)
                        : Expr::lit(std::string(str), 0);
    std::stringstream op;
    op << "$sub." << (SmackOptions::BitPrecise ? "bv" : "i") << width;
    return neg ? Expr::fn(op.str(), integerLit(0ULL, width), e) : e;

  } else if (const ConstantFP *CFP = dyn_cast<const ConstantFP>(v)) {
    if (SmackOptions::FloatEnabled) {
      const APFloat APF = CFP->getValueAPF();
      const Type *type = CFP->getType();
      unsigned expSize, sigSize;
      if (type->isHalfTy()) {
        expSize = 5;
        sigSize = 11;
      } else if (type->isFloatTy()) {
        expSize = 8;
        sigSize = 24;
      } else if (type->isDoubleTy()) {
        expSize = 11;
        sigSize = 53;
      } else if (type->isX86_FP80Ty()) {
        expSize = 15;
        sigSize = 65;
      } else {
        llvm_unreachable("Unsupported floating-point type.");
      }
      const APInt API = APF.bitcastToAPInt();
      const APInt exp = API.lshr(sigSize - 1).trunc(expSize);
      APInt sig = API.trunc(sigSize - 1).zext(sigSize);

      if (exp.isAllOnesValue()) {
        if (sig != 0) {
          return Expr::lit("NaN", sigSize, expSize);
        }
        if (API.isNegative()) {
          return Expr::lit("-oo", sigSize, expSize);
        }
        return Expr::lit("+oo", sigSize, expSize);
      }

      if (exp != 0) {
        sig.setBit(sigSize - 1); // hidden bit
      }

      APInt bias = APInt::getSignedMaxValue(expSize);
      if (exp == 0) {
        --bias;
      }

      bool overflow;
      APInt moveDec = exp.usub_ov(bias, overflow);
      moveDec &= APInt(expSize, 3);
      int moveDecAsInt = *moveDec.getRawData();

      APInt finalExp =
          exp.usub_ov(bias, overflow).usub_ov(moveDec, overflow).ashr(2);

      int leftSize = 4 * (moveDecAsInt / 4 + 1);
      int rightSize = 4 * ((sigSize - moveDecAsInt - 2) / 4 + 1);

      sig = sig.zext(leftSize + rightSize + 4)
            << (rightSize - sigSize + moveDecAsInt + 1);

      sig.setBit(sig.getBitWidth() - 1);

      SmallString<32> sigStr;
      sig.toString(sigStr, 16, false);
      std::string hexSig = sigStr.substr(1).str();
      hexSig.insert(leftSize / 4, ".");

      SmallString<32> finalExpStr;
      finalExp.toString(finalExpStr, 10, true);
      return Expr::lit(API.isNegative(), hexSig, std::string(finalExpStr),
                       sigSize, expSize);
    } else {
      const APFloat APF = CFP->getValueAPF();
      std::string str;
      raw_string_ostream ss(str);
      ss << *CFP;
      std::istringstream iss(str);
      std::string float_type;
      long long integerPart, fractionalPart, exponentPart;
      char point, sign, exponent;
      iss >> float_type;
      iss >> integerPart;
      iss >> point;
      iss >> fractionalPart;
      iss >> sign;
      iss >> exponent;
      iss >> exponentPart;

      return Expr::fn("$fp", Expr::lit(integerPart), Expr::lit(fractionalPart),
                      Expr::lit(exponentPart));
    }

  } else if (llvm::isa<ConstantPointerNull>(v))
    return Expr::id(Naming::NULL_VAL);

  else
    llvm_unreachable("Literal type not supported.");
}

const Expr *SmackRep::ptrArith(const llvm::GetElementPtrInst *I) {
  std::vector<std::pair<Value *, gep_type_iterator>> args;
  gep_type_iterator T = gep_type_begin(I);
  for (unsigned i = 1; i < I->getNumOperands(); i++, ++T)
    args.push_back({I->getOperand(i), T});
  return ptrArith(I->getPointerOperand(), args);
}

const Expr *SmackRep::ptrArith(const llvm::ConstantExpr *CE) {
  assert(CE->getOpcode() == Instruction::GetElementPtr);
  std::vector<std::pair<Value *, gep_type_iterator>> args;
  gep_type_iterator T = gep_type_begin(CE);
  for (unsigned i = 1; i < CE->getNumOperands(); i++, ++T)
    args.push_back({CE->getOperand(i), T});
  return ptrArith(CE->getOperand(0), args);
}

const Expr *SmackRep::ptrArith(
    const llvm::Value *p,
    std::vector<std::pair<llvm::Value *, llvm::gep_type_iterator>> args) {
  using namespace llvm;

  const Expr *e = expr(p);

  for (auto a : args) {

    if (StructType *st = a.second.getStructTypeOrNull()) {
      assert(a.first->getType()->isIntegerTy() &&
             a.first->getType()->getPrimitiveSizeInBits() == 32 &&
             "Illegal struct index");
      unsigned fieldNo = dyn_cast<ConstantInt>(a.first)->getZExtValue();
      e = pa(e, offset(st, fieldNo), 1);
    } else {
      Type *et = a.second.getIndexedType();
      assert(a.first->getType()->isIntegerTy() && "Illegal index");
      if (const ConstantInt *ci = dyn_cast<ConstantInt>(a.first)) {
        // First check if the result of multiplication fits in 64 bits
        const APInt &idx = ci->getValue();
        APInt size(idx.getBitWidth(), storageSize(et));
        APInt result = idx * size;
        assert(result.getMinSignedBits() <= 64 &&
               "Index value too large (or too small if negative)");
        e = pa(e, (long long)ci->getSExtValue(), storageSize(et));
      } else
        e = pa(e,
               integerToPointer(expr(a.first),
                                a.first->getType()->getIntegerBitWidth()),
               storageSize(et));
    }
  }

  return e;
}

const Expr *SmackRep::expr(const llvm::Value *v, bool isConstIntUnsigned,
                           bool isUnsignedInst) {
  using namespace llvm;

  auto B = bound.find(v);
  if (B != bound.end())
    return B->second;

  if (isa<const Constant>(v)) {
    v = v->stripPointerCastsAndAliases();
  }

  if (isa<GlobalValue>(v)) {
    return Expr::id(naming->get(*v));

  } else if (isa<UndefValue>(v)) {
    std::string name = naming->get(*v);
    auxDecls[name] = Decl::constant(name, type(v));
    return Expr::id(name);

  } else if (naming->get(*v) != "") {
    return Expr::id(naming->get(*v));

  } else if (const Constant *constant = dyn_cast<const Constant>(v)) {

    if (const ConstantExpr *CE = dyn_cast<const ConstantExpr>(constant)) {

      if (CE->getOpcode() == Instruction::GetElementPtr)
        return ptrArith(CE);

      else if (CE->isCast())
        return cast(CE);

      else if (Instruction::isBinaryOp(CE->getOpcode()))
        return bop(CE);

      else if (CE->isCompare())
        return cmp(CE);

      else if (CE->getOpcode() == Instruction::Select)
        return select(CE);

      else {
        SDEBUG(errs() << "VALUE : " << *constant << "\n");
        llvm_unreachable("Constant expression of this type not supported.");
      }

    } else if (const ConstantInt *ci = dyn_cast<const ConstantInt>(constant)) {
      return lit(ci, isConstIntUnsigned, isUnsignedInst);

    } else if (const ConstantFP *cf = dyn_cast<const ConstantFP>(constant)) {
      return lit(cf);

    } else if (auto cv = dyn_cast<const ConstantDataVector>(constant)) {
      return VectorOperations(this).constant(cv);

    } else if (auto cd = dyn_cast<const ConstantAggregateZero>(constant)) {
      if (cd->getType()->isVectorTy())
        return VectorOperations(this).constant(cd);
      std::list<const Value *> elements;
      for (unsigned i = 0; i < cd->getElementCount().getFixedValue(); i++)
        elements.push_back(cd->getElementValue(i));
      return aggregateValue(cd->getType(), elements);

    } else if (isa<ConstantStruct>(constant) || isa<ConstantArray>(constant)) {
      std::list<const Value *> elements;
      for (auto &E : constant->operands())
        elements.push_back(E.get());
      return aggregateValue(constant->getType(), elements);

    } else if (auto ca = dyn_cast<const ConstantDataArray>(constant)) {
      std::list<const Value *> elements;
      for (unsigned i = 0; i < ca->getNumElements(); i++)
        elements.push_back(ca->getElementAsConstant(i));
      return aggregateValue(ca->getType(), elements);

    } else if (constant->isNullValue())
      return Expr::id(Naming::NULL_VAL);

    else {
      SDEBUG(errs() << "VALUE : " << *constant << "\n");
      llvm_unreachable("This type of constant not supported.");
    }

  } else if (isa<InlineAsm>(v)) {
    SmackWarnings::warnApproximate("inline asm passed as argument", nullptr,
                                   nullptr);
    return pointerLit(0ULL);

  } else {
    SDEBUG(errs() << "VALUE : " << *v << "\n");
    llvm_unreachable("Value of this type not supported.");
  }
}

const Expr *SmackRep::cast(const llvm::Instruction *I) {
  return cast(I->getOpcode(), I->getOperand(0), I->getType());
}

const Expr *SmackRep::cast(const llvm::ConstantExpr *CE) {
  return cast(CE->getOpcode(), CE->getOperand(0), CE->getType());
}

const Expr *SmackRep::cast(unsigned opcode, const llvm::Value *v,
                           const llvm::Type *t) {
  std::string fn = Naming::INSTRUCTION_TABLE.at(opcode);
  if (opcode == Instruction::FPTrunc || opcode == Instruction::FPExt ||
      opcode == Instruction::SIToFP || opcode == Instruction::UIToFP) {
    if (SmackOptions::FloatEnabled) {
      return Expr::fn(opName(fn, {v->getType(), t}),
                      Expr::id(Naming::RMODE_VAR), expr(v));
    } else {
      return Expr::fn(opName(fn, {v->getType(), t}), expr(v));
    }
  } else if (opcode == Instruction::FPToSI || opcode == Instruction::FPToUI) {
    if (SmackOptions::FloatEnabled) {
      return Expr::fn(opName(fn, {v->getType(), t}), Expr::lit(RModeKind::RTZ),
                      expr(v));
    } else {
      return Expr::fn(opName(fn, {v->getType(), t}), expr(v));
    }
  }
  return Expr::fn(opName(fn, {v->getType(), t}), expr(v));
}

bool SmackRep::isBitwiseOp(llvm::Instruction *I) {
  return I->isShift() || I->isBitwiseLogicOp();
}

// x and, or or xor a constant m, as linear arithmetic over mods of x. The bits
// of x in [lo, hi), left in place, are x mod 2^hi - x mod 2^lo; mod gives a
// negative x its two's-complement bits. x & m adds this field for each run of
// ones in m; x | m is m plus the fields where m has zeros; x ^ m is m plus the
// fields where m has zeros, minus those where it has ones. Adjacent fields
// share a boundary, so the sum is collected per boundary: x & 255 is
// x mod 256, and x ^ (2^w - 1), LLVM's ~x, is (2^w - 1) - x mod 2^w.
static const Expr *constantMaskOp(unsigned opcode, const Expr *x,
                                  const APInt &m, const std::string &mod) {
  unsigned w = m.getBitWidth();
  std::map<unsigned, int> coef; // j -> coefficient of x mod 2^j
  for (unsigned lo = 0, hi; lo < w; lo = hi) {
    bool one = m[lo];
    for (hi = lo + 1; hi < w && m[hi] == one;)
      ++hi;
    int s = opcode == Instruction::And  ? (one ? 1 : 0)
            : opcode == Instruction::Or ? (one ? 0 : 1)
                                        : (one ? -1 : 1);
    coef[hi] += s;
    if (lo > 0)
      coef[lo] -= s;
  }
  llvm::Optional<const Expr *> e;
  if (opcode != Instruction::And && !m.isZero())
    e = new IntLit(llvm::toString(m, 10, false));
  for (auto it = coef.rbegin(); it != coef.rend(); ++it) {
    int c = it->second;
    if (c == 0)
      continue;
    auto modulus = APInt::getOneBitSet(w + 1, it->first);
    const Expr *t =
        Expr::fn(mod, x, new IntLit(llvm::toString(modulus, 10, false)));
    if (c == 2 || c == -2)
      t = new BinExpr(BinExpr::Times, Expr::lit(2ULL), t);
    if (!e)
      e = c > 0 ? t : new BinExpr(BinExpr::Minus, Expr::lit(0ULL), t);
    else
      e = new BinExpr(c > 0 ? BinExpr::Plus : BinExpr::Minus, *e, t);
  }
  return e.getValueOr(Expr::lit(0ULL));
}

// With --rewrite-bitwise-ops in the integer encodings, a scalar and, or or
// xor with a constant operand is a few mods of the other operand
// (constantMaskOp). Any other becomes a call to a procedure, emitted once per
// operation and width, whose body applies the prelude's exact model of the
// operation. Corral leaves a call it has not inlined unconstrained and inlines
// it only when a counterexample passes through it, so an operation costs
// nothing until it matters.
llvm::Optional<const Stmt *>
SmackRep::bitwiseCall(const llvm::BinaryOperator *BO) {
  if (!SmackOptions::RewriteBitwiseOps || SmackOptions::BitPrecise)
    return llvm::None;
  auto opcode = BO->getOpcode();
  if (opcode != Instruction::And && opcode != Instruction::Or &&
      opcode != Instruction::Xor)
    return llvm::None;
  auto T = BO->getType();
  if (!T->isIntegerTy() || T->getIntegerBitWidth() <= 1)
    return llvm::None;

  const Expr *x = expr(BO->getOperand(0), true);
  const Expr *y = expr(BO->getOperand(1), true);
  std::string r = naming->get(*BO);

  for (unsigned k = 0; k < 2; ++k)
    if (auto C = dyn_cast<ConstantInt>(BO->getOperand(k)))
      return Stmt::assign(Expr::id(r),
                          constantMaskOp(opcode, k ? x : y, C->getValue(),
                                         opName("$smod", {T})));

  std::string ty = type(T);
  std::string name = Naming::INSTRUCTION_TABLE.at(opcode) + ".proc." + ty;
  if (!auxDecls.count(name)) {
    std::stringstream s;
    s << "procedure " << name << "($x: " << ty << ", $y: " << ty
      << ") returns ($r: " << ty
      << ")\n{\n  $r := " << opName(Naming::INSTRUCTION_TABLE.at(opcode), {T})
      << "($x, $y);\n}";
    addAuxiliaryDeclaration(Decl::code(name, s.str()));
  }
  return Stmt::call(name, {x, y}, {r});
}

// The integer model of x << y, x >> y and x >>a y on w bits, written once
// over staged values. An amount k in [0, w) is exact linear arithmetic: shl
// is x * 2^k mod 2^w, lshr is (x mod 2^w) div 2^k, and ashr divides the
// signed reading of x by 2^k, since div rounds down for a positive divisor
// just as ashr does. Any other amount gives what SMT-LIB's bit-vector shifts
// give, as in the bit-vector encoding: 0, or the sign bit repeated for ashr.
// The amount is read mod 2^w, as x is: in the unwrapped encoding it can lie
// outside [0, 2^w) and still stand for its low w bits. A static amount
// selects its case while SMACK runs; a dynamic one becomes a case split in
// the generated Boogie.
static Staged shiftModel(unsigned opcode, const Staged &x, const Staged &y,
                         unsigned w, const StagedOps &O) {
  const Staged P = Staged::pow2(w), half = Staged::pow2(w - 1);
  const Staged amount = O.mod(y, P);
  auto atK = [&](unsigned k) -> Staged {
    if (opcode == Instruction::Shl)
      return O.mod(O.mul(x, Staged::pow2(k)), P);
    Staged ux = O.mod(x, P);
    if (opcode == Instruction::LShr)
      return O.div(ux, Staged::pow2(k));
    Staged sx = O.ite(
        O.gte(ux, half), [&] { return O.sub(ux, P); }, [&] { return ux; });
    return O.div(sx, Staged::pow2(k));
  };
  auto outOfRange = [&]() -> Staged {
    if (opcode != Instruction::AShr)
      return Staged::num(0);
    return O.ite(
        O.gte(O.mod(x, P), half), [] { return Staged::num(-1); },
        [] { return Staged::num(0); });
  };
  std::function<Staged(unsigned)> from = [&](unsigned k) -> Staged {
    if (k == w)
      return outOfRange();
    return O.ite(
        O.eq(amount, Staged::num(k)), [&] { return atK(k); },
        [&] { return from(k + 1); });
  };
  return from(0);
}

// With --rewrite-bitwise-ops in the integer encodings, every scalar shift
// goes through shiftModel. A constant amount folds to one case. A variable
// amount calls a procedure whose body is the whole case split, so Corral
// expands it only for a counterexample that passes through the call.
llvm::Optional<const Stmt *> SmackRep::shift(const llvm::BinaryOperator *BO) {
  if (!SmackOptions::RewriteBitwiseOps || SmackOptions::BitPrecise ||
      !BO->isShift())
    return llvm::None;
  auto T = BO->getType();
  if (!T->isIntegerTy() || T->getIntegerBitWidth() <= 1)
    return llvm::None;
  unsigned w = T->getIntegerBitWidth();
  unsigned opcode = BO->getOpcode();
  StagedOps O(opName("$smod", {T}), opName("$idiv", {T}));
  const Expr *x = expr(BO->getOperand(0), true);
  std::string r = naming->get(*BO);

  if (auto C = dyn_cast<ConstantInt>(BO->getOperand(1)))
    return Stmt::assign(
        Expr::id(r),
        shiftModel(opcode, x, Staged::unsignedOf(C->getValue()), w, O).expr());

  std::string ty = type(T);
  std::string name = Naming::INSTRUCTION_TABLE.at(opcode) + ".proc." + ty;
  if (!auxDecls.count(name)) {
    std::stringstream s;
    s << "procedure " << name << "($x: " << ty << ", $y: " << ty
      << ") returns ($r: " << ty << ")\n{\n  $r := "
      << shiftModel(opcode, Expr::id("$x"), Expr::id("$y"), w, O).expr()
      << ";\n}";
    addAuxiliaryDeclaration(Decl::code(name, s.str()));
  }
  return Stmt::call(name, {x, expr(BO->getOperand(1), true)}, {r});
}

bool SmackRep::isFpArithOp(llvm::Instruction *I) {
  return isFpArithOp(I->getOpcode());
}

bool SmackRep::isFpArithOp(unsigned opcode) {
  return opcode == Instruction::FAdd || opcode == Instruction::FSub ||
         opcode == Instruction::FMul || opcode == Instruction::FDiv;
}

const Expr *SmackRep::bop(const llvm::ConstantExpr *CE) {
  return bop(CE->getOpcode(), CE->getOperand(0), CE->getOperand(1),
             CE->getType());
}

const Expr *SmackRep::bop(const llvm::BinaryOperator *BO) {
  return bop(BO->getOpcode(), BO->getOperand(0), BO->getOperand(1),
             BO->getType(), !BO->hasNoSignedWrap());
}

const Expr *SmackRep::bop(unsigned opcode, const llvm::Value *lhs,
                          const llvm::Value *rhs, const llvm::Type *t,
                          bool isUnsigned) {
  std::string fn = Naming::INSTRUCTION_TABLE.at(opcode);
  if (isFpArithOp(opcode)) {
    if (SmackOptions::FloatEnabled) {
      return Expr::fn(opName(fn, {t}), Expr::id(Naming::RMODE_VAR), expr(lhs),
                      expr(rhs));
    } else {
      return Expr::fn(opName(fn, {t}), expr(lhs), expr(rhs));
    }
  }

  bool isUnsignedInst = false;
  if (opcode == llvm::Instruction::SDiv || opcode == llvm::Instruction::SRem) {
    isUnsigned = false;
  } else if (opcode == llvm::Instruction::UDiv ||
             opcode == llvm::Instruction::URem ||
             opcode == llvm::Instruction::Sub) {
    isUnsignedInst = true;
    isUnsigned = true;
  }

  return Expr::fn(opName(fn, {t}), expr(lhs, isUnsigned, isUnsignedInst),
                  expr(rhs, isUnsigned, isUnsignedInst));
}

const Expr *SmackRep::uop(const llvm::ConstantExpr *CE) {
  return uop(CE->getOperand(0));
}

const Expr *SmackRep::uop(const llvm::UnaryOperator *UO) {
  return uop(UO->getOperand(0));
}

const Expr *SmackRep::uop(const llvm::Value *op) {
  std::string fn = Naming::INSTRUCTION_TABLE.at(Instruction::FNeg);
  return Expr::fn(opName(fn, {op->getType()}), expr(op));
}

const Expr *SmackRep::cmp(const llvm::CmpInst *I) {
  return cmp(I->getPredicate(), I->getOperand(0), I->getOperand(1),
             I->isUnsigned());
}

const Expr *SmackRep::cmp(const llvm::ConstantExpr *CE) {
  return cmp(CE->getPredicate(), CE->getOperand(0), CE->getOperand(1),
             llvm::CmpInst::isUnsigned((CmpInst::Predicate)CE->getPredicate()));
}

const Expr *SmackRep::cmp(unsigned predicate, const llvm::Value *lhs,
                          const llvm::Value *rhs, bool isUnsigned) {
  std::string fn =
      opName(Naming::CMPINST_TABLE.at(predicate), {lhs->getType()});
  const Expr *e1 = expr(lhs, isUnsigned, true);
  const Expr *e2 = expr(rhs, isUnsigned, true);
  if (lhs->getType()->isFloatingPointTy())
    return Expr::ifThenElse(Expr::fn(fn + ".bool", e1, e2), integerLit(1ULL, 1),
                            integerLit(0ULL, 1));
  else
    return Expr::fn(fn, e1, e2);
}

const Expr *SmackRep::select(const llvm::SelectInst *I) {
  return select(I->getCondition(), I->getTrueValue(), I->getFalseValue());
}

const Expr *SmackRep::select(const llvm::ConstantExpr *CE) {
  return select(CE->getOperand(0), CE->getOperand(1), CE->getOperand(2));
}

const Expr *SmackRep::select(const llvm::Value *condVal,
                             const llvm::Value *trueVal,
                             const llvm::Value *falseVal) {
  const Expr *c = expr(condVal);
  const Expr *v1 = expr(trueVal, true, true);
  const Expr *v2 = expr(falseVal, true, true);

  assert(!condVal->getType()->isVectorTy() &&
         "Vector condition is not supported.");
  return Expr::ifThenElse(Expr::eq(c, integerLit(1LL, 1)), v1, v2);
}

bool SmackRep::isContractExpr(const llvm::Value *V) const {
  auto name = naming->get(*V);
  return isContractExpr(name);
}

bool SmackRep::isContractExpr(const std::string S) const {
  return S.find(Naming::CONTRACT_EXPR) == 0;
}

ProcDecl *SmackRep::procedure(Function *F, CallInst *CI) {
  assert(F && "Unknown function call.");
  std::string name = naming->get(*F);
  std::list<std::pair<std::string, std::string>> params, rets;
  std::list<Decl *> decls;
  std::list<Block *> blocks;

  for (auto &A : F->args())
    params.push_back({naming->get(A), type(A.getType())});

  if (!F->getReturnType()->isVoidTy())
    rets.push_back({Naming::RET_VAR, type(F->getReturnType())});

  if (name == "malloc") {
    Type *W = F->getFunctionType()->getParamType(0);
    assert(W->isIntegerTy() && "Expected integer argument.");
    unsigned width = W->getIntegerBitWidth();
    blocks.push_back(Block::block(
        "",
        {Stmt::call(Naming::MALLOC,
                    {integerToPointer(Expr::id(params.front().first), width)},
                    {Naming::RET_VAR})}));

  } else if (name == "free_") {
    blocks.push_back(Block::block(
        "", {Stmt::call(Naming::FREE, {Expr::id(params.front().first)})}));

  } else if (isContractExpr(F)) {
    for (auto m : memoryMaps())
      params.push_back(m);

  } else if (CI) {
    auto CF = CI->getCalledFunction();

    // Add the parameter from `return_value` calls
    if (CF && CF->getName().equals(Naming::RETURN_VALUE_PROC)) {
      auto T = CI->getParent()->getParent()->getReturnType();
      name = procName(F, {T});
      params.push_back({indexedName("p", {0}), type(T)});

    } else {
      FunctionType *T = F->getFunctionType();
      name = procName(F, *CI);
      for (unsigned i = T->getNumParams(); i < CI->arg_size(); i++) {
        params.push_back(
            {indexedName("p", {i}), type(CI->getOperand(i)->getType())});
      }
    }
  }

  return static_cast<ProcDecl *>(
      Decl::procedure(name, params, rets, decls, blocks));
}

std::list<ProcDecl *> SmackRep::procedure(llvm::Function *F) {
  std::list<ProcDecl *> procs;
  std::set<std::string> names;
  std::list<CallInst *> callers = findCallers(F);

  // Consider `return_value` calls as normal `value` calls
  if (F->hasName() && F->getName().equals(Naming::VALUE_PROC)) {
    auto more =
        findCallers(F->getParent()->getFunction(Naming::RETURN_VALUE_PROC));
    callers.insert(callers.end(), more.begin(), more.end());
  }

  if (callers.empty() || !F->isVarArg())
    procs.push_back(procedure(F, NULL));

  else
    for (auto CI : callers) {
      auto D = procedure(F, CI);
      if (!names.count(D->getName())) {
        names.insert(D->getName());
        procs.push_back(D);
      }
    }

  return procs;
}

const Expr *SmackRep::arg(llvm::Function *f, unsigned pos, llvm::Value *v) {
  return expr(v);
}

const Stmt *SmackRep::call(llvm::Function *f, const llvm::User &ci) {
  using namespace llvm;

  assert(f && "Call encountered unresolved function.");

  std::string name = naming->get(*f);
  std::list<const Expr *> args;
  std::list<std::string> rets;

  unsigned num_arg_operands = ci.getNumOperands();
  if (isa<CallInst>(ci))
    num_arg_operands -= 1;
  else if (isa<InvokeInst>(ci))
    num_arg_operands -= 3;

  for (unsigned i = 0; i < num_arg_operands; i++)
    args.push_back(arg(f, i, ci.getOperand(i)));

  if (!ci.getType()->isVoidTy())
    rets.push_back(naming->get(ci));

  return Stmt::call(procName(f, ci), args, rets);
}

// we use C-style format characters
// (https://docs.python.org/2.7/library/struct.html#format-characters)
// e.g., @f means the variable is a float
// while @h means the variable is a short
// absence of a format character means use the promoted type as is
std::string SmackRep::code(llvm::CallInst &ci) {

  llvm::Function *f = ci.getCalledFunction();
  assert(f && "Inline code embedded in unresolved function.");

  std::string fmt = getString(ci.getOperand(0));
  assert(!fmt.empty() && "inline code: missing format std::string.");

  std::string s = fmt;
  for (unsigned i = 1; i < ci.getNumOperands() - 1; i++) {
    Value *argV = ci.getOperand(i);
    std::string::size_type idx = s.find('@');
    assert(idx != std::string::npos && "inline code: too many arguments.");

    llvm::Type *targetType = argV->getType();
    bool isCast = false;
    if (idx + 1 < s.length()) {
      switch (s[idx + 1]) {
      case 'c':
      case 'b':
      case 'B':
        targetType = Type::getInt8Ty(argV->getContext());
        isCast = true;
        break;
      case 'f':
        targetType = Type::getFloatTy(argV->getContext());
        isCast = true;
        break;
      case 'h':
      case 'H':
        targetType = Type::getInt16Ty(argV->getContext());
        isCast = true;
        break;
      case 'i':
      case 'I':
        targetType = Type::getInt32Ty(argV->getContext());
        isCast = true;
        break;
      default:
        break;
      }
    }
    if (argV->getType() != targetType) {
      assert(isa<CastInst>(argV) && "Expected a cast expression.");
      CastInst *c = llvm::cast<CastInst>(argV);
      argV = c->getOperand(0);
      assert(argV->getType() == targetType &&
             "Argument type does not match specified type.");
    }

    std::ostringstream ss;
    arg(f, i, argV)->print(ss);
    s = s.replace(idx, (isCast ? 2 : 1), ss.str());
  }
  return s;
}

void SmackRep::addBplGlobal(std::string name) { bplGlobals.push_back(name); }

// Dealing with bitcasts between integers and floating-points
// by adding appropriate assume statements constraining cast inverses
const Stmt *SmackRep::inverseFPCastAssume(const Value *src,
                                          const Type *destType) {
  if (!(SmackOptions::BitPrecise && SmackOptions::FloatEnabled)) {
    return nullptr;
  }
  const Type *srcType = src->getType();
  if (!(srcType->isFloatingPointTy() && destType->isIntegerTy())) {
    return nullptr;
  }
  std::string fn = Naming::INSTRUCTION_TABLE.at(Instruction::BitCast);
  const Expr *srcExpr = expr(src);
  const Expr *castFPToInt =
      Expr::fn(opName(fn, {src->getType(), destType}), srcExpr);
  const Expr *castIntToFP =
      Expr::fn(opName(fn, {destType, src->getType()}), castFPToInt);
  return Stmt::assume(Expr::eq(castIntToFP, srcExpr));
}

const Stmt *SmackRep::inverseFPCastAssume(const StoreInst *si) {
  const Value *P = si->getPointerOperand();
  const Type *T = si->getValueOperand()->getType();
  unsigned R = regions->idx(P);
  if (!T->isFloatingPointTy() || !regions->get(R).bytewiseAccess() ||
      regions->get(R).isSingleton()) {
    return nullptr;
  }
  return inverseFPCastAssume(
      si->getValueOperand(),
      Type::getIntNTy(T->getContext(), T->getPrimitiveSizeInBits()));
}

unsigned SmackRep::numElements(const llvm::Constant *v) {
  using namespace llvm;
  if (const ArrayType *at = dyn_cast<const ArrayType>(v->getType()))
    return at->getNumElements();
  else
    return 1;
}

void SmackRep::addInitFunc(const llvm::Function *f) {
  assert(f->getReturnType()->isVoidTy() &&
         "Init functions cannot return a value");
  assert(f->arg_empty() && "Init functions cannot take parameters");
  initFuncs.push_back(naming->get(*f));
}

Decl *SmackRep::getInitFuncs() {
  ProcDecl *proc = (ProcDecl *)Decl::procedure(Naming::INITIALIZE_PROC);
  Block *b = Block::block();
  for (auto name : initFuncs)
    b->addStmt(Stmt::call(name));
  b->addStmt(Stmt::return_());
  proc->getBlocks().push_back(b);
  return proc;
}

void SmackRep::addAllocSizeAttr(const llvm::GlobalVariable *G,
                                std::list<const Attr *> &ax) {
  if (G->getValueType()->isSized()) {
    auto allocSize = targetData->getTypeAllocSize(G->getValueType());
    ax.push_back(Attr::attr("allocSize", allocSize));
  }
}

std::list<Decl *> SmackRep::globalDecl(const llvm::GlobalValue *v,
                                       bool allocate) {
  using namespace llvm;
  std::list<Decl *> decls;
  std::list<const Attr *> ax;
  std::string name = naming->get(*v);

  if (isCodeString(v))
    return decls;

  unsigned size = 0;
  bool external = false;
  // Whether `size` is this object's real size. It is not for an external
  // declaration, whose definition we cannot see, nor for an unsized type;
  // both fall back to a placeholder below. An object whose type is sized but
  // empty -- a zero-length array, an empty struct -- has a real size of zero,
  // which has to be told apart from those two cases.
  bool sizeKnown = false;

  if (v->isThreadLocal())
    ax.push_back(Attr::attr("treadLocal"));

  if (const GlobalVariable *g = dyn_cast<const GlobalVariable>(v)) {
    addAllocSizeAttr(g, ax);
    if (g->hasInitializer()) {
      const Constant *init = g->getInitializer();
      unsigned numElems = numElements(init);

      // NOTE: all global variables have pointer type in LLVM
      if (const PointerType *t = dyn_cast<const PointerType>(g->getType())) {

        // in case we can determine the size of the element type ...
        if (t->getPointerElementType()->isSized()) {
          size = storageSize(t->getPointerElementType());
          sizeKnown = true;
        }

        // otherwise (e.g. for function declarations), use a default size
        else
          size = 1024;

      } else {
        size = storageSize(g->getType());
        sizeKnown = true;
      }

      if (!g->hasName() || !STRING_CONSTANT.match(g->getName().str())) {
        if (numElems > 1)
          ax.push_back(Attr::attr("count", numElems));
      }

    } else {
      external = true;
    }
  }

  decls.push_back(Decl::constant(name, Naming::PTR_TYPE, ax, false));

  // Reserving address space and recording the object's size are two different
  // jobs, and they part company for an object with no bytes: it still needs an
  // address of its own, distinct from every other object, but every access to
  // it is out of bounds. Give it the type's alignment to sit in and record its
  // size as it is.
  unsigned reserved =
      size ? size : targetData->getPrefTypeAlignment(v->getType());

  // Add padding between globals to be able to check memory overflows/underflows
  const unsigned globalsPadding = 1024;
  if (external) {
    decls.push_back(Decl::axiom(Expr::eq(
        Expr::id(name), Expr::fn("$add.ref", Expr::id(Naming::GLOBALS_BOTTOM),
                                 pointerLit(externsOffset -= reserved)))));
  } else {
    decls.push_back(Decl::axiom(
        Expr::eq(Expr::id(name),
                 pointerLit(globalsOffset -= (reserved + globalsPadding)))));
  }

  if (!llvm::isa<Function>(v) && allocate)
    globalAllocations[v] = sizeKnown ? size : reserved;

  return decls;
}

const Expr *SmackRep::declareIsExternal(const Expr *e) {
  return Expr::fn(Naming::EXTERNAL_ADDR, e);
}

// The read-over-copy encoding (--memory-intrinsic-summaries) is only used with
// integer pointers. Under --pointer-encoding=bit-vector the
// single read axiom is a worse problem for Z3's bit-vector solver than the
// three guarded implications: through Corral (Boogie 3.5.7, Z3 5.0.0) one
// 32-byte memcpy between distinct regions whose destination is read a few
// times afterwards (phase-2 t07_distinct) ran 94,130 smack.copy.read instances
// at generation 0 with 324,940 conflicts and was killed at 300 s, where the
// quantified axioms verify it in ~25 s, and an 8-byte struct copy
// (test/c/bits/pack_struct.c) costs 2.6x the rlimit. The instance counts are
// tiny in the second case, so it is the bit-vector reasoning around the
// instantiated `ite` body, not instantiation volume, that hurts. With
// bit-vector pointers a request for read-over-copy therefore degrades to the
// quantified axioms with the explicit post-state trigger: over 44 bit-vector
// programs with an intrinsic that form had no verdict regression, no new
// timeout, no wall regression above 2x and no more instances than the
// untriggered axioms on 42 of them, and turned two of their timeouts into
// verdicts. The wrapped integer encoding keeps integer pointers and keeps the
// read-over-copy form.
static bool readOverCopy() {
  return SmackOptions::MemoryIntrinsicSummaries &&
         !SmackOptions::BitPrecisePointers;
}

// Whether the quantified axioms carry the explicit {M.ret[x]} trigger: always
// under --memory-intrinsic-triggers, and whenever read-over-copy was requested
// but bit-vector pointers rule it out.
static bool intrinsicTrigger() {
  return SmackOptions::MemoryIntrinsicTriggers ||
         (SmackOptions::MemoryIntrinsicSummaries &&
          SmackOptions::BitPrecisePointers);
}

// Attribute prefix shared by the quantified memory-intrinsic axioms: a stable
// qid, and under --memory-intrinsic-triggers an explicit trigger on the
// post-state map. Without a trigger Z3 infers its own, and for the two frame
// axioms (whose body is `M.ret[x] == M.dst[x]`) it infers *two* patterns -- one
// per incarnation -- so every intrinsic bridges the pre- and post-state maps in
// both directions. On a region that DSA collapsed to a single map that back
// edge re-creates shifted indices on the newest incarnation and the
// instantiation set doubles per intrinsic in the chain. Pinning the trigger to
// the post-state map cuts the back edge; it cannot affect soundness, only which
// obligations remain provable.
static std::string intrinsicQuant(const std::string &qid) {
  std::string attrs = "{:qid \"" + qid + "\"} ";
  if (intrinsicTrigger())
    attrs += "{M.ret[x]} ";
  return attrs;
}

// Under --memory-intrinsic-summaries the intrinsic's result is a first-class
// map-valued function of its arguments, `fn(params)`, defined by ONE read axiom
// whose only trigger is a read of the result: `fn(params)[x]`. A read of the
// post-state is then expanded on demand into a read of the pre-state map(s),
// and an instance can only create reads on strictly earlier maps, so there is
// no back edge from the pre-state map and no matching loop. Pointwise this is
// exactly the conjunction of the three quantified axioms above for every len
// (the ite else-branch covers everything outside [dst, dst+len), including
// len <= 0 and wrapped bit-vector ranges, where the frame axioms overlap and
// agree). Emitted once per element type, keyed by the function's name.
//
// The axiom carries {:weight 0}. z3 (5.0.0, smt/qi_queue.cpp) prices every
// E-matching instance at cost = weight + generation, where generation is the
// largest generation of the terms bound by the trigger, and stamps every term
// the instance creates with generation = cost (get_new_gen; weight 0 keeps the
// bindings' generation, with the sole exception 0 -> 1). Instances with cost
// above smt.qi.lazy_threshold (20) are never asserted, and the query comes back
// `unknown`, which Boogie reports as a failed assertion. A chain of k intrinsic
// calls expands a read of the last result through k nested applications: with
// the default weight 1 the k-th expansion costs k + 1, so a copy chain deeper
// than 20 turns into a spurious error; with weight 0 every expansion stays at
// generation 1 and cost 1, independent of the depth of the chain.
//
// Weight 0 removes z3's generation brake, so this relies on the axiom being
// incapable of a matching loop, which holds for these reasons:
//   * the sole pattern is a read of the result, `fn(params)[x]`; the axiom is
//     never triggered by a read of an argument map;
//   * an instance creates reads only on the argument maps D/S, which are proper
//     subterms of the trigger and earlier incarnations of the memory under
//     Boogie's passification; the map position strictly decreases along every
//     chain of instances, so the closure of any seed read is finite (bounded by
//     the number of intrinsic calls between the seed and the ground store);
//   * no other SMACK-generated formula creates a read of an application from a
//     read of an argument map (the remaining quantifiers mention no memory
//     map, and z3's array axioms create reads only on store terms), so the
//     upward edge from argument map to result cannot be produced by anything
//     SMACK emits. The only way to close the cycle is an asserted equality
//     between an application and its own argument (`M1 == fn(M0,..)` and
//     `M1 == M0`), which SMACK never emits.
// Adding a trigger on an argument map (`{D[x]}`, `{S[y]}`), or asserting such
// an equality, invalidates this argument and would make the weight-0 axiom
// loop without bound; if that ever becomes necessary the default weight must
// be restored.
void SmackRep::intrinsicSummary(const std::string &fn, const std::string &type,
                                const std::string &params,
                                const std::string &qid,
                                const std::string &value) {
  if (auxDecls.count(fn))
    return;
  std::string names = params;
  for (size_t i = names.find(':'); i != std::string::npos;
       i = names.find(':')) {
    size_t e = names.find(',', i);
    names.erase(i, e == std::string::npos ? std::string::npos : e - i);
  }
  std::string app = fn + "(" + names + ")";
  std::stringstream s;
  s << "function " << fn << "(" << params << ") : [ref] " << type << ";\n"
    << "axiom (forall " << params << ", x: ref :: {:qid \"" << qid
    << "\"} {:weight 0} {" << app << "[x]} " << app << "[x] == (if "
    << "$sle.ref.bool(dst,x) && $slt.ref.bool(x,$add.ref(dst,len)) then "
    << value << " else D[x]));\n";
  auxDecls[fn] = Decl::code(fn, s.str());
}

// The map after a memcpy or memset is `map`: under --memory-intrinsic-summaries
// a function of the map before, and under --summarize-loops, where a loop that
// copies or fills a block becomes one, a lambda. `facts` are the addresses
// that the block gives to the search assumptions (see scanAt).
static void blockWrite(std::stringstream &s, const std::string &map,
                       const std::vector<std::string> &facts) {
  if (SmackOptions::MemoryModelImpls) {
    s << "\n{\n  M.ret := " << map << ";\n";
    for (auto &f : facts)
      s << "  assume " << f << ";\n";
    s << "}\n";
  } else {
    s << ";\nensures M.ret == " << map << ";\n";
    for (auto &f : facts)
      s << "ensures " << f << ";\n";
  }
}

// Offsets inside the scalar-expanded intrinsics must be pointer literals
// (`3bv64` under --pointer-encoding=bit-vector, `3` otherwise); a bare integer
// fails Boogie's type check as soon as pointers are bit-vectors.
std::string SmackRep::ptrOffset(unsigned offset) {
  std::stringstream t;
  pointerLit(offset)->print(t);
  return t.str();
}

Decl *SmackRep::memcpyProc(std::string type, unsigned length) {
  std::stringstream s;

  std::string name = Naming::MEMCPY + "." + type;
  bool no_quantifiers = length <= SmackOptions::MemoryIntrinsicThreshold;

  if (no_quantifiers)
    name = name + "." + std::to_string(length);
  else
    SmackWarnings::warnInfo(
        "warning: memory intrinsic length exceeds threshold (" +
        std::to_string(SmackOptions::MemoryIntrinsicThreshold) +
        "adding quantifiers.");

  s << "procedure " << name << "("
    << "M.dst: [ref] " << type << ", "
    << "M.src: [ref] " << type << ", "
    << "dst: ref, "
    << "src: ref, "
    << "len: ref, "
    << "isvolatile: bool"
    << ") returns ("
    << "M.ret: [ref] " << type << ")";

  if (no_quantifiers) {
    s << "\n"
      << "{"
      << "\n";
    s << "  M.ret := M.dst;"
      << "\n";
    for (unsigned offset = 0; offset < length; ++offset)
      s << "  M.ret[$add.ref(dst," << ptrOffset(offset) << ")] := "
        << "M.src[$add.ref(src," << ptrOffset(offset) << ")];"
        << "\n";
    s << "}"
      << "\n";

  } else if (readOverCopy() || SmackOptions::summarizeLoops()) {
    std::string map = "(lambda x: ref :: if $sle.ref.bool(dst,x) && "
                      "$slt.ref.bool(x,$add.ref(dst,len)) then "
                      "M.src[$add.ref($sub.ref(src,dst),x)] else M.dst[x])";
    if (readOverCopy()) {
      std::string fn = Naming::MEMCPY + ".copy." + type;
      intrinsicSummary(fn, type,
                       "D: [ref] " + type + ", S: [ref] " + type +
                           ", dst: ref, src: ref, len: ref",
                       "smack.copy.read", "S[$add.ref($sub.ref(src,dst),x)]");
      map = fn + "(M.dst, M.src, dst, src, len)";
    }
    // For the search loops of --summarize-loops (see scanAt): the two ends of
    // the block, and the addresses that match those given inside the source.
    const std::string at = Naming::SCAN_AT;
    std::vector<std::string> facts;
    if (!searched.empty())
      facts = {at + "(dst) && " + at + "($add.ref(dst,len))",
               "(forall x: ref :: {" + at +
                   "(x)} $sle.ref.bool(src,x) && "
                   "$slt.ref.bool(x,$add.ref(src,len)) ==> " +
                   at + "($add.ref($sub.ref(dst,src),x)))"};
    blockWrite(s, map, facts);

  } else if (SmackOptions::MemoryModelImpls) {
    s << "\n"
      << "{"
      << "\n";
    s << "  assume (forall x: ref :: " << intrinsicQuant("smack.memcpy.write")
      << "$sle.ref.bool(dst,x) && $slt.ref.bool(x,$add.ref(dst,len)) ==> "
      << "M.ret[x] == M.src[$add.ref($sub.ref(src,dst),x)]"
      << ");"
      << "\n";
    s << "  assume (forall x: ref :: "
      << intrinsicQuant("smack.memcpy.frame.low")
      << "$slt.ref.bool(x,dst) ==> M.ret[x] == M.dst[x]"
      << ");"
      << "\n";
    s << "  assume (forall x: ref :: "
      << intrinsicQuant("smack.memcpy.frame.high")
      << "$sle.ref.bool($add.ref(dst,len),x) ==> M.ret[x] == M.dst[x]"
      << ");"
      << "\n";
    s << "}"
      << "\n";

  } else {
    s << ";"
      << "\n";
    s << "ensures (forall x: ref :: " << intrinsicQuant("smack.memcpy.write")
      << "$sle.ref.bool(dst,x) && $slt.ref.bool(x,$add.ref(dst,len)) ==> "
      << "M.ret[x] == M.src[$add.ref($sub.ref(src,dst),x)]"
      << ");"
      << "\n";
    s << "ensures (forall x: ref :: "
      << intrinsicQuant("smack.memcpy.frame.low")
      << "$slt.ref.bool(x,dst) ==> M.ret[x] == M.dst[x]"
      << ");"
      << "\n";
    s << "ensures (forall x: ref :: "
      << intrinsicQuant("smack.memcpy.frame.high")
      << "$sle.ref.bool($add.ref(dst,len),x) ==> M.ret[x] == M.dst[x]"
      << ");"
      << "\n";
  }
  return Decl::code(name, s.str());
}

Decl *SmackRep::memsetProc(std::string type, unsigned length) {
  std::stringstream s;

  std::string name = Naming::MEMSET + "." + type;
  bool no_quantifiers = length <= SmackOptions::MemoryIntrinsicThreshold;

  if (no_quantifiers)
    name = name + "." + std::to_string(length);
  else
    SmackWarnings::warnInfo(
        "warning: memory intrinsic length exceeds threshold (" +
        std::to_string(SmackOptions::MemoryIntrinsicThreshold) +
        "adding quantifiers.");

  s << "procedure " << name << "("
    << "M: [ref] " << type << ", "
    << "dst: ref, "
    << "val: " << intType(8) << ", "
    << "len: ref, "
    << "isvolatile: bool"
    << ") returns ("
    << "M.ret: [ref] " << type << ")";

  if (no_quantifiers) {
    s << "\n"
      << "{"
      << "\n";
    s << "M.ret := M;"
      << "\n";
    for (unsigned offset = 0; offset < length; ++offset)
      s << "  M.ret[$add.ref(dst," << ptrOffset(offset) << ")] := val;"
        << "\n";
    s << "}"
      << "\n";

  } else if (readOverCopy() || SmackOptions::summarizeLoops()) {
    std::string map = "(lambda x: ref :: if $sle.ref.bool(dst,x) && "
                      "$slt.ref.bool(x,$add.ref(dst,len)) then val else M[x])";
    if (readOverCopy()) {
      std::string fn = Naming::MEMSET + ".set." + type;
      intrinsicSummary(fn, type,
                       "D: [ref] " + type + ", dst: ref, val: " + intType(8) +
                           ", len: ref",
                       "smack.set.read", "val");
      map = fn + "(M, dst, val, len)";
    }
    const std::string at = Naming::SCAN_AT;
    std::vector<std::string> facts;
    if (!searched.empty())
      facts = {at + "(dst) && " + at + "($add.ref(dst,len))"};
    blockWrite(s, map, facts);

  } else if (SmackOptions::MemoryModelImpls) {
    s << "\n"
      << "{"
      << "\n";
    s << "  assume (forall x: ref :: " << intrinsicQuant("smack.memset.write")
      << "$sle.ref.bool(dst,x) && $slt.ref.bool(x,$add.ref(dst,len)) ==> "
      << "M.ret[x] == val"
      << ");"
      << "\n";
    s << "  assume (forall x: ref :: "
      << intrinsicQuant("smack.memset.frame.low")
      << "$slt.ref.bool(x,dst) ==> M.ret[x] == M[x]"
      << ");"
      << "\n";
    s << "  assume (forall x: ref :: "
      << intrinsicQuant("smack.memset.frame.high")
      << "$sle.ref.bool($add.ref(dst,len),x) ==> M.ret[x] == M[x]"
      << ");"
      << "\n";
    s << "}"
      << "\n";

  } else {
    s << ";"
      << "\n";
    s << "ensures (forall x: ref :: " << intrinsicQuant("smack.memset.write")
      << "$sle.ref.bool(dst,x) && $slt.ref.bool(x,$add.ref(dst,len)) ==> "
      << "M.ret[x] == val"
      << ");"
      << "\n";
    s << "ensures (forall x: ref :: "
      << intrinsicQuant("smack.memset.frame.low")
      << "$slt.ref.bool(x,dst) ==> M.ret[x] == M[x]"
      << ");"
      << "\n";
    s << "ensures (forall x: ref :: "
      << intrinsicQuant("smack.memset.frame.high")
      << "$sle.ref.bool($add.ref(dst,len),x) ==> M.ret[x] == M[x]"
      << ");"
      << "\n";
  }
  return Decl::code(name, s.str());
}

} // namespace smack
