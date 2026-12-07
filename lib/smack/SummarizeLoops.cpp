//
// This file is distributed under the MIT License. See LICENSE for details.
//

#include "smack/SummarizeLoops.h"
#include "smack/Debug.h"
#include "smack/Naming.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/Triple.h"
#include "llvm/Analysis/AliasAnalysis.h"
#include "llvm/Analysis/AssumptionCache.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/Analysis/ScalarEvolutionExpressions.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/Local.h"
#include "llvm/Transforms/Utils/LoopSimplify.h"
#include "llvm/Transforms/Utils/LoopUtils.h"
#include "llvm/Transforms/Utils/ScalarEvolutionExpander.h"
#include "llvm/Transforms/Utils/ValueMapper.h"

#include <algorithm>
#include <vector>

#define DEBUG_TYPE "smack-summarize-loops"

namespace smack {

using namespace llvm;

namespace {

// One way out of a loop: block `From` leaves to `To` when `Cond` is `OnTrue`.
struct Exit {
  BasicBlock *From, *To;
  Value *Cond;
  bool OnTrue;
  unsigned At;       // position of `From` on the loop's path
  const SCEV *Count; // how many iterations finish before this exit leaves;
                     // null if LLVM cannot tell
};

typedef ValueToValueMapTy Values;

class Summary {
  Loop *L;
  ScalarEvolution &SE;
  Function &F;
  const DataLayout &DL;
  SCEVExpander Exp;
  Instruction *End = nullptr; // end of the preheader; new code goes before it
  IntegerType *Idx;           // type of iteration numbers
  std::vector<BasicBlock *> Path;
  std::vector<Exit> Exits;
  StoreInst *Store = nullptr;
  std::vector<LoadInst *> Loads;

  bool path();
  bool body();
  bool update();
  bool search();
  void tidy();

  const SCEVAddRecExpr *walk(Value *P, uint64_t &Stride);
  const SCEV *times(const Exit &E, bool Plus);
  void iteration(Value *Index, unsigned Last, Values &VM);
  BasicBlock *leave(const Exit &E, Values &VM);

  Value *expand(const SCEV *S, Type *T) { return Exp.expandCodeFor(S, T, End); }
  static Value *at(Value *V, Values &VM) {
    auto I = VM.find(V);
    return I == VM.end() ? V : &*I->second;
  }

public:
  bool KeepsLoop = false;

  Summary(Loop *L, ScalarEvolution &SE)
      : L(L), SE(SE), F(*L->getHeader()->getParent()),
        DL(F.getParent()->getDataLayout()), Exp(SE, DL, "summary"),
        Idx(DL.getIntPtrType(F.getContext())) {}

  bool run() {
    if (!path() || !body() || !(Store ? update() : search()))
      return false;
    tidy();
    return true;
  }
};

// The loop's blocks must form one path from the header to the latch: every
// block goes on to the next one and may also leave the loop.
bool Summary::path() {
  if (!L->isInnermost() || !L->isLoopSimplifyForm())
    return false;
  End = L->getLoopPreheader()->getTerminator();
  for (BasicBlock *B = L->getHeader();;) {
    auto *Br = dyn_cast<BranchInst>(B->getTerminator());
    if (!Br)
      return false;
    BasicBlock *Next = nullptr, *Out = nullptr;
    unsigned Inside = 0;
    for (BasicBlock *S : Br->successors())
      if (L->contains(S)) {
        Next = S;
        ++Inside;
      } else
        Out = S;
    if (Inside != 1)
      return false;
    if (Out)
      Exits.push_back({B, Out, Br->getCondition(), Br->getSuccessor(0) == Out,
                       (unsigned)Path.size(), nullptr});
    Path.push_back(B);
    if (B == L->getLoopLatch())
      break;
    if (Next == L->getHeader() || Path.size() >= L->getNumBlocks())
      return false;
    B = Next;
  }
  return Path.size() == L->getNumBlocks() && !Exits.empty();
}

// The loop may hold one store, loads, and arithmetic. Each value that it
// carries from one iteration to the next must advance by a fixed step.
bool Summary::body() {
  for (BasicBlock *B : Path)
    for (Instruction &I : *B) {
      if (I.isTerminator() || isa<DbgInfoIntrinsic>(I))
        continue;
      if (isa<PHINode>(I)) {
        auto *AR = B == L->getHeader() && SE.isSCEVable(I.getType())
                       ? dyn_cast<SCEVAddRecExpr>(SE.getSCEV(&I))
                       : nullptr;
        if (!AR || AR->getLoop() != L || !AR->isAffine() ||
            !isSafeToExpand(AR, SE))
          return false;
      } else if (auto *S = dyn_cast<StoreInst>(&I)) {
        if (Store || !S->isSimple())
          return false;
        Store = S;
      } else if (auto *Ld = dyn_cast<LoadInst>(&I)) {
        if (!Ld->isSimple() || Ld->getType()->isVectorTy())
          return false;
        Loads.push_back(Ld);
      } else if (I.getType()->isVectorTy() ||
                 !(isa<BinaryOperator>(I) || isa<CastInst>(I) ||
                   isa<CmpInst>(I) || isa<GetElementPtrInst>(I) ||
                   isa<SelectInst>(I)))
        return false;
    }
  for (Exit &E : Exits) {
    const SCEV *C = SE.getExitCount(L, E.From);
    if (!isa<SCEVCouldNotCompute>(C) && isSafeToExpand(C, SE))
      E.Count = C;
  }
  return true;
}

// The address of an access that moves up by `Stride` bytes per iteration.
const SCEVAddRecExpr *Summary::walk(Value *P, uint64_t &Stride) {
  auto *AR = dyn_cast<SCEVAddRecExpr>(SE.getSCEV(P));
  if (!AR || AR->getLoop() != L || !AR->isAffine() ||
      !isSafeToExpand(AR->getStart(), SE))
    return nullptr;
  auto *Step = dyn_cast<SCEVConstant>(AR->getStepRecurrence(SE));
  if (!Step || !Step->getAPInt().isStrictlyPositive())
    return nullptr;
  Stride = Step->getAPInt().getZExtValue();
  return AR;
}

// The number of iterations that finish before `E` leaves, plus one on request.
const SCEV *Summary::times(const Exit &E, bool Plus) {
  const SCEV *N = SE.getTruncateOrZeroExtend(E.Count, Idx);
  return Plus ? SE.getAddExpr(N, SE.getOne(Idx)) : N;
}

// Emits what iteration number `Index` computes in the first `Last` + 1 blocks
// of the path, except the store. `VM` maps the loop's values to the new ones.
void Summary::iteration(Value *Index, unsigned Last, Values &VM) {
  const SCEV *N = SE.getSCEV(Index);
  for (PHINode &P : L->getHeader()->phis()) {
    auto *AR = cast<SCEVAddRecExpr>(SE.getSCEV(&P));
    const SCEV *I =
        SE.getTruncateOrZeroExtend(N, SE.getEffectiveSCEVType(P.getType()));
    VM[&P] = expand(AR->evaluateAtIteration(I, SE), P.getType());
  }
  for (unsigned B = 0; B <= Last; ++B)
    for (Instruction &I : *Path[B]) {
      if (isa<PHINode>(I) || I.isTerminator() || isa<DbgInfoIntrinsic>(I) ||
          &I == Store)
        continue;
      Instruction *C = I.clone();
      // The iteration number may lie outside the loop's range.
      C->dropPoisonGeneratingFlags();
      C->insertBefore(End);
      RemapInstruction(C, VM, RF_NoModuleLevelChanges | RF_IgnoreMissingLocals);
      VM[&I] = C;
    }
}

// A new block that enters `E.To` with the values that iteration `VM` gives
// the loop's results.
BasicBlock *Summary::leave(const Exit &E, Values &VM) {
  BasicBlock *B = BasicBlock::Create(F.getContext(), "summary", &F, E.To);
  BranchInst::Create(E.To, B)->setDebugLoc(End->getDebugLoc());
  for (PHINode &P : E.To->phis())
    P.addIncoming(at(P.getIncomingValueForBlock(E.From), VM), B);
  return B;
}

// A loop that stores to consecutive elements: either one byte value or zero
// (memset), or the elements that it loads from another block (memcpy).
bool Summary::update() {
  if (Exits.size() != 1 || !Exits[0].Count)
    return false;
  const Exit &E = Exits[0];
  Value *V = Store->getValueOperand();
  Type *T = V->getType();
  if (T->isVectorTy() || T->isAggregateType())
    return false;
  uint64_t Size = DL.getTypeStoreSize(T), Stride;
  const SCEVAddRecExpr *To = walk(Store->getPointerOperand(), Stride);
  if (!To || Stride != Size || Size != DL.getTypeAllocSize(T))
    return false;

  auto *Ld = dyn_cast<LoadInst>(V);
  const SCEVAddRecExpr *From = nullptr;
  const SCEV *Byte = nullptr;
  if (Ld && L->contains(Ld)) {
    From = walk(Ld->getPointerOperand(), Stride);
    if (Loads.size() != 1 || !From || Stride != Size)
      return false;
  } else {
    bool Zero = isa<Constant>(V) && cast<Constant>(V)->isNullValue();
    if (!Loads.empty() || !(Zero || T->isIntegerTy(8)))
      return false;
    if (!Zero) {
      Byte = SE.getSCEV(V);
      if (!SE.isLoopInvariant(Byte, L) || !isSafeToExpand(Byte, SE))
        return false;
    }
  }

  // The store runs once more than the exit count when it comes before the
  // exit's test.
  unsigned At =
      std::find(Path.begin(), Path.end(), Store->getParent()) - Path.begin();
  LLVMContext &C = F.getContext();
  Type *I8P = Type::getInt8PtrTy(C);
  Value *Len = expand(
      SE.getMulExpr(times(E, At <= E.At), SE.getConstant(Idx, Size)), Idx);
  Value *Dst = expand(To->getStart(), I8P);
  Value *Src = From ? expand(From->getStart(), I8P) : nullptr;
  Value *Val = Byte ? expand(Byte, T) : ConstantInt::get(Type::getInt8Ty(C), 0);
  Values Last;
  iteration(expand(times(E, false), Idx), E.At, Last);
  BasicBlock *Out = leave(E, Last);

  IRBuilder<> B(Out->getTerminator());
  if (From)
    B.CreateMemCpy(Dst, MaybeAlign(1), Src, MaybeAlign(1), Len);
  else
    B.CreateMemSet(Dst, Val, Len, MaybeAlign(1));

  // A forward copy reads elements that it has already written when the source
  // starts below the destination and reaches into it. The loop stays for that
  // case, unless the two blocks are different objects.
  BranchInst *Br;
  const Value *DO = From ? getUnderlyingObject(Dst) : nullptr;
  const Value *SO = From ? getUnderlyingObject(Src) : nullptr;
  if (From && !(DO != SO && isIdentifiedObject(DO) && isIdentifiedObject(SO))) {
    IRBuilder<> P(End);
    Value *Reaches =
        P.CreateICmpULT(Dst, P.CreateGEP(Type::getInt8Ty(C), Src, Len));
    Value *Unsafe =
        P.CreateSelect(P.CreateICmpULT(Src, Dst), Reaches, P.getFalse());
    Br = BranchInst::Create(L->getHeader(), Out, Unsafe);
    KeepsLoop = true;
  } else
    Br = BranchInst::Create(Out);
  ReplaceInstWithInst(End, Br);
  return true;
}

// A loop that only reads memory and leaves early when it finds something:
// besides at most one exit that LLVM can count, exits that it cannot.
//
//   w = any iteration number
//   found = w is in range and iteration w leaves early
//   assume: no iteration before (found ? w : the range's end) leaves early
//   if (found) leave as iteration w does, else leave by the counted exit
//
// A search without a counted exit only ends by finding.
bool Summary::search() {
  const Exit *Counted = nullptr;
  std::vector<const Exit *> Early;
  for (const Exit &E : Exits)
    if (!E.Count)
      Early.push_back(&E);
    else if (Counted)
      return false;
    else
      Counted = &E;
  if (Early.empty())
    return false;
  // The early exits are tested all before or all after the counted one.
  bool Before = Counted && Early.back()->At < Counted->At;
  if (Counted && !Before && Early.front()->At < Counted->At)
    return false;
  // SMACK's integer encoding does not model these precisely.
  for (BasicBlock *B : Path)
    for (Instruction &I : *B)
      if (I.isShift() || I.isBitwiseLogicOp())
        return false;
  // The assumption's quantifier binds the address that a load reads. There
  // is one assumption for each block of memory that the loop walks through,
  // so that a read or a write of any of them brings it up in the solver.
  struct Walk {
    LoadInst *Read;
    const SCEVAddRecExpr *Addr;
    uint64_t Stride;
  };
  std::vector<Walk> Walks;
  for (LoadInst *Ld : Loads) {
    uint64_t Stride;
    const SCEVAddRecExpr *A = walk(Ld->getPointerOperand(), Stride);
    if (A && none_of(Walks, [&](const Walk &W) { return W.Addr == A; }))
      Walks.push_back({Ld, A, Stride});
  }
  if (Walks.empty())
    return false;

  LLVMContext &C = F.getContext();
  Module *M = F.getParent();
  unsigned Last = Early.back()->At;
  IRBuilder<> B(End);
  Value *True = B.getTrue(), *False = B.getFalse();
  auto Taken = [&](const Exit &E, Values &VM) {
    Value *Cond = at(E.Cond, VM);
    return E.OnTrue ? Cond : B.CreateSelect(Cond, False, True);
  };

  // The counted exit, with the values of the iteration that takes it.
  Value *Range = Counted ? expand(times(*Counted, Before), Idx) : nullptr;
  BasicBlock *Normal;
  if (Counted) {
    Values Exit;
    iteration(expand(times(*Counted, false), Idx), Counted->At, Exit);
    Normal = leave(*Counted, Exit);
  } else {
    Normal = BasicBlock::Create(C, "summary", &F);
    new UnreachableInst(C, Normal);
  }

  // Iteration w.
  Value *W =
      B.CreateCall(M->getOrInsertFunction("__SMACK_nondet_unsigned_long", Idx));
  Values AtW;
  iteration(W, Last, AtW);
  Value *Found = False;
  for (auto E = Early.rbegin(); E != Early.rend(); ++E)
    Found = B.CreateSelect(Taken(**E, AtW), True, Found);
  if (Range)
    Found = B.CreateSelect(B.CreateICmpULT(W, Range), Found, False);
  Found = B.CreateSelect(B.CreateICmpSGE(W, ConstantInt::get(Idx, 0)), Found,
                         False);
  Value *Limit = Range ? B.CreateSelect(Found, W, Range) : W;

  // No early exit before `Limit`: iteration k, for the k whose address the
  // quantifier binds. Nothing computed between the two calls is used after
  // them, so the addresses come first.
  std::vector<std::pair<Value *, Value *>> Bounds;
  for (const Walk &Wk : Walks) {
    Type *PT = Wk.Read->getPointerOperandType();
    const SCEV *Bytes =
        SE.getMulExpr(SE.getSCEV(Limit), SE.getConstant(Idx, Wk.Stride));
    Bounds.push_back({expand(Wk.Addr->getStart(), PT),
                      expand(SE.getAddExpr(Wk.Addr->getStart(), Bytes), PT)});
  }
  for (size_t I = 0; I < Walks.size(); ++I) {
    Value *K = B.CreateCall(M->getOrInsertFunction(Naming::SCAN_INDEX, Idx));
    Values AtK;
    iteration(K, Last, AtK);
    std::vector<Value *> Args = {
        K, cast<LoadInst>(at(Walks[I].Read, AtK))->getPointerOperand(),
        Bounds[I].first, Bounds[I].second,
        ConstantInt::get(Idx, Walks[I].Stride)};
    for (const Exit *E : Early)
      Args.push_back(Taken(*E, AtK));
    B.CreateCall(
        M->getOrInsertFunction(Naming::SCAN_NONE,
                               FunctionType::get(Type::getVoidTy(C), true)),
        Args);
  }

  // Leave by the first early exit that iteration w takes.
  BasicBlock *Next = leave(*Early.back(), AtW);
  for (size_t I = Early.size() - 1; I-- > 0;) {
    const Exit &E = *Early[I];
    BasicBlock *Out = leave(E, AtW);
    BasicBlock *Test = BasicBlock::Create(C, "summary", &F, Next);
    BranchInst::Create(E.OnTrue ? Out : Next, E.OnTrue ? Next : Out,
                       at(E.Cond, AtW), Test)
        ->setDebugLoc(End->getDebugLoc());
    Next = Test;
  }
  ReplaceInstWithInst(End, BranchInst::Create(Next, Normal, Found));
  return true;
}

// SMACK models neither the min and max intrinsics nor, in its integer
// encoding, shifts; LLVM writes iteration counts with both.
void Summary::tidy() {
  SmallVector<Instruction *, 32> New = Exp.getAllInsertedInstructions();
  Exp.clear();
  for (Instruction *I : New) {
    IRBuilder<> B(I);
    Value *V = nullptr;
    if (auto *MM = dyn_cast<MinMaxIntrinsic>(I))
      V = B.CreateSelect(
          B.CreateICmp(MM->getPredicate(), MM->getLHS(), MM->getRHS()),
          MM->getLHS(), MM->getRHS());
    else if (auto *By = I->getOpcode() == Instruction::Shl
                            ? dyn_cast<ConstantInt>(I->getOperand(1))
                            : nullptr)
      V = B.CreateMul(
          I->getOperand(0),
          ConstantInt::get(I->getType(),
                           APInt(I->getType()->getIntegerBitWidth(), 1)
                               .shl(By->getValue())));
    if (V) {
      I->replaceAllUsesWith(V);
      I->eraseFromParent();
    }
  }
}
} // namespace

char SummarizeLoops::ID = 0;

StringRef SummarizeLoops::getPassName() const { return "SummarizeLoops"; }

bool SummarizeLoops::runOnFunction(Function &F) {
  if (F.isDeclaration())
    return false;
  TargetLibraryInfoImpl TLII(Triple(F.getParent()->getTargetTriple()));
  TargetLibraryInfo TLI(TLII, &F);
  SmallPtrSet<BasicBlock *, 8> Seen; // headers of the loops looked at
  bool Changed = false;
  // One loop at a time: replacing a loop changes the control flow, and the
  // analyses start over.
  for (bool Again = true; Again;) {
    Again = false;
    DominatorTree DT(F);
    LoopInfo LI(DT);
    AssumptionCache AC(F);
    ScalarEvolution SE(F, TLI, AC, DT, LI);
    for (Loop *L : std::vector<Loop *>(LI.begin(), LI.end())) {
      Changed |= simplifyLoop(L, &DT, &LI, &SE, &AC, nullptr, false);
      Changed |= formLCSSARecursively(*L, DT, &LI, &SE);
    }
    for (Loop *L : LI.getLoopsInPreorder()) {
      BasicBlock *H = L->getHeader();
      if (!Seen.insert(H).second)
        continue;
      Summary S(L, SE);
      if (!S.run())
        continue;
      SDEBUG(errs() << "summarized a loop in " << F.getName() << "\n");
      if (!S.KeepsLoop)
        Seen.erase(H);
      removeUnreachableBlocks(F);
      Changed = Again = true;
      break;
    }
  }
  return Changed;
}
} // namespace smack
