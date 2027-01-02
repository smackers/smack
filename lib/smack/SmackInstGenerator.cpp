//
// This file is distributed under the MIT License. See LICENSE for details.
//
#define DEBUG_TYPE "smack-inst-gen"
#include "smack/SmackInstGenerator.h"
#include "smack/BoogieAst.h"
#include "smack/Debug.h"
#include "smack/Naming.h"
#include "smack/SmackOptions.h"
#include "smack/SmackRep.h"
#include "smack/VectorOperations.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/BinaryFormat/Dwarf.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/DebugInfo.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/GetElementPtrTypeIterator.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/InstVisitor.h"
#include "llvm/Support/GraphWriter.h"
#include <algorithm>
#include <sstream>

#include "llvm/Support/raw_ostream.h"
#include <iostream>

#include "smack/SmackWarnings.h"

namespace smack {

using llvm::errs;
using namespace llvm;

const bool SHOW_ORIG = false;

#define ORIG(ins)                                                              \
  if (SHOW_ORIG)                                                               \
  emit(Stmt::comment(i2s(ins)))

Regex VAR_DECL("^[[:space:]]*var[[:space:]]+([[:alpha:]_.$#'`~^\\?][[:alnum:]_."
               "$#'`~^\\?]*):.*;");

// Procedures whose return value should not be marked as external
Regex EXTERNAL_PROC_IGNORE("^(malloc|__VERIFIER_nondet)$");

std::string i2s(const llvm::Instruction &i) {
  std::string s;
  llvm::raw_string_ostream ss(s);
  ss << i;
  s = s.substr(2);
  return s;
}

const DIType *stripDIAliases(const DIType *T) {
  while (auto *DT = dyn_cast_or_null<DIDerivedType>(T)) {
    switch (DT->getTag()) {
    case dwarf::DW_TAG_typedef:
    case dwarf::DW_TAG_const_type:
    case dwarf::DW_TAG_volatile_type:
    case dwarf::DW_TAG_restrict_type:
    case dwarf::DW_TAG_atomic_type:
      T = DT->getBaseType();
      continue;
    default:
      return T;
    }
  }
  return T;
}

const DIType *dereferenceDIType(const DIType *T) {
  T = stripDIAliases(T);
  auto *DT = dyn_cast_or_null<DIDerivedType>(T);
  if (!DT)
    return nullptr;

  switch (DT->getTag()) {
  case dwarf::DW_TAG_pointer_type:
  case dwarf::DW_TAG_reference_type:
  case dwarf::DW_TAG_rvalue_reference_type:
    return stripDIAliases(DT->getBaseType());
  default:
    return nullptr;
  }
}

// The n-th LLVM struct element is not the n-th DW_TAG_member: bitfields share
// a storage unit, clang inserts padding, and a base class occupies a field
// without being a member. Matching on the byte offset instead keeps the name
// tied to the field whose value is actually recorded.
const DIDerivedType *getDIMemberAtOffset(const DIType *T,
                                         uint64_t offsetInBits) {
  auto *CT = dyn_cast_or_null<DICompositeType>(stripDIAliases(T));
  if (!CT)
    return nullptr;

  switch (CT->getTag()) {
  case dwarf::DW_TAG_structure_type:
  case dwarf::DW_TAG_class_type:
    break;
  default:
    // Every union member sits at offset zero, so a field index cannot pick one
    // out; arrays and enumerations have no members to pick at all.
    return nullptr;
  }

  const DIDerivedType *found = nullptr;
  for (DINode *N : CT->getElements()) {
    auto *Member = dyn_cast<DIDerivedType>(N);
    if (!Member || Member->getTag() != dwarf::DW_TAG_member)
      continue;
    // A static member has no storage in the object, and an artificial one
    // (a vtable pointer) is not something the source can name.
    if (Member->isStaticMember() || Member->isArtificial())
      continue;
    if (Member->getOffsetInBits() != offsetInBits)
      continue;
    // Several bitfields share one storage unit, so the recorded value is not
    // the value of any single one of them.
    if (Member->isBitField())
      return nullptr;
    if (found)
      return nullptr;
    found = Member;
  }
  return found;
}

unsigned countDIArrayDims(const DICompositeType *CT) {
  unsigned dims = 0;
  for (DINode *N : CT->getElements())
    if (isa<DISubrange>(N))
      ++dims;
  return dims;
}

// DWARF folds every dimension of a multi-dimensional array into one node, so
// consuming a subscript may leave the remaining dimensions in place.
const DIType *stepIntoDIArray(const DIType *T, unsigned &dimsLeft) {
  auto *CT = dyn_cast_or_null<DICompositeType>(stripDIAliases(T));
  if (!CT || CT->getTag() != dwarf::DW_TAG_array_type)
    return nullptr;

  if (dimsLeft == 0)
    dimsLeft = countDIArrayDims(CT);
  if (dimsLeft == 0)
    return nullptr;

  if (--dimsLeft > 0)
    return T;
  return stripDIAliases(CT->getBaseType());
}

std::string sourceIndex(const Value *V) {
  if (auto *CI = dyn_cast<ConstantInt>(V))
    return std::to_string(CI->getSExtValue());
  return "";
}

void SmackInstGenerator::emit(const Stmt *s) {
  // stringstream str;
  // s->print(str);
  // SDEBUG(llvm::errs() << "emit:   " << str.str() << "\n");
  currBlock->addStmt(s);
}

void SmackInstGenerator::rememberSourceExpr(const llvm::Value *V,
                                            const SourceExpr &E) {
  if (!V || E.name.empty() || !E.type)
    return;

  auto &Exprs = sourceExprs[V];
  auto Duplicate =
      std::find_if(Exprs.begin(), Exprs.end(), [&E](const SourceExpr &Known) {
        return Known.name == E.name && Known.isAddress == E.isAddress;
      });
  if (Duplicate == Exprs.end())
    Exprs.push_back(E);
}

const std::vector<SmackInstGenerator::SourceExpr> *
SmackInstGenerator::findSourceExprs(const llvm::Value *V) const {
  if (!V)
    return nullptr;

  auto I = sourceExprs.find(V);
  if (I != sourceExprs.end())
    return &I->second;

  // Only follow a strip that preserves the pointee type; a bitcast to another
  // pointee would let the next GEP resolve field indices against the wrong
  // debug type.
  const Value *Stripped = V->stripPointerCastsAndAliases();
  if (Stripped != V && Stripped->getType() == V->getType()) {
    I = sourceExprs.find(Stripped);
    if (I != sourceExprs.end())
      return &I->second;
  }
  return nullptr;
}

std::vector<SmackInstGenerator::SourceExpr>
SmackInstGenerator::sourceLValues(const llvm::Value *Pointer) const {
  std::vector<SourceExpr> Results;
  auto *Exprs = findSourceExprs(Pointer);
  if (!Exprs)
    return Results;

  for (const auto &E : *Exprs) {
    if (E.isAddress) {
      Results.push_back(E);
      continue;
    }

    const DIType *Pointee = dereferenceDIType(E.type);
    if (!Pointee)
      continue;

    std::string Name = E.name;
    if (Name.find_first_of(".->[]") != std::string::npos)
      Name = "*(" + Name + ")";
    else
      Name = "*" + Name;
    Results.push_back({Name, Pointee, true, true});
  }
  return Results;
}

void SmackInstGenerator::rememberLoadSourceExpr(
    llvm::LoadInst &I, const std::vector<SourceExpr> &LValues) {
  for (const auto &E : LValues)
    rememberSourceExpr(&I, {E.name, E.type, false, E.isDerived});
}

void SmackInstGenerator::rememberGEPSourceExpr(llvm::GetElementPtrInst &I) {
  auto *Bases = findSourceExprs(I.getPointerOperand());
  if (!Bases)
    return;

  // Copy the bases: recording a new expression for this instruction may grow
  // the map, and we would otherwise be iterating a vector inside it.
  const std::vector<SourceExpr> Sources = *Bases;

  for (const auto &Base : Sources) {
    std::string Name = Base.name;
    const DIType *DITy = Base.isAddress ? stripDIAliases(Base.type)
                                        : dereferenceDIType(Base.type);
    Type *IRTy = I.getSourceElementType();
    // A pointer value still owes a dereference: the first member access spends
    // it as '->', and the first subscript spends it as '(*p)[i]'.
    bool PendingDeref = !Base.isAddress;
    bool Derived = Base.isDerived;
    bool Valid = DITy != nullptr;
    unsigned Dims = 0;
    unsigned Position = 0;

    for (auto Index = I.idx_begin(), End = I.idx_end(); Valid && Index != End;
         ++Index, ++Position) {
      Value *IndexValue = Index->get();

      // The first index steps through the pointer operand. A zero index names
      // the same source object and leaves the dereference to the next index.
      if (Position == 0) {
        auto *CI = dyn_cast<ConstantInt>(IndexValue);
        if (CI && CI->isZero())
          continue;

        std::string IndexName = sourceIndex(IndexValue);
        if (IndexName.empty()) {
          Valid = false;
          break;
        }

        if (Base.isAddress) {
          // Subscripting the address of an object only names an element when
          // that object is an array; otherwise this is pointer arithmetic
          // running past it, and 'x[1]' would name something that x is not.
          const DIType *ElemDITy = stepIntoDIArray(DITy, Dims);
          if (!ElemDITy) {
            Valid = false;
            break;
          }
          DITy = ElemDITy;
        }

        Name += "[" + IndexName + "]";
        PendingDeref = false;
        Derived = true;
        continue;
      }

      if (auto *ST = dyn_cast<StructType>(IRTy)) {
        auto *CI = dyn_cast<ConstantInt>(IndexValue);
        if (!CI || CI->getZExtValue() >= ST->getNumElements()) {
          Valid = false;
          break;
        }

        unsigned Field = CI->getZExtValue();
        const DIDerivedType *Member =
            getDIMemberAtOffset(DITy, I.getModule()
                                          ->getDataLayout()
                                          .getStructLayout(ST)
                                          ->getElementOffsetInBits(Field));
        if (!Member || Member->getName().empty()) {
          Valid = false;
          break;
        }

        Name += (PendingDeref ? "->" : ".") + Member->getName().str();
        PendingDeref = false;
        Derived = true;
        IRTy = ST->getElementType(Field);
        DITy = stripDIAliases(Member->getBaseType());
        Dims = 0;
        continue;
      }

      std::string IndexName = sourceIndex(IndexValue);
      if (IndexName.empty()) {
        Valid = false;
        break;
      }

      Type *ElemIRTy = nullptr;
      if (auto *AT = dyn_cast<ArrayType>(IRTy))
        ElemIRTy = AT->getElementType();
      else if (auto *VT = dyn_cast<FixedVectorType>(IRTy))
        ElemIRTy = VT->getElementType();

      const DIType *ElemDITy = stepIntoDIArray(DITy, Dims);
      if (!ElemIRTy || !ElemDITy) {
        Valid = false;
        break;
      }

      // '*p' subscripted is '(*p)[i]'; 'p[i]' would name a different address.
      if (PendingDeref)
        Name = "(*" + Name + ")";
      Name += "[" + IndexName + "]";
      PendingDeref = false;
      Derived = true;
      IRTy = ElemIRTy;
      DITy = ElemDITy;
    }

    if (Valid)
      rememberSourceExpr(&I, {Name, DITy, true, Derived});
  }
}

void SmackInstGenerator::rememberCastSourceExpr(llvm::CastInst &I) {
  // A cast that changes the type no longer describes the same source object:
  // the pointee of a bitcast decides which struct the next GEP resolves its
  // field indices against, and an integer cast changes the value outright.
  if (I.getSrcTy() != I.getDestTy())
    return;

  auto *Exprs = findSourceExprs(I.getOperand(0));
  if (!Exprs)
    return;
  const std::vector<SourceExpr> Sources = *Exprs;
  for (const auto &E : Sources)
    rememberSourceExpr(&I, E);
}

void SmackInstGenerator::recordDerivedLValues(
    const std::vector<SourceExpr> &LValues, const llvm::Value *V) {
  // boogie_si_record_* models a single scalar; an aggregate or a vector has no
  // counterexample value to print.
  llvm::Type *T = V->getType();
  if (!SmackOptions::SourceLocSymbols || T->isAggregateType() ||
      T->isVectorTy() || T->isVoidTy())
    return;

  std::set<std::string> Recorded;
  for (const auto &E : LValues) {
    if (!E.isDerived || !Recorded.insert(E.name).second)
      continue;
    emit(recordProcedureCall(V, {Attr::attr("cexpr", E.name)}));
  }
}

void SmackInstGenerator::recordSourceLValues(const llvm::Value *Pointer,
                                             const llvm::Value *V) {
  recordDerivedLValues(sourceLValues(Pointer), V);
}

const Stmt *
SmackInstGenerator::recordProcedureCall(const llvm::Value *V,
                                        std::list<const Attr *> attrs) {
  auto D = Decl::procedure("boogie_si_record_" + rep->type(V),
                           {{"x", rep->type(V)}});
  rep->addAuxiliaryDeclaration(D);
  return Stmt::call(D->getName(), {rep->expr(V)}, {}, attrs);
}

Block *SmackInstGenerator::createBlock() {
  Block *b = Block::block(naming->freshBlockName());
  proc->getBlocks().push_back(b);
  return b;
}

Block *SmackInstGenerator::getBlock(llvm::BasicBlock *bb) {
  if (blockMap.count(bb) == 0)
    blockMap[bb] = createBlock();
  return blockMap[bb];
}

void SmackInstGenerator::nameInstruction(llvm::Instruction &inst) {
  if (inst.getType()->isVoidTy())
    return;
  proc->getDeclarations().push_back(
      Decl::variable(naming->get(inst), rep->type(&inst)));
}

void SmackInstGenerator::annotate(llvm::Instruction &I, Block *B) {

  // do not generate sourceloc from calls to llvm.debug since
  // those point to variable declaration lines and such
  if (llvm::CallInst *ci = llvm::dyn_cast<llvm::CallInst>(&I)) {
    llvm::Function *f = ci->getCalledFunction();
    std::string name = f && f->hasName() ? f->getName().str() : "";
    if (name.find("llvm.dbg.") != std::string::npos) {
      return;
    }
  }

  if (SmackOptions::SourceLocSymbols && I.getMetadata("dbg")) {
    const DebugLoc DL = I.getDebugLoc();
    auto *scope = cast<DIScope>(DL.getScope());
    B->addStmt(Stmt::annot(Attr::attr("sourceloc", scope->getFilename().str(),
                                      DL.getLine(), DL.getCol())));
  }

  // https://stackoverflow.com/questions/22138947/reading-metadata-from-instruction
  SmallVector<std::pair<unsigned, MDNode *>, 4> MDForInst;
  I.getAllMetadata(MDForInst);
  SmallVector<StringRef, 8> Names;
  I.getModule()->getMDKindNames(Names);

  //  for(auto II = MDForInst.begin(), EE = MDForInst.end(); II !=EE; ++II) {
  for (auto II : MDForInst) {
    StringRef name = Names[II.first];
    if (name.find("smack.") == 0 || name.find("verifier.") == 0) {
      std::list<const Expr *> attrs;
      for (auto AI = II.second->op_begin(), AE = II.second->op_end(); AI != AE;
           ++AI) {
        if (auto *CI = mdconst::dyn_extract<ConstantInt>(*AI)) {
          auto value = CI->getZExtValue();
          attrs.push_back(Expr::lit((long long)value));
        } else if (auto *CI = dyn_cast<MDString>(*AI)) {
          auto value = CI->getString();
          attrs.push_back(Expr::lit(value.str()));
        } else {
          llvm_unreachable("unexpected attribute type in smack metadata");
        }
      }
      B->addStmt(Stmt::annot(Attr::attr(name.str(), attrs)));
    }
  }
}

void SmackInstGenerator::processInstruction(llvm::Instruction &inst) {
  SDEBUG(errs() << "Inst: " << inst << "\n");
  annotate(inst, currBlock);
  ORIG(inst);
  nameInstruction(inst);
  nextInst++;
}

void SmackInstGenerator::visitBasicBlock(llvm::BasicBlock &bb) {
  nextInst = bb.begin();
  currBlock = getBlock(&bb);

  auto *F = bb.getParent();
  if (&bb == &F->getEntryBlock()) {
    for (auto &I : bb.getInstList()) {
      if (llvm::isa<llvm::DbgInfoIntrinsic>(I))
        continue;
      if (I.getDebugLoc()) {
        annotate(I, currBlock);
        break;
      }
    }
    if (SmackOptions::isEntryPoint(naming->get(*F))) {
      emit(recordProcedureCall(
          F, {Attr::attr("cexpr", "smack:entry:" + naming->get(*F))}));
      for (auto &A : F->args()) {
        emit(recordProcedureCall(
            &A, {Attr::attr("cexpr", "smack:arg:" + naming->get(*F) + ":" +
                                         naming->get(A))}));
      }
    }
  }
}

void SmackInstGenerator::visitInstruction(llvm::Instruction &inst) {
  SDEBUG(errs() << "Instruction not handled: " << inst << "\n");
  llvm_unreachable("Instruction not handled.");
}

void SmackInstGenerator::generatePhiAssigns(llvm::Instruction &ti) {
  llvm::BasicBlock *block = ti.getParent();
  std::list<const Expr *> lhs;
  std::list<const Expr *> rhs;
  for (unsigned i = 0; i < ti.getNumSuccessors(); i++) {

    // write to the phi-node variable of the successor
    for (llvm::BasicBlock::iterator s = ti.getSuccessor(i)->begin(),
                                    e = ti.getSuccessor(i)->end();
         s != e && llvm::isa<llvm::PHINode>(s); ++s) {

      llvm::PHINode *phi = llvm::cast<llvm::PHINode>(s);
      if (llvm::Value *v = phi->getIncomingValueForBlock(block)) {
        v = v->stripPointerCastsAndAliases();
        lhs.push_back(rep->expr(phi));
        rhs.push_back(rep->expr(v));
      }
    }
  }
  if (!lhs.empty()) {
    emit(Stmt::assign(lhs, rhs));
  }
}

void SmackInstGenerator::generateGotoStmts(
    llvm::Instruction &inst,
    std::vector<std::pair<const Expr *, llvm::BasicBlock *>> targets) {

  assert(targets.size() > 0);

  if (targets.size() > 1) {
    std::list<std::string> dispatch;

    for (unsigned i = 0; i < targets.size(); i++) {
      const Expr *condition = targets[i].first;
      llvm::BasicBlock *target = targets[i].second;

      if (target->getUniquePredecessor() == inst.getParent()) {
        Block *b = getBlock(target);
        b->insert(Stmt::assume(condition));
        dispatch.push_back(b->getName());

      } else {
        Block *b = createBlock();
        annotate(inst, b);
        b->addStmt(Stmt::assume(condition));
        b->addStmt(Stmt::goto_({getBlock(target)->getName()}));
        dispatch.push_back(b->getName());
      }
    }

    emit(Stmt::goto_(dispatch));

  } else
    emit(Stmt::goto_({getBlock(targets[0].second)->getName()}));
}

/******************************************************************************/
/*                 TERMINATOR                  INSTRUCTIONS                   */
/******************************************************************************/

void SmackInstGenerator::visitReturnInst(llvm::ReturnInst &ri) {
  processInstruction(ri);

  llvm::Value *v = ri.getReturnValue();
  if (v)
    emit(Stmt::assign(Expr::id(Naming::RET_VAR), rep->expr(v)));
  emit(Stmt::assign(Expr::id(Naming::EXN_VAR), Expr::lit(false)));
  emit(Stmt::return_());
}

void SmackInstGenerator::visitBranchInst(llvm::BranchInst &bi) {
  processInstruction(bi);

  // Collect the list of tarets
  std::vector<std::pair<const Expr *, llvm::BasicBlock *>> targets;

  if (bi.getNumSuccessors() == 1) {

    // Unconditional branch
    targets.push_back({Expr::lit(true), bi.getSuccessor(0)});

  } else {

    // Conditional branch
    assert(bi.getNumSuccessors() == 2);
    const Expr *e =
        Expr::eq(rep->expr(bi.getCondition()), rep->integerLit(1ULL, 1));
    targets.push_back({e, bi.getSuccessor(0)});
    targets.push_back({Expr::not_(e), bi.getSuccessor(1)});
  }
  generatePhiAssigns(bi);
  if (bi.getNumSuccessors() > 1)
    emit(Stmt::annot(Attr::attr(Naming::BRANCH_CONDITION_ANNOTATION,
                                {rep->expr(bi.getCondition())})));
  generateGotoStmts(bi, targets);
}

void SmackInstGenerator::visitSwitchInst(llvm::SwitchInst &si) {
  processInstruction(si);

  // Collect the list of tarets
  std::vector<std::pair<const Expr *, llvm::BasicBlock *>> targets;

  const Expr *e = rep->expr(si.getCondition());
  const Expr *n = Expr::lit(true);

  for (llvm::SwitchInst::CaseIt i = si.case_begin(); i != si.case_begin();
       ++i) {

    const Expr *v = rep->expr(i->getCaseValue());
    targets.push_back({Expr::eq(e, v), i->getCaseSuccessor()});

    // Add the negation of this case to the default case
    n = Expr::and_(n, Expr::neq(e, v));
  }

  // The default case
  targets.push_back({n, si.getDefaultDest()});

  generatePhiAssigns(si);
  emit(Stmt::annot(Attr::attr(Naming::BRANCH_CONDITION_ANNOTATION,
                              {rep->expr(si.getCondition())})));
  generateGotoStmts(si, targets);
}

void SmackInstGenerator::visitInvokeInst(llvm::InvokeInst &ii) {
  processInstruction(ii);
  llvm::Function *f = ii.getCalledFunction();
  if (f)
    emit(rep->call(f, ii));
  else
    llvm_unreachable("Unexpected invoke instruction.");

  std::vector<std::pair<const Expr *, llvm::BasicBlock *>> targets;
  targets.push_back(
      {Expr::not_(Expr::id(Naming::EXN_VAR)), ii.getNormalDest()});
  targets.push_back({Expr::id(Naming::EXN_VAR), ii.getUnwindDest()});
  emit(Stmt::annot(Attr::attr(Naming::BRANCH_CONDITION_ANNOTATION,
                              {Expr::id(Naming::EXN_VAR)})));
  generateGotoStmts(ii, targets);
}

// The value of a landingpad, usually { i8*, i32 }, is an aggregate. Only its
// exception pointer is passed between resume and landingpad, in $exnv; the
// other fields, such as the selector, are not modeled.
static bool carriesExceptionPointer(const Type *T) {
  auto ST = dyn_cast<StructType>(T);
  return ST && ST->getNumElements() > 0 && ST->getElementType(0)->isPointerTy();
}

void SmackInstGenerator::visitResumeInst(llvm::ResumeInst &ri) {
  processInstruction(ri);
  emit(Stmt::assign(Expr::id(Naming::EXN_VAR), Expr::lit(true)));
  const Expr *exn = rep->expr(ri.getValue());
  if (carriesExceptionPointer(ri.getValue()->getType()))
    emit(Stmt::assign(Expr::id(Naming::EXN_VAL_VAR),
                      Expr::field(exn, SmackRep::aggregateField(0))));
  else if (ri.getValue()->getType()->isAggregateType())
    emit(Stmt::havoc(Expr::id(Naming::EXN_VAL_VAR)));
  else
    emit(Stmt::assign(Expr::id(Naming::EXN_VAL_VAR), exn));
  emit(Stmt::return_());
}

void SmackInstGenerator::visitUnreachableInst(llvm::UnreachableInst &ii) {
  processInstruction(ii);

  emit(Stmt::assume(Expr::lit(false)));
}

/******************************************************************************/
/*                   BINARY                    OPERATIONS                     */
/******************************************************************************/

void SmackInstGenerator::visitBinaryOperator(llvm::BinaryOperator &I) {
  processInstruction(I);
  if (auto S = rep->bitwiseCall(&I)) {
    emit(*S);
    return;
  }
  if (auto S = rep->shift(&I)) {
    emit(*S);
    return;
  }
  if (rep->isBitwiseOp(&I)) {
    auto T = I.getType();
    if (auto VT = dyn_cast<FixedVectorType>(T))
      T = VT->getElementType();
    if (T->isIntegerTy() && T->getIntegerBitWidth() > 1) {
      // --rewrite-bitwise-ops models and/or/xor, also element-wise on
      // vectors, and scalar shifts.
      bool rewritable =
          I.isBitwiseLogicOp() || !isa<FixedVectorType>(I.getType());
      if (rewritable)
        SmackWarnings::warnOverApproximate(
            std::string("bitwise operation ") + I.getOpcodeName(),
            {&SmackOptions::BitPrecise, &SmackOptions::RewriteBitwiseOps},
            currBlock, &I, SmackWarnings::FlagRelation::Or);
      else
        SmackWarnings::warnOverApproximate(
            std::string("bitwise operation ") + I.getOpcodeName(),
            {&SmackOptions::BitPrecise}, currBlock, &I);
    }
  }
  if (rep->isFpArithOp(&I))
    SmackWarnings::warnOverApproximate(
        std::string("floating-point operation ") + I.getOpcodeName(),
        {&SmackOptions::FloatEnabled}, currBlock, &I);

  const Expr *E;
  if (isa<FixedVectorType>(I.getType())) {
    auto X = I.getOperand(0);
    auto Y = I.getOperand(1);
    auto D = VectorOperations(rep).binary(&I);
    E = Expr::fn(D->getName(), {rep->expr(X), rep->expr(Y)});
  } else {
    E = rep->bop(&I);
  }
  emit(Stmt::assign(rep->expr(&I), E));
}

/******************************************************************************/
/*                   UNARY                    OPERATIONS                     */
/******************************************************************************/

void SmackInstGenerator::visitUnaryOperator(llvm::UnaryOperator &I) {
  assert(I.getOpcode() == Instruction::FNeg &&
         !isa<FixedVectorType>(I.getType()) && "Unsupported unary operation!");
  processInstruction(I);
  SmackWarnings::warnOverApproximate(
      std::string("floating-point operation ") + I.getOpcodeName(),
      {&SmackOptions::FloatEnabled}, currBlock, &I);
  emit(Stmt::assign(rep->expr(&I), rep->uop(&I)));
}

/******************************************************************************/
/*                   VECTOR                    OPERATIONS                     */
/******************************************************************************/

void SmackInstGenerator::visitExtractElementInst(ExtractElementInst &I) {
  processInstruction(I);
  auto X = I.getOperand(0);
  auto Y = I.getOperand(1);
  auto D = VectorOperations(rep).extract(X->getType(), Y->getType());
  emit(Stmt::assign(rep->expr(&I),
                    Expr::fn(D->getName(), {rep->expr(X), rep->expr(Y)})));
}

void SmackInstGenerator::visitInsertElementInst(InsertElementInst &I) {
  processInstruction(I);
  auto X = I.getOperand(0);
  auto Y = I.getOperand(1);
  auto Z = I.getOperand(2);
  auto D = VectorOperations(rep).insert(X->getType(), Z->getType());
  emit(Stmt::assign(
      rep->expr(&I),
      Expr::fn(D->getName(), {rep->expr(X), rep->expr(Y), rep->expr(Z)})));
}

void SmackInstGenerator::visitShuffleVectorInst(ShuffleVectorInst &I) {
  processInstruction(I);
  auto X = I.getOperand(0);
  auto Y = I.getOperand(1);
  auto M = I.getShuffleMask();
  std::vector<int> mask;
  for (auto idx : M)
    mask.push_back(idx);
  auto D = VectorOperations(rep).shuffle(X->getType(), I.getType(), mask);
  emit(Stmt::assign(rep->expr(&I),
                    Expr::fn(D->getName(), {rep->expr(X), rep->expr(Y)})));
}

/******************************************************************************/
/*                  AGGREGATE                   OPERATIONS                    */
/******************************************************************************/

void SmackInstGenerator::visitExtractValueInst(llvm::ExtractValueInst &evi) {
  processInstruction(evi);
  const Expr *e = rep->expr(evi.getAggregateOperand());
  for (auto idx : evi.indices())
    e = Expr::field(e, SmackRep::aggregateField(idx));
  emit(Stmt::assign(rep->expr(&evi), e));
}

// x := insertvalue a, v, i, j  becomes  x := a; x->fi->fj := v;
void SmackInstGenerator::visitInsertValueInst(llvm::InsertValueInst &ivi) {
  processInstruction(ivi);
  const Expr *res = rep->expr(&ivi);
  emit(Stmt::assign(res, rep->expr(ivi.getAggregateOperand())));
  for (auto idx : ivi.indices())
    res = Expr::field(res, SmackRep::aggregateField(idx));
  emit(Stmt::assign(res, rep->expr(ivi.getInsertedValueOperand())));
}

/******************************************************************************/
/*     MEMORY       ACCESS        AND       ADDRESSING       OPERATIONS       */
/******************************************************************************/

void SmackInstGenerator::visitAllocaInst(llvm::AllocaInst &ai) {
  processInstruction(ai);
  emit(rep->alloca(ai));
}

void SmackInstGenerator::visitLoadInst(llvm::LoadInst &li) {
  processInstruction(li);
  auto P = li.getPointerOperand();
  auto T = dyn_cast<PointerType>(P->getType());
  assert(T && "expected pointer type");

  // TODO what happens with aggregate types?
  // assert (!li.getType()->isAggregateType() && "Unexpected load value.");

  const Expr *E;
  if (isa<FixedVectorType>(T->getPointerElementType())) {
    auto D = VectorOperations(rep).load(P);
    E = Expr::fn(D->getName(), {Expr::id(rep->memPath(P)), rep->expr(P)});
  } else {
    E = rep->load(P);
  }

  emit(Stmt::assign(rep->expr(&li), E));
  auto LValues = sourceLValues(P);
  rememberLoadSourceExpr(li, LValues);
  recordDerivedLValues(LValues, &li);

  if (SmackOptions::MemoryModelDebug) {
    emit(Stmt::call(Naming::REC_MEM_OP, {Expr::id(Naming::MEM_OP_VAL)}));
    emit(recordProcedureCall(
        ConstantInt::get(Type::getInt32Ty(li.getContext()), 0), {}));
    emit(recordProcedureCall(P, {}));
    emit(recordProcedureCall(&li, {}));
  }
}

// Under --zero-init-lambdas a run of zero elements that a global's
// initializer stores to one memory region is written by a lambda assignment
// (SmackRep::zeroFill) instead of one store each, when the run has at least
// MinZeroRun of them. One assignment writes all the runs of a region. A
// shorter run keeps its stores: the verifier turns the lambda into a
// quantified axiom, which a few stores are not worth.
// A run extends from its first zero element to its last and ends at a partial
// store of another value, whose remaining bytes a fill must not set; the
// initializer stores a global's elements in address order (CodifyStaticInits).
// What else a fill covers is padding, elements kept in other regions, which
// are not read through this one, and elements whose stores stay in place and
// follow the fill.
static const unsigned MinZeroRun = 16;

void SmackInstGenerator::planZeroFills(const llvm::Function &F) {
  struct Run {
    unsigned long long begin, end;
    std::vector<const llvm::StoreInst *> zeros;
  };
  std::map<InitTarget, Run> runs;
  auto close = [this](const InitTarget &target, Run &run) {
    if (run.zeros.size() >= MinZeroRun) {
      zeroFills[target.second].push_back(
          {target.first, run.begin, run.end - run.begin});
      zeroFilled.insert(run.zeros.begin(), run.zeros.end());
    }
    run.zeros.clear();
  };
  for (const llvm::Instruction &I : llvm::instructions(F)) {
    auto *si = llvm::dyn_cast<llvm::StoreInst>(&I);
    SmackRep::InitStore S;
    if (!si || !rep->initStore(*si, S))
      continue;
    const InitTarget target(S.global, S.region);
    Run &run = runs[target];
    if (S.zero) {
      run.begin = run.zeros.empty() ? S.begin : std::min(run.begin, S.begin);
      run.end = run.zeros.empty() ? S.end : std::max(run.end, S.end);
      run.zeros.push_back(si);
    } else if (S.partial || SmackOptions::StaticInitAssumptions) {
      // A fill covers no value that is stated as an assumption instead.
      close(target, run);
    }
  }
  for (auto &run : runs)
    close(run.first, run.second);
}

// Finds the stores of the initializer that can be stated as assumptions about
// the memory the program starts with. That memory is arbitrary, and
// $initialize runs the initializer before anything else, so assuming a value
// has the effect of storing it, as long as the initializer writes the bytes of
// that value only once and is itself run only once.
void SmackInstGenerator::planInitAssumptions(const llvm::Function &F) {
  // An entry point that the program calls runs the initializer again, on memory
  // that is not arbitrary any more.
  for (const llvm::Function &G : *F.getParent())
    if (G.hasName() && SmackOptions::isEntryPoint(G.getName()) &&
        !G.use_empty())
      return;

  struct Write {
    unsigned long long begin, end;
    const llvm::StoreInst *si; // null if it cannot be an assumption
  };
  std::map<InitTarget, std::vector<Write>> writes;
  for (const auto &fill : zeroFills)
    for (const SmackRep::ZeroRun &run : fill.second)
      writes[InitTarget(run.global, fill.first)].push_back(
          {run.offset, run.offset + run.length, nullptr});

  std::set<std::string> unknown; // maps with a store at an unknown place
  for (const llvm::Instruction &I : llvm::instructions(F)) {
    auto *si = llvm::dyn_cast<llvm::StoreInst>(&I);
    if (!si) {
      if (I.mayWriteToMemory())
        return;
      continue;
    }
    SmackRep::InitStore S;
    if (!rep->initStore(*si, S))
      unknown.insert(rep->memPath(si->getPointerOperand()));
    else if (!zeroFilled.count(si))
      writes[InitTarget(S.global, S.region)].push_back(
          {S.begin, S.end, S.assumable ? si : nullptr});
  }

  for (auto &target : writes) {
    std::vector<Write> &ws = target.second;
    std::sort(ws.begin(), ws.end(),
              [](const Write &a, const Write &b) { return a.begin < b.begin; });
    unsigned long long end = 0; // of the writes so far
    for (size_t i = 0; i < ws.size(); ++i) {
      const Write &w = ws[i];
      const bool alone =
          end <= w.begin && (i + 1 == ws.size() || w.end <= ws[i + 1].begin);
      end = std::max(end, w.end);
      if (w.si && alone &&
          !unknown.count(rep->memPath(w.si->getPointerOperand())))
        initAssumed.insert(w.si);
    }
  }
}

// Emits what replaces stores of the static initializer: all assumptions about
// the initial memory before its first store, and the fill of a memory region
// before its first store to that region. Returns whether `si` is replaced.
bool SmackInstGenerator::replacedStaticInit(llvm::StoreInst &si) {
  const llvm::Function *F = si.getFunction();
  if (F->getName() != Naming::STATIC_INIT_PROC)
    return false;
  if (!staticInitPlanned) {
    staticInitPlanned = true;
    if (SmackOptions::ZeroInitLambdas)
      planZeroFills(*F);
    if (SmackOptions::StaticInitAssumptions)
      planInitAssumptions(*F);
    for (const llvm::Instruction &I : llvm::instructions(*F)) {
      auto *assumed = llvm::dyn_cast<llvm::StoreInst>(&I);
      if (assumed && initAssumed.count(assumed))
        emit(Stmt::assume(Expr::eq(
            rep->load(assumed->getPointerOperand()),
            rep->expr(
                assumed->getValueOperand()->stripPointerCastsAndAliases()))));
    }
  }
  SmackRep::InitStore S;
  if (!zeroFills.empty() && rep->initStore(si, S)) {
    auto fill = zeroFills.find(S.region);
    if (fill != zeroFills.end()) {
      emit(rep->zeroFill(S.region, fill->second));
      zeroFills.erase(fill);
    }
  }
  return zeroFilled.count(&si) || initAssumed.count(&si);
}

void SmackInstGenerator::visitStoreInst(llvm::StoreInst &si) {
  processInstruction(si);
  const bool replaced = replacedStaticInit(si);
  const llvm::Value *P = si.getPointerOperand();
  const llvm::Value *V = si.getValueOperand()->stripPointerCastsAndAliases();
  assert(!V->getType()->isAggregateType() && "Unexpected store value.");

  if (isa<FixedVectorType>(V->getType())) {
    auto D = VectorOperations(rep).store(P);
    auto M = Expr::id(rep->memPath(P));
    auto E = Expr::fn(D->getName(), {M, rep->expr(P), rep->expr(V)});
    emit(Stmt::assign(M, E));
  } else if (!replaced) {
    emit(rep->store(P, V));
    if (const Stmt *inverseAssume = rep->inverseFPCastAssume(&si)) {
      emit(inverseAssume);
    }
  }

  recordSourceLValues(P, V);

  if (SmackOptions::SourceLocSymbols) {
    if (const llvm::GlobalVariable *G =
            llvm::dyn_cast<const llvm::GlobalVariable>(P)) {
      if (const llvm::PointerType *t =
              llvm::dyn_cast<const llvm::PointerType>(G->getType())) {
        if (!t->getPointerElementType()->isPointerTy() && G->hasName()) {
          emit(recordProcedureCall(V,
                                   {Attr::attr("cexpr", G->getName().str())}));
        }
      }
    }
  }

  if (SmackOptions::MemoryModelDebug) {
    emit(Stmt::call(Naming::REC_MEM_OP, {Expr::id(Naming::MEM_OP_VAL)}));
    emit(recordProcedureCall(
        ConstantInt::get(Type::getInt32Ty(si.getContext()), 1), {}));
    emit(recordProcedureCall(P, {}));
    emit(recordProcedureCall(V, {}));
  }
}

void SmackInstGenerator::visitAtomicCmpXchgInst(llvm::AtomicCmpXchgInst &i) {
  processInstruction(i);
  const Expr *res = rep->expr(&i);
  const Expr *mem = rep->load(i.getOperand(0));
  const Expr *cmp = rep->expr(i.getOperand(1));
  const Expr *swp = rep->expr(i.getOperand(2));
  emit(Stmt::assign(res, mem));
  emit(rep->store(i.getOperand(0),
                  Expr::ifThenElse(Expr::eq(mem, cmp), swp, mem)));
}

void SmackInstGenerator::visitAtomicRMWInst(llvm::AtomicRMWInst &i) {
  using llvm::AtomicRMWInst;
  processInstruction(i);
  const Expr *res = rep->expr(&i);
  const Expr *mem = rep->load(i.getPointerOperand());
  const Expr *val = rep->expr(i.getValOperand());
  auto valT = rep->type(i.getValOperand()->getType());
  emit(Stmt::assign(res, mem));
  emit(rep->store(i.getPointerOperand(),
                  i.getOperation() == AtomicRMWInst::Xchg
                      ? val
                      : Expr::fn(indexedName(Naming::ATOMICRMWINST_TABLE.at(
                                                 i.getOperation()),
                                             {valT}),
                                 mem, val)));
}

void SmackInstGenerator::visitGetElementPtrInst(llvm::GetElementPtrInst &I) {
  processInstruction(I);
  emit(Stmt::assign(rep->expr(&I), rep->ptrArith(&I)));
  rememberGEPSourceExpr(I);
}

/******************************************************************************/
/*                 CONVERSION                    OPERATIONS                   */
/******************************************************************************/

void SmackInstGenerator::visitCastInst(llvm::CastInst &I) {
  processInstruction(I);
  const Expr *E;
  if (isa<FixedVectorType>(I.getType())) {
    auto X = I.getOperand(0);
    auto D = VectorOperations(rep).cast(&I);
    E = Expr::fn(D->getName(), rep->expr(X));
  } else {
    E = rep->cast(&I);
  }
  emit(Stmt::assign(rep->expr(&I), E));
  rememberCastSourceExpr(I);

  if (I.getOpcode() == Instruction::BitCast) {
    if (const Stmt *inverseAssume =
            rep->inverseFPCastAssume(I.getOperand(0), I.getType())) {
      emit(inverseAssume);
    }
  }
}

/******************************************************************************/
/*                   OTHER                     OPERATIONS                     */
/******************************************************************************/

void SmackInstGenerator::visitCmpInst(llvm::CmpInst &I) {
  processInstruction(I);
  const Expr *E;
  if (isa<FixedVectorType>(I.getType())) {
    auto X = I.getOperand(0);
    auto Y = I.getOperand(1);
    auto D = VectorOperations(rep).cmp(&I);
    E = Expr::fn(D->getName(), rep->expr(X), rep->expr(Y));
  } else {
    E = rep->cmp(&I);
  }
  emit(Stmt::assign(rep->expr(&I), E));
}

void SmackInstGenerator::visitPHINode(llvm::PHINode &phi) {
  // NOTE: this is really a No-Op, since assignments to the phi nodes
  // are handled in the translation of branch/switch instructions.
  processInstruction(phi);
}

void SmackInstGenerator::visitSelectInst(llvm::SelectInst &i) {
  processInstruction(i);
  std::string x = naming->get(i);
  emit(Stmt::assign(Expr::id(x), rep->select(&i)));
}

// An inline asm call with an empty template runs no instruction, so a result
// tied to an input is that input: C's `asm("" : "+r"(x))`, which LLVM writes
// with the constraints "=r,0". Returns that input, or null for any other call.
static const Value *emptyAsmResult(const llvm::CallInst &ci) {
  auto ia = cast<InlineAsm>(ci.getCalledOperand());
  if (!ia->getAsmString().empty() || ci.getType()->isVoidTy() ||
      ci.getType()->isStructTy())
    return nullptr;
  auto constraints = ia->ParseConstraints();
  int tied = -1;
  for (auto &c : constraints) {
    if (c.Type == InlineAsm::isOutput && !c.isIndirect) {
      tied = c.MatchingInput;
      break;
    }
  }
  // the call's operands are the inputs and the indirect outputs, in order
  unsigned operand = 0;
  for (int i = 0; i < (int)constraints.size() && i <= tied; ++i) {
    auto &c = constraints[i];
    bool hasOperand = c.Type == InlineAsm::isInput ||
                      (c.Type == InlineAsm::isOutput && c.isIndirect);
    if (i == tied)
      return hasOperand && operand < ci.arg_size() &&
                     ci.getArgOperand(operand)->getType() == ci.getType()
                 ? ci.getArgOperand(operand)
                 : nullptr;
    if (hasOperand)
      ++operand;
  }
  return nullptr;
}

void SmackInstGenerator::visitCallInst(llvm::CallInst &ci) {
  processInstruction(ci);

  if (ci.isInlineAsm()) {
    if (auto value = emptyAsmResult(ci)) {
      emit(Stmt::assign(rep->expr(&ci), rep->expr(value)));
      return;
    }
    SmackWarnings::warnApproximate("inline asm call " + i2s(ci), currBlock,
                                   &ci);
    emit(Stmt::skip());
    return;
  }

  Function *f = ci.getCalledFunction();
  if (!f) {
    assert(ci.getCalledOperand() && "Called value is null");
    f = cast<Function>(ci.getCalledOperand()->stripPointerCastsAndAliases());
  }

  StringRef name = f->hasName() ? f->getName() : "";

  if (SmackOptions::RustPanics && name == Naming::RUST_PANIC_MARKER &&
      SmackOptions::shouldCheckFunction(
          ci.getParent()->getParent()->getName())) {
    // Convert Rust's panic functions into assertion violations
    emit(Stmt::assert_(Expr::lit(false),
                       {Attr::attr(Naming::RUST_PANIC_ANNOTATION)}));
  } else if (name == "__VERIFIER_assert" &&
             !SmackOptions::shouldCheckFunction(
                 ci.getParent()->getParent()->getName())) {
    // Skip this assertion if we shouldn't check in the parent function
    return;

  } else if (name.find(Naming::VALUE_PROC) != StringRef::npos) {
    emit(rep->valueAnnotation(ci));

  } else if (name.find(Naming::RETURN_VALUE_PROC) != StringRef::npos) {
    emit(rep->returnValueAnnotation(ci));

  } else if (name.find(Naming::MOD_PROC) != StringRef::npos) {
    proc->getModifies().push_back(rep->code(ci));

  } else if (name.find(Naming::CODE_PROC) != StringRef::npos) {
    emit(Stmt::code(rep->code(ci)));

  } else if (name.find(Naming::DECL_PROC) != StringRef::npos) {
    std::string code = rep->code(ci);
    proc->getDeclarations().push_back(Decl::code(code, code));

  } else if (name.find(Naming::TOP_DECL_PROC) != StringRef::npos) {
    std::string decl = rep->code(ci);
    rep->getProgram()->getDeclarations().push_back(Decl::code(decl, decl));
    if (VAR_DECL.match(decl)) {
      std::string var = VAR_DECL.sub("\\1", decl);
      rep->addBplGlobal(var);
    }

  } else if (rep->isContractExpr(f)) {
    // NOTE do not generate code for contract expressions

  } else if (name == "__CONTRACT_int_variable") {

    // TODO assume that all variables are within an expression scope (?)
    // emit(Stmt::assign(rep->expr(&ci),
    // Expr::id(rep->getString(ci.getArgOperand(0)))));

  } else if (name == Naming::CONTRACT_FORALL) {

    llvm_unreachable("universal quantifiers not implemented.");

    // assert(ci.arg_size() == 2
    //     && "Expected contract expression argument to contract function.");
    // CallInst* cj = dyn_cast<CallInst>(ci.getArgOperand(1));
    // assert(cj && "Expected contract expression argument to contract
    // function.");
    // Function* F = cj->getCalledFunction();
    // assert(F && rep->isContractExpr(F)
    //     && "Expected contract expression argument to contract function.");
    //
    // auto binding = rep->getString(ci.getArgOperand(0));
    // std::list<const Expr*> args;
    //
    // auto AX = F->getAttributes();
    // for (unsigned i = 0; i < cj->arg_size(); i++) {
    //   std::string var = "";
    //   if (AX.hasAttribute(i+1, "contract-var"))
    //     var = AX.getAttribute(i+1, "contract-var").getValueAsString();
    //   args.push_back(
    //     var == binding ? Expr::id(binding) :
    //     rep->expr(cj->getArgOperand(i)));
    // }
    // for (auto m : rep->memoryMaps())
    //   args.push_back(Expr::id(m.first));
    // auto E = Expr::fn(F->getName(), args);
    // emit(Stmt::assign(rep->expr(&ci),
    //   Expr::ifThenElse(Expr::forall(binding, "int", E),
    //     rep->integerLit(1U,1), rep->integerLit(0U,1))));

  } else if (name == Naming::CONTRACT_REQUIRES ||
             name == Naming::CONTRACT_ENSURES ||
             name == Naming::CONTRACT_INVARIANT) {

    assert(ci.arg_size() == 1 &&
           "Expected contract expression argument to contract function.");
    CallInst *cj = dyn_cast<CallInst>(ci.getArgOperand(0));
    assert(cj && "Expected contract expression argument to contract function.");
    Function *F = cj->getCalledFunction();
    assert(F && rep->isContractExpr(F) &&
           "Expected contract expression argument to contract function.");

    std::list<const Expr *> args;
    for (auto &V : cj->args())
      args.push_back(rep->expr(V));
    for (auto m : rep->memoryMaps())
      args.push_back(Expr::id(m.first));
    auto E = Expr::fn(F->getName().str(), args);
    if (name == Naming::CONTRACT_REQUIRES)
      proc->getRequires().push_back(E);
    else if (name == Naming::CONTRACT_ENSURES)
      proc->getEnsures().push_back(E);
    else {
      auto L = loops[ci.getParent()];
      assert(L);
      auto H = L->getHeader();
      assert(H && blockMap.count(H));
      blockMap[H]->getStatements().push_front(
          Stmt::assert_(E, {Attr::attr(Naming::LOOP_INVARIANT_ANNOTATION)}));
    }

    // } else if (name == "result") {
    //   assert(ci.arg_size() == 0 && "Unexpected operands to
    //   result.");
    //   emit(Stmt::assign(rep->expr(&ci),Expr::id(Naming::RET_VAR)));
    //
    // } else if (name == "qvar") {
    //   assert(ci.arg_size() == 1 && "Unexpected operands to qvar.");
    //   emit(Stmt::assign(rep->expr(&ci),Expr::id(rep->getString(ci.getArgOperand(0)))));
    //
    // } else if (name == "old") {
    //   assert(ci.arg_size() == 1 && "Unexpected operands to old.");
    //   llvm::LoadInst* LI =
    //   llvm::dyn_cast<llvm::LoadInst>(ci.getArgOperand(0));
    //   assert(LI && "Expected value from Load.");
    //   emit(Stmt::assign(rep->expr(&ci),
    //     Expr::fn("old",rep->load(LI->getPointerOperand())) ));

    // } else if (name == "forall") {
    //   assert(ci.arg_size() == 2 && "Unexpected operands to
    //   forall.");
    //   Value* var = ci.getArgOperand(0);
    //   Value* arg = ci.getArgOperand(1);
    //   Slice* S = getSlice(arg);
    //   emit(Stmt::assign(rep->expr(&ci),
    //     Expr::forall(rep->getString(var), "int",
    //     S->getBoogieExpression(naming,rep))));
    //
    // } else if (name == "exists") {
    //   assert(ci.arg_size() == 2 && "Unexpected operands to
    //   forall.");
    //   Value* var = ci.getArgOperand(0);
    //   Value* arg = ci.getArgOperand(1);
    //   Slice* S = getSlice(arg);
    //   emit(Stmt::assign(rep->expr(&ci),
    //     Expr::exists(rep->getString(var), "int",
    //     S->getBoogieExpression(naming,rep))));
    //
    // } else if (name == "invariant") {
    //   assert(ci.arg_size() == 1 && "Unexpected operands to
    //   invariant.");
    //   Slice* S = getSlice(ci.getArgOperand(0));
    //   emit(Stmt::assert_(S->getBoogieExpression(naming,rep)));

  } else {
    emit(rep->call(f, ci));
  }

  if (f->isDeclaration()) {
    std::string name = naming->get(*f);
    if (!EXTERNAL_PROC_IGNORE.match(name) && rep->isExternal(&ci))
      emit(Stmt::assume(Expr::fn(Naming::EXTERNAL_ADDR, rep->expr(&ci))));
  }

  if ((naming->get(*f).find("__SMACK") == 0 ||
       naming->get(*f).find("__VERIFIER") == 0) &&
      !f->getReturnType()->isVoidTy()) {
    emit(recordProcedureCall(
        &ci, {Attr::attr("cexpr", "smack:ext:" + naming->get(*f))}));
  }
}

void SmackInstGenerator::visitCallBrInst(llvm::CallBrInst &cbi) {
  processInstruction(cbi);
  SmackWarnings::warnApproximate("callbr instruction " + i2s(cbi), currBlock,
                                 &cbi);
  emit(Stmt::skip());
}

bool isSourceLoc(const Stmt *stmt) {
  return (stmt->getKind() == Stmt::ASSUME &&
          (llvm::cast<const AssumeStmt>(stmt))->hasAttr("sourceloc")) ||
         (stmt->getKind() == Stmt::CALL);
}

void SmackInstGenerator::visitDbgDeclareInst(llvm::DbgDeclareInst &DDI) {
  processInstruction(DDI);

  if (SmackOptions::SourceLocSymbols && !DDI.isUndef() &&
      DDI.getExpression()->getNumElements() == 0) {
    const DILocalVariable *Var = DDI.getVariable();
    rememberSourceExpr(DDI.getAddress(),
                       {Var->getName().str(), Var->getType(), true, false});
  }

  // Preserve the previous llvm.dbg.declare translation.
  emit(Stmt::skip());
}

void SmackInstGenerator::visitDbgValueInst(llvm::DbgValueInst &dvi) {
  processInstruction(dvi);

  if (SmackOptions::SourceLocSymbols) {
    Value *V = dvi.getValue();
    const llvm::DILocalVariable *var = dvi.getVariable();
    if (V && !dvi.isUndef() && dvi.getExpression()->getNumElements() == 0)
      rememberSourceExpr(V,
                         {var->getName().str(), var->getType(), false, false});
    // if (V && !V->getType()->isPointerTy() && !llvm::isa<ConstantInt>(V)) {
    if (V && !V->getType()->isPointerTy()) {
      // if (currBlock->begin() != currBlock->end()
      //&& currBlock->getStatements().back()->getKind() == Stmt::ASSUME) {
      //    && isSourceLoc(currBlock->getStatements().back())) {
      // assert(&*currInst == &dvi && "Current Instruction mismatch!");
      auto currInst = std::prev(nextInst);
      if (currInst != dvi.getParent()->begin()) {
        const Instruction &pi = *std::prev(currInst);
        V = V->stripPointerCastsAndAliases();
        if (!llvm::isa<const PHINode>(&pi) &&
            V == llvm::dyn_cast<const Value>(&pi))
          emit(recordProcedureCall(
              V, {Attr::attr("cexpr", var->getName().str())}));
      }
      Function *F = dvi.getFunction();
      for (auto &arg : F->args()) {
        if (&arg == V && var->getScope() == F->getMetadata("dbg")) {
          emit(recordProcedureCall(
              V, {Attr::attr("cexpr", naming->get(*F) +
                                          ":arg:" + var->getName().str())}));
          break;
        }
      }
    }
  }
}

void SmackInstGenerator::visitLandingPadInst(llvm::LandingPadInst &lpi) {
  processInstruction(lpi);
  // TODO what exactly!?
  const Expr *lp = rep->expr(&lpi);
  if (lpi.getType()->isAggregateType()) {
    emit(Stmt::havoc(lp));
    if (carriesExceptionPointer(lpi.getType()))
      emit(Stmt::assign(Expr::field(lp, SmackRep::aggregateField(0)),
                        Expr::id(Naming::EXN_VAL_VAR)));
  } else
    emit(Stmt::assign(lp, Expr::id(Naming::EXN_VAL_VAR)));
  if (lpi.isCleanup())
    emit(Stmt::assign(Expr::id(Naming::EXN_VAR), Expr::lit(false)));
  SmackWarnings::warnApproximate("landingpad clauses", currBlock, &lpi);
}

/******************************************************************************/
/*                  INTRINSIC                    FUNCTIONS                    */
/******************************************************************************/

void SmackInstGenerator::visitMemCpyInst(llvm::MemCpyInst &mci) {
  processInstruction(mci);
  emit(rep->memcpy(mci));
}

void SmackInstGenerator::visitMemSetInst(llvm::MemSetInst &msi) {
  processInstruction(msi);
  emit(rep->memset(msi));
}

void SmackInstGenerator::visitIntrinsicInst(llvm::IntrinsicInst &ii) {
  processInstruction(ii);

  //(CallInst -> Void) -> [Flags] -> (CallInst -> Void)
  static const auto conditionalModel =
      [this](std::function<void(CallInst *)> modelGenFunc,
             std::initializer_list<const cl::opt<bool> *> requiredFlags,
             SmackWarnings::FlagRelation rel =
                 SmackWarnings::FlagRelation::And) {
        auto unsetFlags = SmackWarnings::getUnsetFlags(requiredFlags);
        auto satisfied = SmackWarnings::isSatisfied(requiredFlags, rel);
        return [this, unsetFlags, modelGenFunc, satisfied, rel](CallInst *ci) {
          if (satisfied)
            modelGenFunc(ci);
          else {
            SmackWarnings::warnOverApproximate(
                "call to " + ci->getCalledFunction()->getName().str(),
                unsetFlags, currBlock, ci, rel);
            emit(rep->call(ci->getCalledFunction(), *ci));
          }
        };
      };

  // Optionally generate a boogie assume statement from assume statements in
  // LLVM. Currently this behavior is experimental and must be enabled by
  // passing the -llvm-assumes flag. The default behavior of this
  // function is to ignore the assume statement, specified by the "none"
  // argument. If the check argument is given, an additional assertion is
  // generated to check the validity of the assumption.
  static const auto assume = [this](CallInst *ci) {
    if (SmackOptions::LLVMAssumes != LLVMAssumeType::none) {
      auto arg = rep->expr(ci->getArgOperand(0));
      auto llvmTrue =
          SmackOptions::BitPrecise ? Expr::lit(1, 1) : Expr::lit(1LL);
      auto chkStmt = Expr::eq(arg, llvmTrue);
      if (SmackOptions::LLVMAssumes == LLVMAssumeType::check &&
          SmackOptions::shouldCheckFunction(ci->getFunction()->getName()))
        emit(Stmt::assert_(chkStmt));
      else
        emit(Stmt::assume(chkStmt));
    } else {
      // Skip assume statements
      return;
    }
  };

  static const auto f16UpCast = conditionalModel(
      [this](CallInst *ci) {
        // translation: $f := $fpext.bvhalf.*($rmode, $bitcast.bv16.bvhalf($i));
        auto argT = rep->type(ci->getArgOperand(0)->getType());
        auto retT = rep->type(ci->getFunctionType()->getReturnType());
        emit(Stmt::assign(
            rep->expr(ci),
            Expr::fn(
                indexedName("$fpext", {Naming::HALF_TYPE, retT}),
                {Expr::id(Naming::RMODE_VAR),
                 Expr::fn(indexedName("$bitcast", {argT, Naming::HALF_TYPE}),
                          rep->expr(ci->getArgOperand(0)))})));
      },
      {&SmackOptions::FloatEnabled, &SmackOptions::BitPrecise});

  static const auto f16DownCast = conditionalModel(
      [this](CallInst *ci) {
        // translation: assume($bitcast.bv16.bvhalf($i) ==
        // $fptrunc.bvfloat.bvhalf($rmode, $f));
        auto argT = rep->type(ci->getArgOperand(0)->getType());
        auto retT = rep->type(ci->getFunctionType()->getReturnType());
        emit(Stmt::assume(Expr::eq(
            Expr::fn(indexedName("$fptrunc", {argT, Naming::HALF_TYPE}),
                     Expr::id(Naming::RMODE_VAR),
                     rep->expr(ci->getArgOperand(0))),
            Expr::fn(indexedName("$bitcast", {retT, Naming::HALF_TYPE}),
                     rep->expr(ci)))));
      },
      {&SmackOptions::FloatEnabled, &SmackOptions::BitPrecise});

  static const auto fma = conditionalModel(
      [this](CallInst *ci) {
        emit(Stmt::assign(
            rep->expr(ci),
            Expr::fn(indexedName(
                         "$fma",
                         {rep->type(ci->getFunctionType()->getReturnType())}),
                     rep->expr(ci->getArgOperand(0)),
                     rep->expr(ci->getArgOperand(1)),
                     rep->expr(ci->getArgOperand(2)))));
      },
      {&SmackOptions::FloatEnabled});

  static const auto bitreverse = [this](Value *arg) {
    auto width = arg->getType()->getIntegerBitWidth();
    auto var = rep->expr(arg);

    // Swap the bits to the right and left of the middle
    const Expr *body;
    if (width % 2 == 0) {
      body = Expr::bvConcat(Expr::bvExtract(var, width / 2, width / 2 - 1),
                            Expr::bvExtract(var, width / 2 + 1, width / 2));
    } else {
      body = Expr::bvExtract(var, width / 2 + 1, width / 2);
    }
    // Swap the bits to the right and the left of the already swapped portion.
    unsigned offset = width & 1;
    for (unsigned i = width % 2 == 0 ? 1 : 0; i < width / 2; ++i) {
      body = Expr::bvConcat(
          Expr::bvConcat(Expr::bvExtract(var, width / 2 - i, width / 2 - i - 1),
                         body),
          Expr::bvExtract(var, width / 2 + i + 1 + offset,
                          width / 2 + i + offset));
    }
    return body;
  };

  static const auto bswap = [this](Value *arg) {
    auto width = arg->getType()->getIntegerBitWidth();
    auto var = rep->expr(arg);

    // Swap the bytes to the right and left of the middle
    const Expr *body =
        Expr::bvConcat(Expr::bvExtract(var, width / 2, width / 2 - 8),
                       Expr::bvExtract(var, width / 2 + 8, width / 2));

    // Swap the bytes to the right and the left of the already swapped portion.
    for (unsigned i = 8; i < width / 2; i += 8) {
      body = Expr::bvConcat(
          Expr::bvConcat(Expr::bvExtract(var, width / 2 - i, width / 2 - i - 8),
                         body),
          Expr::bvExtract(var, width / 2 + i + 8, width / 2 + i));
    }
    return body;
  };

  // Swap the bytes: extracts and concatenations of a bit-vector, or with the
  // integer encoding each byte taken with division and remainder
  static const auto bswapModel = conditionalModel(
      [this](CallInst *ci) {
        Value *arg = ci->getArgOperand(0);
        if (SmackOptions::BitPrecise) {
          emit(Stmt::assign(rep->expr(ci), bswap(arg)));
          return;
        }
        auto width = arg->getType()->getIntegerBitWidth();
        auto var = rep->expr(arg);
        auto type = rep->type(arg->getType());
        auto pow2 = [](unsigned n) {
          return Expr::lit(
              llvm::toString(APInt::getOneBitSet(n + 1, n), 10, false), 0);
        };
        const Expr *body = nullptr;
        for (unsigned i = 0; i < width; i += 8) {
          // the byte at bit i moves to bit width - 8 - i
          auto byte = Expr::fn(
              indexedName("$urem", {type}),
              Expr::fn(indexedName("$udiv", {type}), var, pow2(i)), pow2(8));
          auto moved =
              Expr::fn(indexedName("$mul", {type}), byte, pow2(width - 8 - i));
          body =
              body ? Expr::fn(indexedName("$add", {type}), body, moved) : moved;
        }
        emit(Stmt::assign(rep->expr(ci), body));
      },
      {&SmackOptions::BitPrecise, &SmackOptions::RewriteBitwiseOps},
      SmackWarnings::FlagRelation::Or);

  // Count leading zeros
  static const auto ctlz = conditionalModel(
      [this](CallInst *ci) {
        auto width = ci->getArgOperand(0)->getType()->getIntegerBitWidth();
        auto var = rep->expr(ci->getArgOperand(0));

        // e.g., if v[32:31] == 1 then 0bv32 else if v[31:30] == 1 then 1bv32
        // else
        // ... else if v[1:0] == 1 then 31bv32 else 32bv32
        const Expr *body = Expr::lit(width, width);
        for (unsigned i = 0; i < width; ++i) {
          body = Expr::ifThenElse(
              Expr::eq(Expr::bvExtract(var, i + 1, i), Expr::lit(1, 1)),
              Expr::lit(width - i - 1, width), body);
        }

        // Handle the is_zero_undef case, i.e. if the flag is set and the
        // argument
        // is zero, then the result is undefined.
        auto isZeroUndef = rep->expr(ci->getArgOperand(1));
        body =
            Expr::ifThenElse(Expr::and_(Expr::eq(isZeroUndef, Expr::lit(1, 1)),
                                        Expr::eq(var, Expr::lit(0, width))),
                             rep->expr(ci), // The result is undefined
                             body);
        emit(Stmt::havoc(rep->expr(ci)));
        emit(Stmt::assign(rep->expr(ci), body));
      },
      {&SmackOptions::BitPrecise});

  // Count trailing zeros
  static const auto cttz = conditionalModel(
      [this](CallInst *ci) {
        auto width = ci->getArgOperand(0)->getType()->getIntegerBitWidth();
        auto arg = rep->expr(ci->getArgOperand(0));

        // e.g., if v[1:0] == 1 then 0bv32 else if v[2:1] == 1 then 1bv32 else
        // ... else if v[32:31] == 1 then 31bv32 else 32bv32
        const Expr *body = Expr::lit(width, width);
        for (unsigned i = width; i > 0; --i) {
          body = Expr::ifThenElse(
              Expr::eq(Expr::bvExtract(arg, i, i - 1), Expr::lit(1, 1)),
              Expr::lit(i - 1, width), body);
        }

        // Handle the is_zero_undef case, i.e. if the flag is set and the
        // argument
        // is zero, then the result is undefined.
        auto isZeroUndef = rep->expr(ci->getArgOperand(1));
        body =
            Expr::ifThenElse(Expr::and_(Expr::eq(isZeroUndef, Expr::lit(1, 1)),
                                        Expr::eq(arg, Expr::lit(0, width))),
                             rep->expr(ci), // The result is undefined
                             body);
        emit(Stmt::havoc(rep->expr(ci)));
        emit(Stmt::assign(rep->expr(ci), body));
      },
      {&SmackOptions::BitPrecise});

  // Count the population of 1s in a bv
  static const auto ctpop = conditionalModel(
      [this](CallInst *ci) {
        Value *arg = ci->getArgOperand(0);
        auto width = arg->getType()->getIntegerBitWidth();
        auto var = rep->expr(arg);
        auto type = rep->type(arg->getType());
        const Expr *body =
            SmackOptions::BitPrecise ? Expr::lit(0, width) : Expr::lit(0ull);

        if (SmackOptions::BitPrecise) { // Bitvector mode
          for (unsigned i = 0; i < width; ++i) {
            body = Expr::fn(indexedName("$add", {type}),
                            Expr::fn(indexedName("$zext", {"bv1", type}),
                                     Expr::bvExtract(var, i + 1, i)),
                            body);
          }
        } else { // Otherwise, try with the integer encoding
          for (unsigned i = 0; i < width; ++i) {
            auto quotient =
                Expr::fn(indexedName("$udiv", {type}), var,
                         Expr::lit((unsigned long long)(1ull << i)));
            auto remainder = Expr::fn(indexedName("$urem", {type}), quotient,
                                      Expr::lit(2ull));
            body = Expr::fn(indexedName("$add", {type}), remainder, body);
          }
        }
        emit(Stmt::assign(rep->expr(ci), body));
      },
      {&SmackOptions::BitPrecise, &SmackOptions::RewriteBitwiseOps},
      SmackWarnings::FlagRelation::Or);

  static const auto assignBvExpr =
      [this](std::function<const Expr *(Value *)> exprGenFunc) {
        return conditionalModel(
            [this, exprGenFunc](CallInst *ci) {
              emit(Stmt::assign(rep->expr(ci),
                                exprGenFunc(ci->getArgOperand(0))));
            },
            {&SmackOptions::BitPrecise});
      };

  static const auto assignUnFPFuncApp = [this](std::string fnBase) {
    return conditionalModel(
        [this, fnBase](CallInst *ci) {
          // translation: $res := $<func>.bv*($arg1);
          emit(Stmt::assign(
              rep->expr(ci),
              Expr::fn(
                  indexedName(fnBase,
                              {rep->type(ci->getArgOperand(0)->getType())}),
                  rep->expr(ci->getArgOperand(0)))));
        },
        {&SmackOptions::FloatEnabled});
  };

  static const auto assignBinFPFuncApp = [this](std::string fnBase) {
    return conditionalModel(
        [this, fnBase](CallInst *ci) {
          // translation: $res := $<func>.bv*($arg1, $arg2);
          emit(Stmt::assign(
              rep->expr(ci),
              Expr::fn(indexedName(
                           fnBase,
                           {rep->type(ci->getFunctionType()->getReturnType())}),
                       {rep->expr(ci->getArgOperand(0)),
                        rep->expr(ci->getArgOperand(1))})));
        },
        {&SmackOptions::FloatEnabled});
  };

  static const auto copysign = conditionalModel(
      [this](CallInst *ci) {
        // translation:
        //   if !$isnan.bv*($arg2) {
        //     $res := ite($isnegative.bv*($arg1) !=
        //                 $isnegative.bv*($arg2),
        //                 $fneg.bv*($arg1), $arg1);
        //   }
        // SMT-LIB has a single NaN value, while C permits NaNs with either
        // sign. When $arg2 is NaN, overapproximate the result sign instead
        // of treating $isnegative.bv*($arg2) as precise.
        auto type = rep->type(ci->getFunctionType()->getReturnType());
        auto boolType = Naming::BOOL_TYPE;
        auto x = rep->expr(ci->getArgOperand(0));
        auto y = rep->expr(ci->getArgOperand(1));
        auto result = rep->expr(ci);
        auto isNegFn = indexedName("$isnegative", {type, boolType});
        auto isNanFn = indexedName("$isnan", {type, boolType});
        auto negX = Expr::fn(indexedName("$fneg", {type}), x);
        auto signDiff = Expr::neq(Expr::fn(isNegFn, x), Expr::fn(isNegFn, y));
        auto precise = Expr::ifThenElse(signDiff, negX, x);
        auto isNanX = Expr::fn(isNanFn, x);
        auto isNanY = Expr::fn(isNanFn, y);
        auto isNanResult = Expr::fn(isNanFn, result);
        auto nanSignResult = Expr::ifThenElse(
            isNanX, isNanResult,
            Expr::or_(Expr::eq(result, x), Expr::eq(result, negX)));
        emit(Stmt::havoc(result));
        emit(Stmt::assume(Expr::ifThenElse(isNanY, nanSignResult,
                                           Expr::eq(result, precise))));
      },
      {&SmackOptions::FloatEnabled});

  // Expr* -> (CallInst -> Void)
  static const auto assignRoundFPFuncApp = [this](const Expr *rMode) {
    return conditionalModel(
        [this, rMode](CallInst *ci) {
          emit(Stmt::assign(
              rep->expr(ci),
              Expr::fn(indexedName(
                           "$round",
                           {rep->type(ci->getFunctionType()->getReturnType())}),
                       {rMode, rep->expr(ci->getArgOperand(0))})));
        },
        {&SmackOptions::FloatEnabled});
  };

  static const auto identity = [this](CallInst *ci) {
    // translation: $res := $arg1
    Value *val = ci->getArgOperand(0);
    emit(Stmt::assign(rep->expr(ci), rep->expr(val)));
  };

  static const auto ignore = [this](CallInst *ci) { emit(Stmt::skip()); };

  // TODO: these functions is consistent with the implementations in math.c,
  // meaning we can use __builtin_* to implement math.c which is mostly
  // modeled using __SMACK_code.

  static const std::map<llvm::Intrinsic::ID, std::function<void(CallInst *)>>
      stmtMap{
          {llvm::Intrinsic::assume, assume},
          {llvm::Intrinsic::bitreverse, assignBvExpr(bitreverse)},
          {llvm::Intrinsic::bswap, bswapModel},
          {llvm::Intrinsic::convert_from_fp16, f16UpCast},
          {llvm::Intrinsic::convert_to_fp16, f16DownCast},
          {llvm::Intrinsic::ctlz, ctlz},
          {llvm::Intrinsic::ctpop, ctpop},
          {llvm::Intrinsic::cttz, cttz},
          {llvm::Intrinsic::dbg_label, ignore},
          {llvm::Intrinsic::copysign, copysign},
          {llvm::Intrinsic::expect, identity},
          {llvm::Intrinsic::fabs, assignUnFPFuncApp("$abs")},
          {llvm::Intrinsic::fma, fma},
          {llvm::Intrinsic::sqrt, assignUnFPFuncApp("$sqrt")},
          {llvm::Intrinsic::maxnum, assignBinFPFuncApp("$max")},
          {llvm::Intrinsic::minnum, assignBinFPFuncApp("$min")},
          {llvm::Intrinsic::ceil,
           assignRoundFPFuncApp(Expr::lit(RModeKind::RTP))},
          {llvm::Intrinsic::floor,
           assignRoundFPFuncApp(Expr::lit(RModeKind::RTN))},
          {llvm::Intrinsic::nearbyint,
           assignRoundFPFuncApp(Expr::id(Naming::RMODE_VAR))},
          {llvm::Intrinsic::rint,
           assignRoundFPFuncApp(Expr::id(Naming::RMODE_VAR))},
          {llvm::Intrinsic::round,
           assignRoundFPFuncApp(Expr::lit(RModeKind::RNA))},
          {llvm::Intrinsic::trunc,
           assignRoundFPFuncApp(Expr::lit(RModeKind::RTZ))}
          // TODO: in future versions, there may be intrinsics that round floats
          // to integers like lround
      };

  auto it = stmtMap.find(ii.getIntrinsicID());
  if (it != stmtMap.end())
    it->second(&ii);
  else if (ii.getCalledFunction()->getName().startswith(
               "llvm.experimental.constrained.")) {
    SmackWarnings::warnApproximate(ii.getCalledFunction()->getName().str(),
                                   currBlock, &ii);
    if (!ii.getType()->isVoidTy())
      emit(Stmt::havoc(rep->expr(&ii)));
    else
      emit(Stmt::skip());
  } else if (ii.getIntrinsicID() ==
             llvm::Intrinsic::experimental_noalias_scope_decl) {
    // Ignore this function as we cannot handle arguments of metadata type.
  } else {
    SmackWarnings::warnApproximate(ii.getCalledFunction()->getName().str(),
                                   currBlock, &ii);
    emit(rep->call(ii.getCalledFunction(), ii));
  }
}

} // namespace smack
