//
// This file is distributed under the MIT License. See LICENSE for details.
//
#ifndef SMACKINSTVISITOR_H
#define SMACKINSTVISITOR_H

#include "smack/SmackRep.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/IR/InstVisitor.h"
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>

namespace llvm {
class DIType;
}

namespace smack {

class Naming;
class Program;
class ProcDecl;
class Block;
class Stmt;
class Expr;
class Attr;

class SmackInstGenerator : public llvm::InstVisitor<SmackInstGenerator> {

private:
  struct SourceExpr {
    std::string name;
    const llvm::DIType *type;
    bool isAddress;
    bool isDerived;
  };

  llvm::LoopInfo &loops;
  SmackRep *rep;
  ProcDecl *proc;
  Naming *naming;

  Block *currBlock;
  llvm::BasicBlock::const_iterator nextInst;
  std::map<const llvm::BasicBlock *, Block *> blockMap;
  std::map<const llvm::Value *, std::vector<SourceExpr>> sourceExprs;

  Block *createBlock();
  Block *getBlock(llvm::BasicBlock *bb);

  void generatePhiAssigns(llvm::Instruction &i);
  void generateGotoStmts(
      llvm::Instruction &i,
      std::vector<std::pair<const Expr *, llvm::BasicBlock *>> target);
  void processInstruction(llvm::Instruction &i);
  void nameInstruction(llvm::Instruction &i);
  void annotate(llvm::Instruction &i, Block *b);

  void rememberSourceExpr(const llvm::Value *v, const SourceExpr &expr);
  const std::vector<SourceExpr> *findSourceExprs(const llvm::Value *v) const;
  std::vector<SourceExpr> sourceLValues(const llvm::Value *pointer) const;
  void rememberLoadSourceExpr(llvm::LoadInst &i,
                              const std::vector<SourceExpr> &lvalues);
  void rememberGEPSourceExpr(llvm::GetElementPtrInst &i);
  void rememberCastSourceExpr(llvm::CastInst &i);
  void recordDerivedLValues(const std::vector<SourceExpr> &lvalues,
                            const llvm::Value *value);
  void recordSourceLValues(const llvm::Value *pointer,
                           const llvm::Value *value);

  const Stmt *recordProcedureCall(const llvm::Value *V,
                                  std::list<const Attr *> attrs);

  // --zero-init-lambdas, in __SMACK_static_init: the runs of zeros still to
  // write per memory region, and the zero stores that they replace.
  typedef std::pair<const llvm::GlobalVariable *, unsigned> InitTarget;
  std::map<unsigned, std::vector<SmackRep::ZeroRun>> zeroFills;
  std::set<const llvm::StoreInst *> zeroFilled;
  bool zeroFillsPlanned = false;
  void planZeroFills(const llvm::Function &F);
  bool zeroInitialized(llvm::StoreInst &si);

  // --summarize-loops: the instructions of a search loop's assumption, up to
  // this one, become one quantified assume and are not visited.
  const llvm::Instruction *skipTo = nullptr;
  void scanNone(llvm::CallInst &index);

public:
  void emit(const Stmt *s);
  using llvm::InstVisitor<SmackInstGenerator>::visit;
  void visit(llvm::Instruction &I);

public:
  SmackInstGenerator(llvm::LoopInfo &LI, SmackRep *R, ProcDecl *P, Naming *N)
      : loops(LI), rep(R), proc(P), naming(N) {}

  void visitBasicBlock(llvm::BasicBlock &bb);
  void visitInstruction(llvm::Instruction &i);

  void visitReturnInst(llvm::ReturnInst &i);
  void visitBranchInst(llvm::BranchInst &i);
  void visitSwitchInst(llvm::SwitchInst &i);
  // TODO implement indirectbr
  void visitInvokeInst(llvm::InvokeInst &i);
  void visitResumeInst(llvm::ResumeInst &i);
  void visitUnreachableInst(llvm::UnreachableInst &i);

  void visitBinaryOperator(llvm::BinaryOperator &I);
  void visitUnaryOperator(llvm::UnaryOperator &I);

  void visitExtractElementInst(llvm::ExtractElementInst &I);
  void visitInsertElementInst(llvm::InsertElementInst &I);
  void visitShuffleVectorInst(llvm::ShuffleVectorInst &I);

  void visitExtractValueInst(llvm::ExtractValueInst &i);
  void visitInsertValueInst(llvm::InsertValueInst &i);

  void visitAllocaInst(llvm::AllocaInst &i);
  void visitLoadInst(llvm::LoadInst &i);
  void visitStoreInst(llvm::StoreInst &i);
  // TODO implement fence
  void visitAtomicCmpXchgInst(llvm::AtomicCmpXchgInst &i);
  void visitAtomicRMWInst(llvm::AtomicRMWInst &i);
  void visitGetElementPtrInst(llvm::GetElementPtrInst &i);

  void visitCastInst(llvm::CastInst &I);
  void visitCmpInst(llvm::CmpInst &I);

  void visitPHINode(llvm::PHINode &i);
  void visitSelectInst(llvm::SelectInst &i);
  void visitCallInst(llvm::CallInst &i);
  void visitCallBrInst(llvm::CallBrInst &i);
  void visitDbgDeclareInst(llvm::DbgDeclareInst &i);
  void visitDbgValueInst(llvm::DbgValueInst &i);
  // TODO implement va_arg
  void visitLandingPadInst(llvm::LandingPadInst &i);

  void visitMemCpyInst(llvm::MemCpyInst &i);
  void visitMemSetInst(llvm::MemSetInst &i);
  void visitIntrinsicInst(llvm::IntrinsicInst &i);
};
} // namespace smack

#endif // SMACKINSTVISITOR_H
