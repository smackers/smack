//
// This file is distributed under the MIT License. See LICENSE for details.
//
#ifndef SMACKREP_H
#define SMACKREP_H

// LLVM 14's SmallVector.h, which SmallString.h includes, uses uint64_t
// without including <cstdint>; libstdc++ 13 and later no longer provide it
// through other headers. This block must stay ahead of the LLVM includes.
#include <cstdint>

#include "llvm/ADT/Optional.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/GetElementPtrTypeIterator.h"
#include "llvm/IR/InstVisitor.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/Support/GraphWriter.h"
#include "llvm/Support/Regex.h"
#include <list>
#include <map>
#include <set>
#include <sstream>
#include <vector>

namespace smack {

class Naming;
class Program;
class Decl;
class ProcDecl;
class Stmt;
class Expr;
class Regions;
class Attr;

using llvm::Regex;
using llvm::SmallVector;
using llvm::StringRef;

std::string indexedName(std::string name,
                        std::initializer_list<std::string> idxs);
std::string indexedName(std::string name, std::initializer_list<unsigned> idxs);

class SmackRep {
  friend class VectorOperations;
  friend class Prelude;
  friend struct PtrOpGen;
  friend struct IntOpGen;
  friend struct TypeDeclGen;
  friend struct ConstDeclGen;
  friend struct MemDeclGen;

protected:
  // --summarize-loops: while a value is bound, `expr` gives this expression
  // instead of the value's variable.
  std::map<const llvm::Value *, const Expr *> bound;
  const llvm::DataLayout *targetData;
  Naming *naming;
  Program *program;
  Regions *regions;
  std::vector<std::string> bplGlobals;
  std::map<const llvm::Value *, unsigned> globalAllocations;

  long long globalsOffset;
  long long externsOffset;
  unsigned uniqueFpNum;
  unsigned ptrSizeInBits;

  std::vector<std::string> initFuncs;
  std::map<std::string, Decl *> auxDecls;
  // --summarize-loops: the memory regions that a summarized search loop
  // walks, and the regions that are copied into them.
  std::set<unsigned> searched;

public:
  SmackRep(const llvm::DataLayout *L, Naming *N, Program *P, Regions *R);
  Program *getProgram() { return program; }

private:
  unsigned storageSize(llvm::Type *T);
  unsigned offset(llvm::ArrayType *T, unsigned idx);
  unsigned offset(llvm::StructType *T, unsigned idx);

  const Expr *pa(const Expr *base, long long index, unsigned size);
  const Expr *pa(const Expr *base, const Expr *index, unsigned size);
  const Expr *pa(const Expr *base, unsigned long long offset);
  const Expr *pa(const Expr *base, const Expr *index, const Expr *size);
  const Expr *pa(const Expr *base, const Expr *offset);

  const Expr *bitConversion(const Expr *e, bool src, bool dst);
  const Expr *pointerToInteger(const Expr *e, unsigned width);
  const Expr *integerToPointer(const Expr *e, unsigned width);

  std::string opName(const std::string &operation,
                     std::initializer_list<unsigned> types);

  const Stmt *store(unsigned R, const llvm::Type *T, const Expr *P,
                    const Expr *V);

  const Expr *cast(unsigned opcode, const llvm::Value *v, const llvm::Type *t);
  bool isFpArithOp(unsigned opcode);
  const Expr *bop(unsigned opcode, const llvm::Value *lhs,
                  const llvm::Value *rhs, const llvm::Type *t,
                  bool isUnsigned = false);
  const Expr *uop(const llvm::Value *op);
  const Expr *cmp(unsigned predicate, const llvm::Value *lhs,
                  const llvm::Value *rhs, bool isUnsigned);
  const Expr *select(const llvm::Value *condVal, const llvm::Value *trueVal,
                     const llvm::Value *falseVal);

  std::string procName(const llvm::User &U);
  std::string procName(llvm::Function *F, const llvm::User &U);
  std::string procName(llvm::Function *F, std::list<const llvm::Type *> types);

  unsigned getIntSize(const llvm::Value *v);
  unsigned getIntSize(const llvm::Type *t);
  unsigned getSize(llvm::Type *t);

  std::string pointerType();
  std::string intType(unsigned width);
  std::string vectorType(int n, llvm::Type *T);
  std::string aggregateType(const llvm::Type *T);
  const Expr *aggregateValue(const llvm::Type *T,
                             std::list<const llvm::Value *> elements);

  unsigned numElements(const llvm::Constant *v);

  void intrinsicSummary(const std::string &fn, const std::string &type,
                        const std::string &params, const std::string &qid,
                        const std::string &value);
  Decl *memcpyProc(std::string type,
                   unsigned length = std::numeric_limits<unsigned>::max());
  Decl *memsetProc(std::string type,
                   unsigned length = std::numeric_limits<unsigned>::max());

  bool isUnsafeFloatAccess(const llvm::Type *elemTy,
                           const llvm::Type *resultTy);
  void addAllocSizeAttr(const llvm::GlobalVariable *,
                        std::list<const Attr *> &);

public:
  std::string ptrOffset(unsigned offset);
  const Expr *pointerLit(unsigned v) {
    return pointerLit((unsigned long long)v);
  }
  const Expr *pointerLit(unsigned long long v);
  const Expr *pointerLit(long long v);
  const Expr *integerLit(unsigned v, unsigned width) {
    return integerLit((unsigned long long)v, width);
  }
  const Expr *integerLit(unsigned long long v, unsigned width);
  const Expr *integerLit(long long v, unsigned width);

  std::string type(const llvm::Type *t);
  std::string type(const llvm::Value *v);
  // The constructor and the field names of the datatype of an aggregate value
  std::string aggregateConstructor(const llvm::Type *T);
  static std::string aggregateField(unsigned idx);

  const Expr *lit(const llvm::Value *v, bool isUnsigned = false,
                  bool isUnsignedInst = false);
  const Expr *lit(const llvm::Value *v, unsigned flag);

  const Expr *ptrArith(const llvm::GetElementPtrInst *I);
  const Expr *ptrArith(const llvm::ConstantExpr *CE);
  const Expr *
  ptrArith(const llvm::Value *p,
           std::vector<std::pair<llvm::Value *, llvm::gep_type_iterator>> args);

  const Expr *expr(const llvm::Value *v, bool isConstIntUnsigned = false,
                   bool isUnsignedInst = false);

  const Expr *cast(const llvm::Instruction *I);
  const Expr *cast(const llvm::ConstantExpr *CE);

  bool isBitwiseOp(llvm::Instruction *I);
  // A statement for the instruction when --rewrite-bitwise-ops models it
  llvm::Optional<const Stmt *> bitwiseCall(const llvm::BinaryOperator *BO);
  llvm::Optional<const Stmt *> shift(const llvm::BinaryOperator *BO);
  bool isFpArithOp(llvm::Instruction *I);

  const Expr *bop(const llvm::BinaryOperator *BO);
  const Expr *bop(const llvm::ConstantExpr *CE);

  const Expr *uop(const llvm::UnaryOperator *UO);
  const Expr *uop(const llvm::ConstantExpr *CE);

  const Expr *cmp(const llvm::CmpInst *I);
  const Expr *cmp(const llvm::ConstantExpr *CE);

  const Expr *select(const llvm::SelectInst *I);
  const Expr *select(const llvm::ConstantExpr *CE);

  const Expr *arg(llvm::Function *f, unsigned pos, llvm::Value *v);
  const Stmt *call(llvm::Function *f, const llvm::User &u);
  std::string code(llvm::CallInst &ci);

  // A store of __SMACK_static_init (--zero-init-lambdas): the bytes
  // [begin, end) of `global` that it initializes in memory region `region`.
  struct InitStore {
    const llvm::GlobalVariable *global;
    unsigned region;
    unsigned long long begin, end;
    bool zero;    // writes the zero that a fill of the region writes
    bool partial; // writes the first address of its bytes only
  };

  // A run of zeros that a fill writes (--zero-init-lambdas): `length` bytes
  // of `global` from byte `offset` on.
  struct ZeroRun {
    const llvm::GlobalVariable *global;
    unsigned long long offset, length;
  };

  const Stmt *alloca(llvm::AllocaInst &i);
  const Stmt *memcpy(const llvm::MemCpyInst &msi);
  const Stmt *memset(const llvm::MemSetInst &msi);
  bool initStore(const llvm::StoreInst &si, InitStore &S);
  const Stmt *zeroFill(unsigned R, const std::vector<ZeroRun> &runs);
  const Expr *load(const llvm::Value *P);
  const Stmt *store(const llvm::Value *P, const llvm::Value *V);

  const Stmt *scanNone(const llvm::CallInst &index, const llvm::CallInst &none);
  void findSearched(const llvm::Module &M);
  const Stmt *scanAt(const llvm::Value *P, unsigned long long offset);
  const Stmt *scanAt(unsigned region, const llvm::Value *P,
                     unsigned long long offset);
  const Stmt *store(const llvm::Value *P, const Expr *V);

  const Stmt *valueAnnotation(const llvm::CallInst &CI);
  const Stmt *returnValueAnnotation(const llvm::CallInst &CI);

  std::list<ProcDecl *> procedure(llvm::Function *F);
  ProcDecl *procedure(llvm::Function *F, llvm::CallInst *C);

  // used in Slicing
  unsigned getElementSize(const llvm::Value *v);

  std::string memReg(unsigned i);
  std::string memType(unsigned region);
  std::string memPath(unsigned region);
  std::string memPath(const llvm::Value *v);

  std::list<std::pair<std::string, std::string>> memoryMaps();

  // used in SmackInstGenerator
  std::string getString(const llvm::Value *v);
  bool isExternal(const llvm::Value *v);
  void addBplGlobal(std::string name);
  const Stmt *inverseFPCastAssume(const llvm::Value *src,
                                  const llvm::Type *destType);
  const Stmt *inverseFPCastAssume(const llvm::StoreInst *si);

  // used in SmackModuleGenerator
  std::list<Decl *> globalDecl(const llvm::GlobalValue *g,
                               bool allocate = true);
  void addInitFunc(const llvm::Function *f);
  Decl *getInitFuncs();
  const Expr *declareIsExternal(const Expr *e);

  bool isContractExpr(const llvm::Value *V) const;
  bool isContractExpr(const std::string S) const;

  void addAuxiliaryDeclaration(Decl *D);
  std::list<Decl *> auxiliaryDeclarations();
  std::string opName(const std::string &operation,
                     std::list<const llvm::Type *> types);
};
} // namespace smack

#endif // SMACKREP_H
