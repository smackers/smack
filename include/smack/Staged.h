//
// This file is distributed under the MIT License. See LICENSE for details.
//
#ifndef STAGED_H
#define STAGED_H

#include "smack/BoogieAst.h"
#include "llvm/ADT/APInt.h"
#include "llvm/ADT/Optional.h"
#include <string>

namespace smack {

// An integer of the Boogie program SMACK generates, known at one of two
// stages: statically, while SMACK runs, or dynamically, only in the
// generated program. Every value has its Boogie term; a static one also has
// its value, and its term is that literal. The operations below compute
// static operands in C++ and build Boogie for dynamic ones. A model written
// once over these values therefore gives its general Boogie definition when
// its inputs are dynamic, and the partially evaluated term when some of them
// are literals.
class Staged {
public:
  // Wide enough for the product of two values below 2^257.
  static constexpr unsigned BITS = 520;

private:
  llvm::Optional<llvm::APInt> val;
  const Expr *term;

  static const Expr *literal(const llvm::APInt &v) {
    if (v.isNegative())
      return new BinExpr(BinExpr::Minus, Expr::lit(0ULL),
                         new IntLit(llvm::toString(-v, 10, false)));
    return new IntLit(llvm::toString(v, 10, false));
  }

public:
  Staged(const Expr *e) : term(e) {}
  explicit Staged(const llvm::APInt &v) : val(v), term(literal(v)) {}
  static Staged num(int64_t n) { return Staged(llvm::APInt(BITS, n, true)); }
  static Staged pow2(unsigned k) {
    return Staged(llvm::APInt::getOneBitSet(BITS, k));
  }
  // An LLVM constant read as unsigned.
  static Staged unsignedOf(const llvm::APInt &v) {
    return Staged(v.zextOrTrunc(BITS));
  }

  bool isStatic() const { return val.hasValue(); }
  const llvm::APInt &value() const { return *val; }
  const Expr *expr() const { return term; }
};

class StagedBool {
  llvm::Optional<bool> val;
  const Expr *term;

public:
  StagedBool(bool b) : val(b), term(Expr::lit(b)) {}
  StagedBool(const Expr *e) : term(e) {}
  bool isStatic() const { return val.hasValue(); }
  bool value() const { return *val; }
  const Expr *expr() const { return term; }
};

// The integer operations of one Boogie type. Boogie's AST prints Div and Mod
// as / and %, which Boogie rejects on integers, so they go through the
// prelude's $idiv and $smod for that type.
class StagedOps {
  std::string modName, divName;

public:
  StagedOps(std::string mod, std::string div) : modName(mod), divName(div) {}

  Staged mul(const Staged &a, const Staged &b) const {
    if (a.isStatic() && b.isStatic())
      return Staged(a.value() * b.value());
    return new BinExpr(BinExpr::Times, a.expr(), b.expr());
  }
  Staged sub(const Staged &a, const Staged &b) const {
    if (a.isStatic() && b.isStatic())
      return Staged(a.value() - b.value());
    return new BinExpr(BinExpr::Minus, a.expr(), b.expr());
  }
  // Boogie's mod and div for a positive divisor: the remainder lies in
  // [0, b) and the quotient rounds down.
  Staged mod(const Staged &a, const Staged &b) const {
    if (a.isStatic() && b.isStatic()) {
      llvm::APInt r = a.value().srem(b.value());
      return Staged(r.isNegative() ? r + b.value() : r);
    }
    return Expr::fn(modName, a.expr(), b.expr());
  }
  Staged div(const Staged &a, const Staged &b) const {
    if (a.isStatic() && b.isStatic()) {
      llvm::APInt q = a.value().sdiv(b.value());
      return Staged(a.value().srem(b.value()).isNegative() ? q - 1 : q);
    }
    return Expr::fn(divName, a.expr(), b.expr());
  }
  StagedBool eq(const Staged &a, const Staged &b) const {
    if (a.isStatic() && b.isStatic())
      return a.value() == b.value();
    return Expr::eq(a.expr(), b.expr());
  }
  StagedBool gte(const Staged &a, const Staged &b) const {
    if (a.isStatic() && b.isStatic())
      return a.value().sge(b.value());
    return new BinExpr(BinExpr::Gte, a.expr(), b.expr());
  }
  // The branches are thunks, so a static condition never builds the branch
  // it discards.
  template <class Then, class Else>
  Staged ite(const StagedBool &c, Then t, Else e) const {
    if (c.isStatic())
      return c.value() ? t() : e();
    return Expr::ifThenElse(c.expr(), t().expr(), e().expr());
  }
};

} // namespace smack

#endif // STAGED_H
