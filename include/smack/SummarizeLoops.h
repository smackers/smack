//
// This file is distributed under the MIT License. See LICENSE for details.
//
#ifndef SMACK_SUMMARIZE_LOOPS_H
#define SMACK_SUMMARIZE_LOOPS_H

#include "llvm/Pass.h"

namespace smack {

// --summarize-loops. Replaces three kinds of loop, so that the verifier does
// not have to unroll them:
//
//   for (i = 0; i < n; i++) p[i] = c;      a fill: one memset
//   for (i = 0; i < n; i++) p[i] = q[i];   a copy: one memcpy
//   for (i = 0; i < n; i++)                a search: a guess of the iteration
//     if (p[i] != c) return 0;             that leaves, and the assumption
//                                          that no earlier iteration does
//
// With this option SmackRep models every memset and memcpy as one lambda
// assignment. The assumption of a search is a pair of calls that
// SmackInstGenerator turns into a quantified assume: the code between
// `__SMACK_scan_index` and `__SMACK_scan_none` is one iteration of the loop at
// an iteration number that the quantifier binds. The solver uses such an
// assumption only at the addresses that it is given; SmackRep::scanAt says
// which ones those are.
//
// A loop qualifies when its blocks form a single path from the header to the
// latch, it has no calls, and LLVM can tell how often it runs (a search may
// also have no bound at all, like strlen). A fill stores one byte value, or
// zero, to consecutive elements. A copy that may read what it has already
// written (the source starts below the destination and reaches into it) keeps
// its loop for that case.
class SummarizeLoops : public llvm::FunctionPass {
public:
  static char ID; // Pass identification, replacement for typeid
  SummarizeLoops() : llvm::FunctionPass(ID) {}
  virtual llvm::StringRef getPassName() const override;
  virtual bool runOnFunction(llvm::Function &F) override;
};
} // namespace smack

#endif // SMACK_SUMMARIZE_LOOPS_H
