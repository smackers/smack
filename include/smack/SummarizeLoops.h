//
// This file is distributed under the MIT License. See LICENSE for details.
//
#ifndef SMACK_SUMMARIZE_LOOPS_H
#define SMACK_SUMMARIZE_LOOPS_H

#include "llvm/Pass.h"

namespace smack {

// --summarize-loops. Replaces two kinds of loop, so that the verifier does
// not have to unroll them:
//
//   for (i = 0; i < n; i++) p[i] = c;      a fill: one memset
//   for (i = 0; i < n; i++) p[i] = q[i];   a copy: one memcpy
//
// SmackRep translates each of these calls, which carry the metadata CALL_KIND,
// to one lambda assignment to the memory map, written in place. The memset and
// memcpy calls of the program itself keep their usual model.
//
// A loop qualifies when its blocks form a single path from the header to the
// latch, it has one exit and no calls, and LLVM can tell how often it runs. A
// fill stores one byte value, or zero, to consecutive elements. A copy that
// may read what it has already written (the source starts below the
// destination and reaches into it) keeps its loop for that case.
class SummarizeLoops : public llvm::FunctionPass {
public:
  static char ID; // Pass identification, replacement for typeid
  // Metadata kind of the memset and memcpy calls that stand for a loop.
  static const char *const CALL_KIND;
  SummarizeLoops() : llvm::FunctionPass(ID) {}
  virtual llvm::StringRef getPassName() const override;
  virtual bool runOnFunction(llvm::Function &F) override;
};
} // namespace smack

#endif // SMACK_SUMMARIZE_LOOPS_H
