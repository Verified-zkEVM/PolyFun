/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Dynamical.DynComputation.Resumable

/-!
# Executing returning dynamical computations through Lean IO

`DynComputation.runIO` runs a returning dynamical computation in `IO`, answering its queries with
a handler `Handler IO p`. The loop runs bounded chunks with `runChunk` and resumes each paused
chunk from its residual state. It therefore never repeats a query it has already handled. It
assumes no termination: an environment can keep a computation running indefinitely.

## Main definitions

* `PFunctor.DynSystem.DynComputation.runIO`: run a computation from a state to its result in `IO`.
-/

public section

namespace PFunctor.DynSystem.DynComputation

universe uA uα

/-- Run `machine` from `state` in `IO`, answering each query with `handler`, until it returns.
The loop runs chunks of at most 128 queries with `runChunk` and resumes a paused chunk from its
residual state. Neither a chunk boundary nor a pause implies completion, and the loop does not
return if the computation never does. -/
def runIO {p : PFunctor.{uA, 0}} {α : Type uα} {β : Type} (machine : DynComputation.{0} p α β)
    (handler : Handler IO p) (state : machine.State) : IO β := do
  let mut current := state
  repeat
    match ← runChunk machine handler 128 current with
    | .done value => return value
    | .paused residual => current := residual

end PFunctor.DynSystem.DynComputation
