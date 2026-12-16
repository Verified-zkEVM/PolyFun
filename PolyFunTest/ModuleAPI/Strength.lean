/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Machine

/-!
# Machine-level strength through ordinary imports

The input-retaining machine's initialization holds by `rfl`, its denotation rewrites with `simp`,
and its partial transition rewrites with `rw [update?_withInput]`. As for the other `update?`
equations, `simp` does not match an opaque `p.Idx` index. These are the spellings a consumer in
another package uses.
-/

@[expose] public section

universe u

namespace PolyFunTest.ModuleAPI.Strength

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation

variable {p : PFunctor.{u, u}} {α β : Type u}

example (M : DynComputation.{u} p α β) (input : α) :
    M.withInput.init input = (M.init input, input) := rfl

example (M : DynComputation.{u} p α β) (input : α) :
    M.withInput.denote input = Resumption.map (fun value ↦ (value, input)) (M.denote input) := by
  simp

example [DecidableEq p.A] (M : DynComputation.{u} p α β) (state : M.State × α)
    (index : p.Idx) :
    M.withInput.update? (state, index) =
      Option.map (fun next ↦ (next, state.2)) (M.update? (state.1, index)) := by
  rw [update?_withInput]

end PolyFunTest.ModuleAPI.Strength
