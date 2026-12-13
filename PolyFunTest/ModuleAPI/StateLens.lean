/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Machine

/-!
# Stateful lenses through ordinary imports

Substitution along a stateful lens is `Handler.Stateful.run` of its handler, a stateful lens is a
lens `p ⊗ σy^σ → r`, substitution does not raise the worst-case charge of a program, the product
machine denotes stateful substitution by `simp`, it resolves within the rounds of the source
machine, and its readout rewrites with `head_wrapState`. These are the spellings a consumer in
another package uses.
-/

@[expose] public section

universe u

namespace PolyFunTest.ModuleAPI.StateLens

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation

variable {p r : PFunctor.{u, u}} {σ α β : Type u}

example (L : StatefulLens p r σ) (program : FreeM p β) (state : σ) :
    L.mapFreeM program state = L.toStateful.run program state :=
  L.mapFreeM_eq_run program state

example (L : StatefulLens p r σ) : StatefulLens.equivLens.symm (StatefulLens.equivLens L) = L :=
  StatefulLens.equivLens.symm_apply_apply L

example (L : StatefulLens p r σ) (c : r.A → ℕ∞) (program : FreeM p β) (state : σ) :
    FreeM.wpFold (OpSpec.charge c) (L.mapFreeM program state) (fun _ => 0) ≤
      FreeM.wpFold (OpSpec.charge fun a => ⨆ st, c (L.pos (a, st))) program (fun _ => 0) :=
  L.wpFold_charge_mapFreeM_le c program state

example (M : DynComputation.{u} p α β) (L : StatefulLens p r σ) (input : α × σ) :
    (M.wrapState L).denote input = L.mapResumption (M.denote input.1) input.2 := by
  simp

example {M : DynComputation.{u} p α β} {program : α → FreeM p β} (h : M.Implements program)
    (L : StatefulLens p r σ) :
    (M.wrapState L).Implements fun input ↦ L.toStateful.run (program input.1) input.2 :=
  h.wrapState_run L

example (M : DynComputation.{u} p α β) (L : StatefulLens p r σ)
    {allowsP : ∀ position, p.B position → Prop} {allowsR : ∀ position, r.B position → Prop}
    (contract : ∀ position state answer, allowsR (L.pos (position, state)) answer →
      allowsP position (L.answer (position, state) answer))
    {rounds : ℕ} {input : α × σ} (h : M.ResolvesInUnder allowsP rounds (M.init input.1)) :
    (M.wrapState L).ResolvesInUnder allowsR rounds ((M.wrapState L).init input) :=
  M.resolvesInUnder_wrapState L contract rounds (M.init input.1, input.2) h

example (M : DynComputation.{u} p α β) (L : StatefulLens p r σ) (state : M.State × σ) :
    (M.wrapState L).head state = Sum.elim (fun value ↦ Sum.inl (value, state.2))
      (fun position ↦ Sum.inr (L.pos (position, state.2))) (M.head state.1) := by
  rw [head_wrapState]

end PolyFunTest.ModuleAPI.StateLens
