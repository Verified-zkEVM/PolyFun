/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.Control.Bisimulation

/-!
# Finite visible traces of labelled transition systems

`Control.LTS.WeakTrace L s observations t` records a finite sequence of
visible observations from `s` to `t`. Each visible transition is a weak
transition: finite silent prefixes and suffixes can surround each visible
step. An empty visible trace has equal endpoints. It does not record a
nontrivial silent-only path.

This is the trace semantics that `IsWeakSimulation` and `IsWeakBisimulation`
preserve. A user needs it to compare two systems by the observations they can
produce.

## Main definitions

* `Control.LTS.WeakTrace`: a finite sequence of visible observations connected by weak
  transitions.
* `Control.LTS.traces`: the set of finite visible traces from a state.

## Main statements

* `Control.LTS.weakTrace_iff_mTr`: a visible trace is a multi-step transition of cslib's
  saturated projection whose labels are all visible.
* `Control.IsWeakSimulation.traces_subset`: from two related states, the first state's traces
  are included in the second state's traces.
* `Control.IsWeakBisimulation.traces_eq`: states related by a weak bisimulation have the same
  traces.

## Implementation notes

The traces are defined over `Control.LTS` itself rather than over a second
transition-system representation.
-/

@[expose] public section

universe uObs uState uMove uState₁ uMove₁ uState₂ uMove₂

namespace Control.LTS

variable {Obs : Type uObs} (L : Control.LTS.{uObs, uState, uMove} Obs)

/-- A finite sequence of visible observations connected by weak transitions. -/
inductive WeakTrace : L.State → List Obs → L.State → Prop where
  /-- The empty trace leaves the state unchanged. -/
  | nil (s : L.State) : WeakTrace s [] s
  /-- Prepend one weak visible transition. -/
  | cons {s middle t : L.State} {obs : Obs} {observations : List Obs}
      (head : L.WeakStep s (some obs) middle)
      (tail : WeakTrace middle observations t) :
      WeakTrace s (obs :: observations) t

/-- The set of finite visible traces beginning at `s`. -/
def traces (s : L.State) : Set (List Obs) :=
  { observations | ∃ t, L.WeakTrace s observations t }

@[simp] theorem nil_mem_traces (s : L.State) : [] ∈ L.traces s :=
  ⟨s, .nil s⟩

/-! ## Relation to cslib

`WeakTrace` records only the *visible* observations, so it is a `List Obs`,
whereas a cslib multi-step transition is labelled by a `List Label` that may
still mention the silent label.  Tagging every observation recovers the cslib
trace of the saturated system: a visible trace `[o₁, …, oₙ]` here is the
multi-step trace `[some o₁, …, some oₙ]` there. In particular, an empty
visible trace has equal endpoints. It is not an arbitrary silent path.
The inductive presentation gives induction over visible labels, while
concatenation and simulation transport use cslib's multi-step theory.
-/

/-- A finite visible trace is a multi-step transition of the saturated
projection whose labels are all visible. -/
theorem weakTrace_iff_mTr {s t : L.State} {observations : List Obs} :
    L.WeakTrace s observations t ↔
      L.toLts.saturate.MTr s (observations.map some) t := by
  constructor
  · intro h
    induction h with
    | nil _ => exact .refl
    | cons head _ ih => exact .stepL (L.sTr_toLts_iff.mpr head) ih
  · intro h
    induction observations generalizing s with
    | nil => cases h; exact .nil _
    | cons obs rest ih =>
        rcases h with _ | ⟨hhead, htail⟩
        exact .cons (L.sTr_toLts_iff.mp hhead) (ih htail)

namespace WeakTrace

/-- A trace with no visible observations has equal endpoints. -/
@[simp] theorem nil_iff {s t : L.State} : L.WeakTrace s [] t ↔ s = t :=
  ⟨fun h => (L.weakTrace_iff_mTr.mp h).nil_eq, by rintro rfl; exact .nil _⟩

/-- Concatenate two finite weak traces. -/
theorem append {s middle t : L.State} {xs ys : List Obs}
    (first : L.WeakTrace s xs middle) (second : L.WeakTrace middle ys t) :
    L.WeakTrace s (xs ++ ys) t := by
  apply L.weakTrace_iff_mTr.mpr
  rw [List.map_append]
  exact Cslib.LTS.MTr.comp L.toLts.saturate
    (L.weakTrace_iff_mTr.mp first) (L.weakTrace_iff_mTr.mp second)

end WeakTrace

/-- Membership in the visible trace set, transported to cslib's trace set. -/
theorem mem_traces_iff_mem_toLts {s : L.State} {observations : List Obs} :
    observations ∈ L.traces s ↔
      observations.map some ∈ L.toLts.saturate.traces s :=
  ⟨fun ⟨t, h⟩ => ⟨t, L.weakTrace_iff_mTr.mp h⟩, fun ⟨t, h⟩ => ⟨t, L.weakTrace_iff_mTr.mpr h⟩⟩

end Control.LTS

namespace Control

variable {Obs : Type uObs}

namespace IsWeakSimulation

/-- A weak simulation transports every finite visible trace while preserving
the relation at its endpoint. -/
theorem weakTrace
    {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {rel : L₁.State → L₂.State → Prop}
    (simulation : IsWeakSimulation L₁ L₂ rel)
    {s₁ t₁ : L₁.State} {s₂ : L₂.State} {observations : List Obs}
    (hrel : rel s₁ s₂) (trace : L₁.WeakTrace s₁ observations t₁) :
    ∃ t₂, L₂.WeakTrace s₂ observations t₂ ∧ rel t₁ t₂ := by
  obtain ⟨t₂, htrace, htarget⟩ :=
    (isWeakSimulation_iff.mp simulation).isSimulation_saturate_left.sim_trace
      hrel (observations.map some) t₁ (L₁.weakTrace_iff_mTr.mp trace)
  exact ⟨t₂, L₂.weakTrace_iff_mTr.mpr htrace, htarget⟩

/-- Weak simulation implies inclusion of finite visible trace sets. -/
theorem traces_subset
    {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {rel : L₁.State → L₂.State → Prop}
    (simulation : IsWeakSimulation L₁ L₂ rel)
    {s₁ : L₁.State} {s₂ : L₂.State} (hrel : rel s₁ s₂) :
    L₁.traces s₁ ⊆ L₂.traces s₂ := by
  rintro observations ⟨t₁, trace⟩
  obtain ⟨t₂, trace₂, _⟩ := simulation.weakTrace hrel trace
  exact ⟨t₂, trace₂⟩

end IsWeakSimulation

namespace IsWeakBisimulation

/-- Weakly bisimilar states have exactly the same finite visible traces. -/
theorem traces_eq
    {L₁ : LTS.{uObs, uState₁, uMove₁} Obs}
    {L₂ : LTS.{uObs, uState₂, uMove₂} Obs}
    {rel : L₁.State → L₂.State → Prop}
    (bisimulation : IsWeakBisimulation L₁ L₂ rel)
    {s₁ : L₁.State} {s₂ : L₂.State} (hrel : rel s₁ s₂) :
    L₁.traces s₁ = L₂.traces s₂ := by
  ext observations
  exact ⟨fun h => IsWeakSimulation.traces_subset bisimulation.forward hrel h,
    fun h => IsWeakSimulation.traces_subset bisimulation.backward hrel h⟩

end IsWeakBisimulation

end Control
