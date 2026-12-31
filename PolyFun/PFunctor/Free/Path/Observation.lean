/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Path.Charge

/-!
# The sections that select a path

A section `f : (a : P.A) → P.B a` fixes one answer to each request, so it selects one completed path
through a program (`PFunctor.FreeM.Path.ofHandler`, in `PolyFun/PFunctor/Free/Path.lean`). This file
describes the sections that select a given path: the answers recorded on the path must be theirs.
Only the visited requests matter. A program may repeat a request, and a path that records two
different answers to it is selected by no section.

## Main statements

- `PFunctor.FreeM.Path.ofHandler_eq_iff`: a section selects a path exactly when it gives every
  answer that the path records.
- `PFunctor.FreeM.Path.ofHandler_eq_iff_agree_positions`: two sections select the same path exactly
  when they agree at the positions that one of them visits.
- `PFunctor.FreeM.Path.positions_ofHandler_bind`,
  `PFunctor.FreeM.Path.positions_ofHandler_mapLens`: the positions a section visits through a bind
  and after relabelling along a lens.
- `PFunctor.FreeM.Path.exists_mem_positions_of_output_ne` locates a disagreement on the first
  run whenever the two outputs differ.
- `PFunctor.FreeM.Path.exists_mem_preserving_visits` finds a request such that any change
  to its reply alone preserves all required visits.
- `PFunctor.FreeM.Path.ofHandler_eq_of_agree_of_charge_le` lets a second section reproduce a
  budgeted run by matching answers at every request within budget.
- `PFunctor.FreeM.Path.sum_le_charge_of_sensitive` bounds the total price of a finite set of
  requests whose answers can each change the output on their own.
-/

public section

universe u v w x s t

namespace PFunctor.FreeM.Path

variable {P : PFunctor.{u, v}} {α : Type w}

/-- A section selects a path exactly when it gives every answer that the path records. -/
theorem ofHandler_eq_iff (f : (a : P.A) → P.B a) (p : FreeM P α) (r : Path p) :
    ofHandler f p = r ↔
      TraceList.DirectionsWithin (P := P) (fun a => {f a}) (trace p r) := by
  induction p with
  | pure a => exact iff_of_true rfl (TraceList.directionsWithin_nil _)
  | lift_bind a k ih =>
    obtain ⟨b, r⟩ := r
    refine .trans ?_ (TraceList.directionsWithin_cons (P := P) (fun a => {f a})
      ⟨a, b⟩ (trace (k b) r)).symm
    constructor
    · rintro ⟨⟩
      exact ⟨rfl, (ih _ _).mp rfl⟩
    · rintro ⟨h, hr⟩
      obtain rfl : b = f a := h
      exact congrArg (Sigma.mk (f a)) ((ih _ _).mpr hr)

/-- Two sections select the same path exactly when they agree at every position that the path of
the first one visits. Their answers elsewhere are free. -/
theorem ofHandler_eq_iff_agree_positions (f g : (a : P.A) → P.B a) (p : FreeM P α) :
    ofHandler g p = ofHandler f p ↔ ∀ a ∈ positions p (ofHandler f p), g a = f a := by
  refine ⟨fun e a ha => ?_, ofHandler_eq_of_agree_positions f g p⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have hf := (ofHandler_eq_iff f p _).mp rfl i hi
  have hg := (ofHandler_eq_iff g p _).mp e i hi
  exact Eq.trans (Eq.symm hg) hf

/-- Through a bind, a section visits its positions in the first program, then its positions in the
continuation chosen by the output there. -/
theorem positions_ofHandler_bind {β : Type x} (f : (a : P.A) → P.B a)
    (p : FreeM P α) (k : α → FreeM P β) :
    positions (FreeM.bind p k) (ofHandler f (FreeM.bind p k)) =
      positions p (ofHandler f p) ++
        positions (k (output p (ofHandler f p))) (ofHandler f _) := by
  rw [ofHandler_bind, positions_joinBind]

/-- After relabelling along a lens, a section visits the images of the positions that the
pulled-back section visits, in the same order. -/
theorem positions_ofHandler_mapLens {Q : PFunctor.{s, t}} (l : Lens P Q)
    (f : (a : Q.A) → Q.B a) (p : FreeM P α) :
    positions (FreeM.mapLens l p) (ofHandler f _) =
      (positions p (ofHandler (fun a => l.toFunB a (f (l.toFunA a))) p)).map l.toFunA := by
  rw [positions_pullMapLens, pullMapLens_ofHandler]

/-! ## Sensitivity and path charges -/

/-- If the outputs differ, the sections disagree at some request on the first run. -/
theorem exists_mem_positions_of_output_ne (f g : (a : P.A) → P.B a) (p : FreeM P α)
    (h : output p (ofHandler f p) ≠ output p (ofHandler g p)) :
    ∃ a ∈ positions p (ofHandler f p), f a ≠ g a := by
  by_contra none
  apply h
  refine congrArg (output p) (ofHandler_eq_of_agree_positions f g p ?_).symm
  intro a ha
  by_contra ne
  exact none ⟨a, ha, Ne.symm ne⟩

/-- If the run under `f` fits the budget, matching `f` on requests priced within that budget
suffices to select the same path. Only the first run needs a bound. -/
theorem ofHandler_eq_of_agree_of_charge_le {ω : Type*} [AddMonoid ω] [Preorder ω]
    [CanonicallyOrderedAdd ω] (c : P.A → ω) (f g : (a : P.A) → P.B a) (p : FreeM P α)
    {b : ω} (h : charge c p (ofHandler f p) ≤ b) (agree : ∀ a, c a ≤ b → g a = f a) :
    ofHandler g p = ofHandler f p :=
  ofHandler_eq_of_agree_positions f g p fun a ha =>
    agree a ((le_charge_of_mem_positions c ha).trans h)

/-- If changing just one reply changes the output, the first run visits that request. -/
theorem mem_positions_of_output_ne {f g : (a : P.A) → P.B a} {p : FreeM P α} {a : P.A}
    (agree : ∀ i, i ≠ a → g i = f i)
    (h : output p (ofHandler g p) ≠ output p (ofHandler f p)) :
    a ∈ positions p (ofHandler f p) := by
  obtain ⟨i, hi, ne⟩ := exists_mem_positions_of_output_ne f g p h.symm
  by_cases e : i = a
  · exact e ▸ hi
  · exact False.elim (ne (agree i e).symm)

/-- In any nonempty set of visited requests, there is a request such that changing only its
reply preserves a visit to every member. Choose the last request to be visited for the first
time. Later visits, including repetitions, may change. -/
theorem exists_mem_preserving_visits (f : (a : P.A) → P.B a) (p : FreeM P α)
    {s : Set P.A} (ne : s.Nonempty) (visits : ∀ i ∈ s, i ∈ positions p (ofHandler f p)) :
    ∃ a ∈ s, ∀ g : (i : P.A) → P.B i, (∀ i, i ≠ a → g i = f i) →
      ∀ i ∈ s, i ∈ positions p (ofHandler g p) := by
  induction p using FreeM.rec generalizing s with
  | pure x =>
    obtain ⟨i, hi⟩ := ne
    exact False.elim (List.not_mem_nil (visits i hi))
  | liftBind a k ih =>
    simp only [ofHandler_liftBind, positions_liftBind, List.mem_cons] at visits ⊢
    by_cases more : {i ∈ s | i ≠ a}.Nonempty
    · obtain ⟨j, ⟨hj, hja⟩, keep⟩ := ih (f a) more
        (fun i hi => (visits i hi.1).resolve_left hi.2)
      refine ⟨j, hj, fun g same i hi => ?_⟩
      rw [same a (Ne.symm hja)]
      exact or_iff_not_imp_left.mpr fun h => keep g same i ⟨hi, h⟩
    · obtain ⟨i, hi⟩ := ne
      refine ⟨i, hi, fun _ _ j hj => Or.inl ?_⟩
      by_contra h
      exact more ⟨j, hj, h⟩

/-- Any path pays at least the sum of the prices of a finite set of visited requests, counted
once each. This also applies to paths that give different replies to a repeated request. -/
theorem sum_le_charge_of_subset_positions {ω : Type*} [AddCommMonoid ω] [Preorder ω]
    [CanonicallyOrderedAdd ω] (c : P.A → ω) {p : FreeM P α} {r : Path p} (s : Finset P.A)
    (visits : ∀ a ∈ s, a ∈ positions p r) : ∑ a ∈ s, c a ≤ charge c p r := by
  classical
  rw [charge_eq_traceList_charge]
  refine le_trans ?_ (TraceList.freshCharge_le_charge c ∅ _)
  rw [TraceList.freshCharge, Finset.sdiff_empty]
  exact Finset.sum_le_sum_of_subset fun a ha => List.mem_toFinset.mpr (visits a ha)

/-- Suppose each request in `s` admits a change of answer that changes the output while
all other answers stay fixed at `f`. The run under `f` pays for every request in `s` at
least once. The changes may select different paths. -/
theorem sum_le_charge_of_sensitive {ω : Type*} [AddCommMonoid ω] [Preorder ω]
    [CanonicallyOrderedAdd ω] (c : P.A → ω) (f : (a : P.A) → P.B a) (p : FreeM P α)
    (s : Finset P.A) (sensitive : ∀ a ∈ s, ∃ g : (i : P.A) → P.B i,
      (∀ i, i ≠ a → g i = f i) ∧ output p (ofHandler g p) ≠ output p (ofHandler f p)) :
    ∑ a ∈ s, c a ≤ charge c p (ofHandler f p) := by
  apply sum_le_charge_of_subset_positions c s
  intro a ha
  obtain ⟨g, same, changed⟩ := sensitive a ha
  exact mem_positions_of_output_ne same changed

end PFunctor.FreeM.Path
