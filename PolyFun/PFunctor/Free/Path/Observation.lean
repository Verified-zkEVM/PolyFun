/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Path.Charge

/-!
# Observing a section through a decision tree

A section chooses one reply to each request, including requests made more than once.
A path describes the set of sections that follow it by a conjunction of tests on
the visited requests. Conflicting tests describe the empty set.
-/

@[expose] public section

universe u v w x s t

namespace PFunctor.FreeM.Path

variable {P : PFunctor.{u, v}} {α : Type w}

/-- A section selects exactly the paths whose recorded answers agree with it. -/
theorem ofHandler_eq_iff (f : (a : P.A) → P.B a) (p : FreeM P α) (r : Path p) :
    ofHandler f p = r ↔
      TraceList.DirectionsWithin (P := P) (fun a => {f a}) (trace p r) := by
  induction p with
  | pure a => exact iff_of_true rfl (TraceList.directionsWithin_nil _)
  | lift_bind a k ih =>
    change (b : P.B a) × Path (k b) at r
    obtain ⟨b, r⟩ := r
    change (⟨f a, ofHandler f (k (f a))⟩ : (b : P.B a) × Path (k b)) = ⟨b, r⟩ ↔
      TraceList.DirectionsWithin (P := P) (fun a => {f a})
        (FreeMonoid.of (α := P.Idx) ⟨a, b⟩ * trace (k b) r)
    refine Iff.trans ?_ (TraceList.directionsWithin_cons (P := P) (fun a => {f a})
      ⟨a, b⟩ (trace (k b) r)).symm
    change _ ↔ b = f a ∧ _
    by_cases h : b = f a
    · subst b
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and, ih]
    · simp only [Sigma.mk.injEq, h, Ne.symm h, false_and]

/-- The sections giving one observed path form a cylinder on its visited positions. -/
theorem ofHandler_eq_iff_agree_positions (f g : (a : P.A) → P.B a) (p : FreeM P α) :
    ofHandler g p = ofHandler f p ↔ ∀ a ∈ positions p (ofHandler f p), g a = f a := by
  refine ⟨fun e a ha => ?_, ofHandler_eq_of_agree_positions f g p⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have hf := (ofHandler_eq_iff f p _).mp rfl i hi
  have hg := (ofHandler_eq_iff g p _).mp e i hi
  exact Eq.trans (Eq.symm hg) hf

/-- Sequencing concatenates the observations of the prefix and the chosen continuation. -/
theorem positions_ofHandler_bind {β : Type x} (f : (a : P.A) → P.B a)
    (p : FreeM P α) (k : α → FreeM P β) :
    positions (FreeM.bind p k) (ofHandler f (FreeM.bind p k)) =
      positions p (ofHandler f p) ++
        positions (k (output p (ofHandler f p))) (ofHandler f _) := by
  induction p with
  | pure a => rfl
  | lift_bind a next ih =>
    exact congrArg (List.cons a) (ih (f a))

/-- A routed run tests the positions selected by the pulled-back section, in order. -/
theorem positions_ofHandler_mapLens {Q : PFunctor.{s, t}} (l : Lens P Q)
    (f : (a : Q.A) → Q.B a) (p : FreeM P α) :
    positions (FreeM.mapLens l p) (ofHandler f _) =
      (positions p (ofHandler (fun a => l.toFunB a (f (l.toFunA a))) p)).map l.toFunA := by
  induction p with
  | pure a => rfl
  | lift_bind a next ih =>
    exact congrArg (List.cons (l.toFunA a)) (ih (l.toFunB a (f (l.toFunA a))))

end PFunctor.FreeM.Path
