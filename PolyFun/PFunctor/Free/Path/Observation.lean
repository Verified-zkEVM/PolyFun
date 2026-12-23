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

end PFunctor.FreeM.Path
