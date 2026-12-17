/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Free.Measure.Finder

/-!
# The finder as a program through ordinary imports

The bodies of `PFunctor.Draw`, `PFunctor.OpSpec.finderRun`, `PFunctor.FreeM.findBelow` and
`PFunctor.FreeM.find` are public, and the first examples evaluate them by `rfl`.

The last examples are the uses of a consumer whose programs live in `Type` and whose answers are
finite: the finder of a program succeeds with the probability of `PFunctor.OpSpec.finder`, and
for the display of sets of `k a` answers under uniform answers its expected number of runs is at
most the product of the thresholds over a fixed list of requests.
-/

universe uA uB uC uD uF v w

namespace PolyFunTest.ModuleAPI.FreeMeasureFinder

open PFunctor PFunctor.FreeM MeasureTheory
open scoped ENNReal

/-! ## Public bodies -/

section Bodies

variable {P : PFunctor.{uA, uB}}

example : (Draw P).A = Σ a : P.A, {U : Finset (P.B a) // U.Nonempty} :=
  rfl

example (q : (Draw P).A) : (Draw P).B q = q.2.val :=
  rfl

variable [∀ a, Fintype (P.B a)] [∀ a, MeasurableSpace (P.B a)]

example (ν : (a : P.A) → Measure (P.B a)) (a : P.A) (k : P.B a → ℝ≥0∞) :
    OpSpec.finderRun ν (.inl a) k = ∑ b : P.B a, ν a {b} * k b :=
  rfl

variable [∀ a, DecidableEq (P.B a)]

example (a : P.A) {G : P.B a → Type w}
    (child : (b : P.B a) → FreeM P.withDraw (Option (G b) × ℕ))
    (done : Finset (P.B a) → Prop) [DecidablePred done] :
    findBelow a child done = FreeM.liftBind (Sum.inl a) fun (b : P.B a) => (child b).bind fun r =>
      if r.1.isSome then
        FreeM.map (fun z => (some z.1, r.2 + z.2))
          (search child done (Function.update (fun _ => none) b r.1) (Finset.univ.erase b))
      else FreeM.pure (none, r.2) :=
  rfl

example (S : Display.{uA, uB, uC, uD} P) {α : Type v} {F : α → Type uF}
    (leaf : (x : α) → Option (F x)) (x : α) :
    find S leaf (FreeM.pure x) = FreeM.pure ((leaf x).map ULift.up, 1) :=
  rfl

end Bodies

/-! ## Finite answers in `Type` -/

section Consumer

variable {P : PFunctor.{0, 0}} [∀ a, Fintype (P.B a)] [∀ a, DecidableEq (P.B a)]
  [∀ a, MeasurableSpace (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]
  (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsProbabilityMeasure (ν a)]

example (S : Display.{0, 0, 0, 0} P) {α : Type} {F : α → Type} (leaf : (x : α) → Option (F x))
    (t : FreeM P α) :
    wpFold (OpSpec.finderRun ν) (find S leaf t) (fun z => if z.1.isSome then 1 else 0) =
      wpFold (OpSpec.finder S ν) t fun x => if (leaf x).isSome then 1 else 0 :=
  wpFold_find_success S ν leaf t

example [DecidableEq P.A] (k : P.A → ℕ) (hk : ∀ a, 1 ≤ k a)
    (hν : ∀ a b, ν a {b} = (Fintype.card (P.B a) : ℝ≥0∞)⁻¹) (l : List P.A)
    {F : Supply P → Type} (leaf : (s : Supply P) → Option (F s)) :
    wpFold (OpSpec.finderRun ν) (find (Display.subsetsOfCard k) leaf (Supply.sample l))
        (fun z => (z.2 : ℝ≥0∞)) ≤ (l.map fun a => (k a : ℝ≥0∞)).prod :=
  wpFold_find_sample_count_le ν k hk hν l leaf

end Consumer

end PolyFunTest.ModuleAPI.FreeMeasureFinder
