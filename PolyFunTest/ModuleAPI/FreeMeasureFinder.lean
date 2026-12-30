/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Measure.Finder
meta import PolyFun.PFunctor.Free.Measure.Finder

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

/-! ## Executable selection -/

/-- One Boolean request. -/
public abbrev coin : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- Give the first request false, then draw the greatest remaining answer. -/
public def runCoin {α : Type} : FreeM coin.withDraw α → α
  | .pure x => x
  | .liftBind (.inl _) next => runCoin (next false)
  | .liftBind (.inr ⟨_, U, h⟩) next => runCoin (next ⟨U.max' h, U.max'_mem h⟩)

/-- Observe success and leaf visits on one request. -/
public def trial (k : ℕ) (accept : Bool → Bool) : Bool × ℕ :=
  let sel := Display.Selector.subsetsOfCard (P := coin) (fun _ => k) (fun _ => [false, true])
    (by simp) (by intro _ b; cases b <;> simp)
  let run := findWith (P := coin) (F := fun _ => Unit) _ sel
    (fun b => if accept b then some () else none) (.liftBind () fun b => .pure b)
  let result := runCoin run
  (result.1.isSome, result.2)

/-- info: [(true, 1), (true, 1), (true, 2), (false, 1), (false, 2), (false, 2)] -/
#guard_msgs in
#eval [trial 0 (fun _ => true), trial 1 (fun _ => true), trial 2 (fun _ => true),
  trial 2 id, trial 2 (!·), trial 3 (fun _ => true)]

end PolyFunTest.ModuleAPI.FreeMeasureFinder
