/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.LeafBound
public import PolyFunTest.IPFunctor.Scoped.CostD.FirstOrderValue

/-!
# The leaf bound on a loop of calls

Words with reversal as the one primitive, priced by the length of its argument, and one call whose
allowed answers are no longer than its argument, charged by that length. Words are represented by
their length. The loop `iter n (λ s. query () (reverse s)) x` meets the hypotheses of
`Tm.FirstOrder.exists_leafMax_le`, with the constant `0` for the primitive and the operation, so
every result within a budget `m` has length at most the largest of `n`, the length of `x`, and a
constant plus `m`, whatever the count `n`.

The price hypothesis covers only the primitives a term applies: the same loop over a ground that
also has doubling at one unit meets it, since it never doubles. Doubling a word at one unit does
not meet the price hypothesis for any constant, and its result is longer than the largest of the
word's length and any fixed constant plus the budget (`not_exists_leafMax_le_double`).

The tests fail if the leaf bound comes to need a hypothesis this loop does not meet, a price
hypothesis on a primitive the term does not apply among them, or if it stops needing prices that
cover the size of each primitive's result.
-/

public section

namespace PolyFunTest.CostDLeafBound

open IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor
open PolyFunTest.CostDFirstOrder
open PFunctor.PolyRunClosureTest (polySize)

/-- Every step at one unit, reversal at the length of its argument. -/
@[expose] def lengthPrice : Price words ℕ∞ := Price.ofBase 1 fun _ x => x.length

/-- A call is charged the length of its argument. -/
@[expose] def lengthCharge (x : oneCall.toPFunctor.A) : ℕ∞ := x.2.length

/-- An answer is no longer than the argument of its call. -/
@[expose] def shorter (x : oneCall.toPFunctor.A) (d : oneCall.toPFunctor.B x) : Prop :=
  d.length ≤ x.2.length

/-- `iter n (λ s. query () (reverse s)) x`. -/
def callLoop : Tm oneCall ctx (.base ()) :=
  Tm.iter (Tm.var .zero) (Tm.lam (Tm.query () (Tm.prim (a := .base ()) () (Tm.var .zero))))
    (Tm.var (.succ .zero))

theorem callLoop_firstOrder : callLoop.FirstOrder := by
  unfold callLoop
  refine .iterLam trivial (.var _) ?_ (.var _)
  apply Tm.FirstOrder.query
  apply Tm.FirstOrder.prim
  exact .var _

example : ∃ L : ℕ, ∀ (η : FOEnv words ctx) (m : ℕ∞),
    FreeM.IsChargeBoundUnder (callLoop.eval lengthPrice (toEnv ctx η)) (Sum.elim lengthCharge id)
      (allowsLeft shorter) m →
    FreeM.wpFold (OpSpec.demonicUnder (allowsLeft shorter))
      (callLoop.eval lengthPrice (toEnv ctx η)) fun v =>
        (sizesRepr.leafMax (.base ()) (toFO (B := words) (.base ()) trivial v) : ℕ∞) ≤
          max (sizesRepr.leafMaxEnv ctx η : ℕ∞) ((L : ℕ∞) + m) :=
  callLoop_firstOrder.exists_leafMax_le (π := lengthPrice) (q := lengthCharge) (allows := shorter)
    sizesRepr
    (fun _ => ⟨0, fun x d hd =>
      show ((d.length : ℕ) : ℕ∞) ≤ (x.length : ℕ∞) + ((0 : ℕ) : ℕ∞) by
        simpa [shorter] using hd⟩)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => ⟨0, fun x =>
      show ((x.reverse.length : ℕ) : ℕ∞) ≤ (x.length : ℕ∞) + ((0 : ℕ) : ℕ∞) by simp⟩) p)
    ctx_firstOrder trivial

/-! ## A primitive the term does not apply -/

/-- Words, with reversal (`true`) and doubling (`false`) as primitives. -/
abbrev twoPrims : Ground.{0} :=
  Ground.ofBase Unit (fun _ => List Bool) (fun _ _ => Bool) fun p x =>
    if p then x.reverse else x ++ x

/-- One call, from words to words. -/
abbrev oneCall₂ : Effect twoPrims := Effect.ofBase Unit (fun _ => ()) (fun _ => ())

/-- Reversal at the length of its argument, doubling at one unit. -/
@[expose] def twoPrice : Price twoPrims ℕ∞ :=
  Price.ofBase 1 fun p x => if p then x.length else 1

/-- Words by their length, counters by themselves, and the unit by `0`. -/
@[expose] def twoRepr : LeafRepr polySize twoPrims :=
  ⟨fun _ => (List.length : List Bool → ℕ), id, fun _ => 0⟩

/-- `iter n (λ s. query () (reverse s)) x`, which never doubles. -/
def revLoop : Tm oneCall₂ [.nat, .base ()] (.base ()) :=
  Tm.iter (Tm.var .zero) (Tm.lam (Tm.query () (Tm.prim (a := .base ()) true (Tm.var .zero))))
    (Tm.var (.succ .zero))

theorem revLoop_firstOrder : revLoop.FirstOrder := by
  unfold revLoop
  refine .iterLam trivial (.var _) ?_ (.var _)
  apply Tm.FirstOrder.query
  apply Tm.FirstOrder.prim
  exact .var _

/-- A call is charged the length of its argument. -/
@[expose] def lengthCharge₂ (x : oneCall₂.toPFunctor.A) : ℕ∞ := x.2.length

/-- An answer is no longer than the argument of its call. -/
@[expose] def shorter₂ (x : oneCall₂.toPFunctor.A) (d : oneCall₂.toPFunctor.B x) : Prop :=
  d.length ≤ x.2.length

/-- Whether a head is not an application of doubling. -/
def notDouble : (signature oneCall₂).Head → Bool
  | ⟨_, .inl (.prim (a := .base _) (b := .base _) p)⟩ => p
  | _ => true

/-- The loop applies reversal alone, by the Boolean test of its heads. -/
theorem revLoop_prims {p : twoPrims.Prim (.base ()) (.base ())}
    (hp : ⟨.base (), .base (), p⟩ ∈ revLoop.prims) : p = true :=
  (revLoop.headsSubsetB_iff {h | notDouble h = true}).1 (by decide)
    (show primHead ⟨.base (), .base (), p⟩ ∈ revLoop.heads from hp)

/-- The leaf bound holds of a term that does not apply doubling, over a ground with doubling at one
unit, which no constant covers. -/
example : ∃ L : ℕ, ∀ (η : FOEnv twoPrims [.nat, .base ()]) (m : ℕ∞),
    FreeM.IsChargeBoundUnder (revLoop.eval twoPrice (toEnv _ η)) (Sum.elim lengthCharge₂ id)
      (allowsLeft shorter₂) m →
    FreeM.wpFold (OpSpec.demonicUnder (allowsLeft shorter₂))
      (revLoop.eval twoPrice (toEnv _ η)) fun v =>
        (twoRepr.leafMax (.base ()) (toFO (B := twoPrims) (.base ()) trivial v) : ℕ∞) ≤
          max (twoRepr.leafMaxEnv _ η : ℕ∞) ((L : ℕ∞) + m) :=
  revLoop_firstOrder.exists_leafMax_le (π := twoPrice) (q := lengthCharge₂) (allows := shorter₂)
    twoRepr
    (fun _ => ⟨0, fun x d hd =>
      show ((d.length : ℕ) : ℕ∞) ≤ (x.length : ℕ∞) + ((0 : ℕ) : ℕ∞) by
        simpa [shorter₂] using hd⟩)
    (fun p hp => Ground.BasePrim.elim (fun _ _ p hp => ⟨0, fun x => by
      obtain rfl := revLoop_prims hp
      change ((x.reverse.length : ℕ) : ℕ∞) ≤ (x.length : ℕ∞) + ((0 : ℕ) : ℕ∞)
      simp⟩) p hp)
    ⟨trivial, trivial, trivial⟩ trivial

/-! ## Prices that do not cover results -/

/-- Words, with doubling as the one primitive. -/
abbrev doubling : Ground.{0} :=
  Ground.ofBase Unit (fun _ => List Bool) (fun _ _ => Unit) fun _ x => x ++ x

/-- No calls. -/
abbrev noCalls : Effect doubling where
  E := Empty
  dom e := e.elim
  cod e := e.elim

/-- Words by their length, counters by themselves, and the unit by `0`. -/
@[expose] def doublingRepr : LeafRepr polySize doubling :=
  ⟨fun _ => (List.length : List Bool → ℕ), id, fun _ => 0⟩

/-- The context of a counter and a word. -/
abbrev doublingCtx : List (Ty doubling.G) := [.nat, .base ()]

/-- Every step and every doubling at one unit. -/
@[expose] def unitPrice : Price doubling ℕ∞ := ⟨1, fun _ _ => 1⟩

/-- `x ++ x`, for the word `x` of the context. -/
def doubleTerm : Tm noCalls doublingCtx (.base ()) :=
  Tm.prim (B := doubling) (a := .base ()) (b := .base ()) () (Tm.var (.succ .zero))

/-- **Doubling at one unit breaks the leaf bound.** Within a budget of one unit, doubling a word of
length `L + 1` returns a word of length `2 * (L + 1)`, above the largest of `L + 1` and `L` plus
the budget. -/
theorem not_exists_leafMax_le_double : ¬ ∃ L : ℕ, ∀ (η : FOEnv doubling doublingCtx) (m : ℕ∞),
    FreeM.IsChargeBoundUnder (doubleTerm.eval unitPrice (toEnv doublingCtx η))
      (Sum.elim (fun _ => 0) id) (allowsLeft fun _ _ => True) m →
    FreeM.wpFold (OpSpec.demonicUnder (allowsLeft fun _ _ => True))
      (doubleTerm.eval unitPrice (toEnv doublingCtx η)) fun v =>
        (doublingRepr.leafMax (.base ()) (toFO (B := doubling) (.base ()) trivial v) : ℕ∞) ≤
          max (doublingRepr.leafMaxEnv doublingCtx η : ℕ∞) ((L : ℕ∞) + m) := by
  rintro ⟨L, h⟩
  have hres := h (0, List.replicate (L + 1) true, ()) 1
    ⟨by simp [unitPrice], fun _ _ => by simp [unitPrice]⟩ PUnit.unit
    trivial
  change (((List.replicate (L + 1) true ++ List.replicate (L + 1) true).length : ℕ) : ℕ∞) ≤
    max ((max 0 (max (List.replicate (L + 1) true).length 0) : ℕ) : ℕ∞) ((L : ℕ∞) + 1) at hres
  simp only [List.length_append, List.length_replicate] at hres
  have hle : ((L + 1 + (L + 1) : ℕ) : ℕ∞) ≤ ((max (L + 1) (L + 1) : ℕ) : ℕ∞) := by
    refine hres.trans (le_of_eq ?_)
    simp
  have := Nat.cast_le.1 hle
  omega

end PolyFunTest.CostDLeafBound
