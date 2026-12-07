/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds

public import PolyFunFrontier.Realizability.MultiTape
public import PolyFun.Realizability.Quantitative.CostLaws
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
public import Mathlib.Data.Vector.Basic
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# Multi-tape machines as a quantitative step class

`QuantitativeStepClass.multiTape` refines `StepClass.multiTapePolyTime` with the time and space
bounds of cslib-frontier's `ComputableInO`. A realizer of `f` bundles bounds `time` and `space`,
both polynomial in the length of the encoded input, with a machine computing `f` within time
`O(time)` and space `O(space)`. Its cost is `time`, and the size of a value is the length of its
encoding, as in `StepClass.multiTapePolyTime`. A realizer is admissible by
`ComputableInO.computableInPolyTime`.

Composition adds the two time bounds, with the second evaluated at the intermediate value, so the
composition law holds exactly with no connection overhead. Projections cost the length of the pair
and pairing costs its two parts.

Sizes do not satisfy `HasProdCost`. Its law `size_prod_le` asks that a pair be encoded within the
sum of its components plus a constant `K`, for every pair of types. No injective encoding of pairs
of bit strings into bit strings does that: the `(n + 1) * 2 ^ n` pairs whose components have total
length `n` would need distinct strings of length at most `n + K`, and there are fewer than
`2 ^ (n + K + 1)` of those (`List.exists_add_lt_length_of_injective`). So no quantitative class
over `StepClass.multiTapePolyTime` whose sizes are encoding lengths has `HasProdCost`, whatever its
pair representation (`multiTape_isEmpty_hasProdCost`). Frontier's pair encoding has length
`2 * |x| + 1 + |y|`, which meets the linear law of `HasProdCostLinear` with factor `2`.

## Main definitions

* `PFunctor.QuantitativeStepClass.MultiTapeRealizer`: polynomial bounds and a machine within them.
* `PFunctor.QuantitativeStepClass.multiTape`: the quantitative step class.

## Main statements

* `List.exists_add_lt_length_of_injective`: no injective encoding of pairs of bit strings has
  constant overhead.
* `PFunctor.QuantitativeStepClass.isEmpty_hasProdCost_of_size_eq_length`: no quantitative class
  over `StepClass.multiTapePolyTime` whose sizes are encoding lengths has `HasProdCost`.
-/

public section

/-! ## Pair encodings with constant overhead -/

/-- **No pair encoding with constant overhead.** An injective encoding of pairs of bit strings as
bit strings encodes some pair with more than `K` bits beyond its components, for every `K`. -/
theorem List.exists_add_lt_length_of_injective {e : List Bool × List Bool → List Bool}
    (he : Function.Injective e) (K : ℕ) :
    ∃ x y : List Bool, x.length + y.length + K < (e (x, y)).length := by
  by_contra! h
  set n := 2 ^ (K + 1) with hn
  -- A split point and a word of length `n` give a pair of total length `n`.
  let split : Fin (n + 1) × List.Vector Bool n → List Bool := fun kw =>
    e (kw.2.1.take kw.1, kw.2.1.drop kw.1)
  have hsplit : Function.Injective split := by
    rintro ⟨k, w⟩ ⟨k', w'⟩ hkw
    have h := he hkw
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    have hk : (k : ℕ) = k' := by
      have := congrArg List.length h₁
      simp only [List.length_take, w.2, w'.2] at this
      have := k.isLt
      have := k'.isLt
      omega
    refine Prod.ext (Fin.ext hk) (Subtype.ext ?_)
    rw [← List.take_append_drop k w.1, ← List.take_append_drop k' w'.1, h₁, h₂]
  let g : Fin (n + 1) × List.Vector Bool n → (i : Fin (n + K + 1)) × List.Vector Bool i :=
    fun kw => ⟨⟨(split kw).length, by
      change (e (kw.2.1.take kw.1, kw.2.1.drop kw.1)).length < n + K + 1
      have := h (kw.2.1.take kw.1) (kw.2.1.drop kw.1)
      simp only [List.length_take, List.length_drop, kw.2.2] at this
      omega⟩, ⟨split kw, rfl⟩⟩
  have hg : Function.Injective g :=
    Function.Injective.of_comp (f := fun s : (i : Fin (n + K + 1)) × List.Vector Bool i => s.2.1)
      hsplit
  have hcard := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_prod, Fintype.card_fin, card_vector, Fintype.card_bool,
    Fintype.card_sigma] at hcard
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)] at hcard
  have hlt := Nat.geomSum_lt (s := Finset.range (n + K + 1)) le_rfl
    fun k hk => Finset.mem_range.1 hk
  have hpow : 2 ^ (n + K + 1) = n * 2 ^ n := by rw [add_assoc, pow_add, hn, mul_comm]
  rw [hpow] at hlt
  exact absurd (hcard.trans_lt hlt) (not_lt.2 (Nat.mul_le_mul_right _ (Nat.le_succ n)))

namespace PFunctor.QuantitativeStepClass

open Turing.MultiTapeTM StepClass

universe u

/-! ## The quantitative step class -/

/-- Executable evidence that `f` runs on multi-tape machines within time `O(time)` and space
`O(space)` on encoded inputs, for bounds polynomial in the length of the encoded input. -/
structure MultiTapeRealizer {A B : Type u} (a : A ↪ List Bool) (b : B ↪ List Bool) (f : A → B) :
    Type u where
  /-- The time bound, up to a constant. -/
  time : A → ℕ
  /-- The space bound, up to a constant. It also bounds the length of the encoded output. -/
  space : A → ℕ
  /-- The time bound is polynomial in the length of the encoded input. -/
  time_poly : PolyBounded (fun x => (a x).length) time
  /-- The space bound is polynomial in the length of the encoded input. -/
  space_poly : PolyBounded (fun x => (a x).length) space
  /-- A machine computes `f` within time `O(time)` and space `O(space)`. -/
  computableInO : ComputableInO f a b time space

namespace MultiTapeRealizer

variable {A B D : Type u} {a : A ↪ List Bool} {b : B ↪ List Bool} {d : D ↪ List Bool}
  {f : A → B} {g : B → D}

/-- A realizer runs in polynomial time. -/
theorem computableInPolyTime (r : MultiTapeRealizer a b f) : ComputableInPolyTime f a b :=
  r.computableInO.computableInPolyTime r.time_poly r.space_poly

/-- The identity copies its input, in linear time and space. -/
@[expose] def id (a : A ↪ List Bool) : MultiTapeRealizer a a _root_.id where
  time x := (a x).length
  space x := (a x).length
  time_poly := .self
  space_poly := .self
  computableInO := .of_eq fun _ => rfl

/-- Sequential composition adds the bounds, the second evaluated at the intermediate value. -/
@[expose] def comp (rf : MultiTapeRealizer a b f) (rg : MultiTapeRealizer b d g) :
    MultiTapeRealizer a d (g ∘ f) where
  time x := rf.time x + rg.time (f x)
  space x := rf.space x + rg.space (f x)
  time_poly := rf.time_poly.add (rg.time_poly.comp rf.computableInPolyTime.polyBounded_length)
  space_poly := rf.space_poly.add (rg.space_poly.comp rf.computableInPolyTime.polyBounded_length)
  computableInO := rg.computableInO.comp rf.computableInO

end MultiTapeRealizer

/-- Multi-tape machines as a quantitative step class: a realizer is a `MultiTapeRealizer`, its cost
is its time bound, and the size of a value is the length of its encoding. -/
@[expose] def multiTape : QuantitativeStepClass.{u, u, u} multiTapePolyTime.{u} where
  Realizer a b f := MultiTapeRealizer a b f
  size a x := (a x).length
  cost r x := MultiTapeRealizer.time r x
  admissible r := MultiTapeRealizer.computableInPolyTime r

/-- Composition adds the time bounds exactly, with no connection overhead. -/
@[expose] def multiTape.exactComposition : multiTape.{u}.ExactComposition where
  identity a := MultiTapeRealizer.id a
  compose rf rg := MultiTapeRealizer.comp rf rg
  composeOverhead _ _ _ := 0
  cost_compose_eq _ _ _ := rfl

instance multiTape.instHasComposition : multiTape.{u}.HasComposition :=
  multiTape.exactComposition.toHasComposition

instance multiTape.instHasExactComposition : multiTape.{u}.HasExactComposition :=
  multiTape.exactComposition.toHasExactComposition

/-- Identity costs the length of its input, and composition has no overhead. -/
instance multiTape.instHasCompositionCost : multiTape.{u}.HasCompositionCost where
  overhead := _root_.id
  monotone_overhead := monotone_id
  cost_identity_le _ _ := le_rfl
  composeOverhead_le _ _ _ := Nat.zero_le _

/-- Frontier's projections cost the length of the pair, and pairing costs its two parts. -/
instance multiTape.instHasProd : multiTape.{u}.HasProd where
  fst a b :=
    ⟨fun z => (encPair a b z).length, fun z => (encPair a b z).length, .self, .self, .fst a b⟩
  snd a b :=
    ⟨fun z => (encPair a b z).length, fun z => (encPair a b z).length, .self, .self, .snd a b⟩
  pair rf rg := ⟨fun x => MultiTapeRealizer.time rf x + MultiTapeRealizer.time rg x,
    fun x => MultiTapeRealizer.space rf x + MultiTapeRealizer.space rg x,
    rf.time_poly.add rg.time_poly, rf.space_poly.add rg.space_poly,
    rf.computableInO.prod rg.computableInO⟩

/-! ## The product size law -/

/-- No quantitative class over `StepClass.multiTapePolyTime` whose sizes are encoding lengths
has `HasProdCost`, whatever its pair representation and product code. -/
theorem isEmpty_hasProdCost_of_size_eq_length
    (Q : QuantitativeStepClass.{0, 0, 0} multiTapePolyTime)
    (hsize : ∀ {A : Type} (a : A ↪ List Bool) (x : A), Q.size a x = (a x).length)
    (P : multiTapePolyTime.HasProd) (QP : @QuantitativeStepClass.HasProd _ Q P) :
    IsEmpty (@HasProdCost _ Q P QP) := by
  refine ⟨fun PC => ?_⟩
  obtain ⟨x, y, hxy⟩ := List.exists_add_lt_length_of_injective
    (P.prod encBits encBits).injective PC.sizeOverhead
  have := PC.size_prod_le encBits encBits x y
  simp only [hsize] at this
  exact absurd this (not_le.2 hxy)

/-- `multiTape` has no `HasProdCost`. -/
theorem multiTape_isEmpty_hasProdCost : IsEmpty multiTape.{0}.HasProdCost :=
  isEmpty_hasProdCost_of_size_eq_length multiTape (fun _ _ => rfl) _ _

/-- Frontier's pair encoding has length `2 * |x| + 1 + |y|`: the product laws hold with the linear
size law of factor `2` and overhead `1`, projections cost the length of the pair, and pairing
costs its parts plus nothing. -/
instance multiTape.instHasProdCostLinear : multiTape.{u}.HasProdCostLinear where
  sizeFactor := 2
  sizeOverhead := 1
  size_prod_le a b x y := by
    change (encPair a b (x, y)).length ≤ 2 * ((a x).length + (b y).length) + 1
    rw [length_encPair]
    dsimp only
    omega
  overhead := _root_.id
  monotone_overhead := monotone_id
  cost_fst_le _ _ _ := le_rfl
  cost_snd_le _ _ _ := le_rfl
  cost_pair_le _ _ _ := Nat.le_add_right _ _

end PFunctor.QuantitativeStepClass
