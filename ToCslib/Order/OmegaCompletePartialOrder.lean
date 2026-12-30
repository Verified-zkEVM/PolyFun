/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.OmegaCompletePartialOrder

/-!
# Least fixed points of continuous maps

Kleene iteration in a pointed omega-complete partial order. The least fixed point of a
continuous map `f` is the supremum of the iterates `⊥, f ⊥, f (f ⊥), …`. The carrier need
not be a complete lattice. In particular, distinct errors and returned values
need not have a common upper bound.

This file adds to Mathlib's Kleene chain the pointed packaging, fixed-point induction, fusion,
and continuity in the recursive body. As the least prefixed point, the result agrees with
`OrderHom.lfp` on a complete lattice with its induced omega-CPO. The file also provides currying,
argument exchange, and
`ContinuousHom.ofEq`, the continuous map between two members of a family of omega-complete
partial orders along an equation of their indices.

## Main definitions

* `OmegaCompletePartialOrder.ContinuousHom.approximants`: the Kleene chain from bottom.
* `OmegaCompletePartialOrder.ContinuousHom.fix`: the least fixed point, the supremum of the
  Kleene chain.
* `OmegaCompletePartialOrder.ContinuousHom.fixContinuous`: `fix` as a continuous map of the
  recursive body.
* `OmegaCompletePartialOrder.ContinuousHom.curry`,
  `OmegaCompletePartialOrder.ContinuousHom.uncurry`,
  `OmegaCompletePartialOrder.ContinuousHom.swapArgs`: currying and argument exchange.
* `OmegaCompletePartialOrder.ContinuousHom.ofEq`: transport between members of a family along an
  equation of indices.

## Main statements

* `OmegaCompletePartialOrder.ContinuousHom.map_fix`: `f.fix` is a fixed point of `f`.
* `OmegaCompletePartialOrder.ContinuousHom.isLeast_fix`: `f.fix` is the least prefixed point.
* `OmegaCompletePartialOrder.ContinuousHom.fix_eq_lfp`: on a complete lattice, `f.fix` is
  `OrderHom.lfp`.
* `OmegaCompletePartialOrder.ContinuousHom.fix_induction`: fixed-point induction.
* `OmegaCompletePartialOrder.ContinuousHom.fix_fusion`: a strict continuous map that commutes
  with the recursive bodies maps one least fixed point to the other.

## Implementation notes

The approximants are Mathlib's `OmegaCompletePartialOrder.fixedPoints.iterateChain` started at
bottom. The unfolding and leastness of `ContinuousHom.fix` are therefore Mathlib's
`OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_mem_fixedPoint` and
`OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_le_prefixedPoint`.
-/

public section

-- upstream candidate: continuous-map constructions over Mathlib's omega-CPO API.

open OmegaCompletePartialOrder

namespace OmegaCompletePartialOrder.ωScottContinuous

/-- A fixed choice between continuous functions is continuous. -/
@[fun_prop] theorem ite {α β : Type*} [OmegaCompletePartialOrder α]
    [OmegaCompletePartialOrder β] (p : Prop) [Decidable p] {f g : α → β}
    (hf : ωScottContinuous f) (hg : ωScottContinuous g) :
    ωScottContinuous (fun x => if p then f x else g x) := by
  by_cases h : p <;> simp only [h, ↓reduceIte] <;> assumption

end OmegaCompletePartialOrder.ωScottContinuous

namespace OmegaCompletePartialOrder.ContinuousHom

variable {α β γ : Type*} [OmegaCompletePartialOrder α]
  [OmegaCompletePartialOrder β] [OmegaCompletePartialOrder γ]

/-- Continuity into a space of continuous maps is pointwise continuity. -/
@[fun_prop] theorem ωScottContinuous_of_apply {f : α → (β →𝒄 γ)}
    (h : ∀ b, ωScottContinuous (fun a => f a b)) : ωScottContinuous f := by
  refine ωScottContinuous.of_monotone_map_ωSup (f := f) ⟨?_, ?_⟩
  · intro a a' haa
    exact fun b => (h b).monotone haa
  · intro c
    ext b
    exact (h b).map_ωSup c

/-- Packaging pointwise continuous functions preserves continuity in their parameter. -/
@[fun_prop] theorem ωScottContinuous_ofFun {f : α → β → γ}
    (h : ∀ a, ωScottContinuous (f a)) (hf : ωScottContinuous f) :
    ωScottContinuous (fun a => ContinuousHom.ofFun (f a) (h a)) := by
  apply ωScottContinuous_of_apply
  intro b
  exact (ωScottContinuous.apply b).comp hf

/-- Curry a continuous map on a product. -/
@[expose] def curry (f : (α × β) →𝒄 γ) : α →𝒄 (β →𝒄 γ) :=
  .ofFun (fun a => .ofFun (fun b => f (a, b))) (by
    apply ωScottContinuous_of_apply
    intro b
    exact f.ωScottContinuous.comp
      (Prod.ωScottContinuous.prodMk ωScottContinuous.id ωScottContinuous.const))

/-- Uncurry a continuous map into a space of continuous maps. -/
@[expose] def uncurry (f : α →𝒄 (β →𝒄 γ)) : (α × β) →𝒄 γ :=
  .ofFun (fun ab => f ab.1 ab.2)

/-- Exchange two continuous arguments. -/
@[expose] def swapArgs (f : α →𝒄 (β →𝒄 γ)) : β →𝒄 (α →𝒄 γ) :=
  curry (.ofFun (fun ba : β × α => f ba.2 ba.1))

section OfEq

variable {ι : Type*} (D : ι → Type*) [∀ i, OmegaCompletePartialOrder (D i)]

/-- The continuous map between two members of a family along an equation of their indices.
It is the identity once the equation is `rfl`. -/
@[expose] def ofEq {i j : ι} (h : i = j) : D i →𝒄 D j :=
  .ofFun (_root_.cast (congrArg D h)) (by subst h; exact ωScottContinuous.id)

theorem ofEq_apply {i j : ι} (h : i = j) (x : D i) :
    ofEq D h x = _root_.cast (congrArg D h) x := rfl

/-- Transport along any equation of an index with itself is the identity. -/
@[simp] theorem ofEq_self {i : ι} (h : i = i) (x : D i) : ofEq D h x = x := rfl

/-- Transport keeps the value, across the equal members of the family. -/
theorem ofEq_heq {i j : ι} (h : i = j) (x : D i) : HEq (ofEq D h x) x := by
  subst h
  rfl

/-- Equality after transport is heterogeneous equality before it. -/
theorem ofEq_eq_iff {i j : ι} (h : i = j) (x : D i) (y : D j) :
    ofEq D h x = y ↔ HEq x y := by
  subst h
  exact ⟨heq_of_eq, eq_of_heq⟩

/-- Successive transports compose. -/
theorem ofEq_ofEq {i j k : ι} (h : i = j) (h' : j = k) (x : D i) :
    ofEq D h' (ofEq D h x) = ofEq D (h.trans h') x := by
  subst h h'
  rfl

/-- Transport keeps the least element. -/
@[simp] theorem ofEq_bot [∀ i, OrderBot (D i)] {i j : ι} (h : i = j) : ofEq D h ⊥ = ⊥ := by
  subst h
  rfl

end OfEq

instance orderBot [OrderBot β] : OrderBot (α →𝒄 β) where
  bot := .const ⊥
  bot_le _ _ := bot_le

variable [OrderBot α] [OrderBot β]

/-- The finite Kleene approximations, starting at bottom. -/
@[expose] def approximants (f : α →𝒄 α) : Chain α :=
  fixedPoints.iterateChain f.toOrderHom ⊥ bot_le

@[simp] theorem approximants_zero (f : α →𝒄 α) : f.approximants 0 = ⊥ := rfl

@[simp] theorem approximants_succ (f : α →𝒄 α) (n : ℕ) :
    f.approximants (n + 1) = f (f.approximants n) :=
  Function.iterate_succ_apply' ..

/-- The least fixed point of a continuous map on a pointed omega-CPO. -/
@[expose] def fix (f : α →𝒄 α) : α := ωSup f.approximants

/-- Unfold one recursive call. -/
theorem map_fix (f : α →𝒄 α) : f f.fix = f.fix :=
  fixedPoints.ωSup_iterate_mem_fixedPoint f ⊥ bot_le

/-- Every finite approximation is below the least fixed point. -/
theorem approximants_le_fix (f : α →𝒄 α) (n : ℕ) : f.approximants n ≤ f.fix :=
  le_ωSup _ n

/-- The least fixed point is below every prefixed point. -/
theorem fix_le (f : α →𝒄 α) {x : α} (h : f x ≤ x) : f.fix ≤ x :=
  fixedPoints.ωSup_iterate_le_prefixedPoint f ⊥ bot_le h bot_le

/-- The least fixed point is the supremum of Mathlib's Kleene chain from bottom. -/
theorem fix_eq_ωSup_iterateChain (f : α →𝒄 α) :
    f.fix = ωSup (fixedPoints.iterateChain f.toOrderHom ⊥ bot_le) := rfl

/-- The least fixed point is the least prefixed point. Together with
`OrderHom.isLeast_lfp_le`, this identifies it with `OrderHom.lfp` whenever the
carrier is also a complete lattice with the same order. -/
theorem isLeast_fix (f : α →𝒄 α) : IsLeast {x | f x ≤ x} f.fix :=
  ⟨(map_fix f).le, fun _ h => fix_le f h⟩

/-- For the omega-CPO structure of a complete lattice, the least fixed point of a
continuous map is its order-theoretic least fixed point. Carriers with a separate
omega-CPO instance, such as function types, use `isLeast_fix` instead. -/
theorem fix_eq_lfp {L : Type*} [CompleteLattice L] (f : L →𝒄 L) :
    f.fix = OrderHom.lfp f.toOrderHom :=
  (isLeast_fix f).unique (OrderHom.isLeast_lfp_le _)

/-- Induction over finite approximations followed by an admissibility step. -/
theorem fix_induction (f : α →𝒄 α) (p : α → Prop)
    (hbot : p ⊥) (hstep : ∀ x, p x → p (f x))
    (hclosed : ∀ c : Chain α, (∀ n, p (c n)) → p (ωSup c)) : p f.fix := by
  apply hclosed
  intro n
  induction n with
  | zero => exact hbot
  | succ n ih => simpa using hstep _ ih

/-- Continuous strict maps commuting with recursive bodies commute with their
least fixed points. Strictness rules out inserting a result at divergence. -/
theorem fix_fusion (f : α →𝒄 α) (g : β →𝒄 β) (h : α →𝒄 β)
    (hbot : h ⊥ = ⊥) (hcomm : ∀ x, h (f x) = g (h x)) :
    h f.fix = g.fix := by
  rw [fix, h.continuous, fix]
  congr 1
  ext n
  change h (f.approximants n) = g.approximants n
  induction n with
  | zero => exact hbot
  | succ n ih => simp only [approximants_succ, hcomm, ih]

/-- Each finite approximation depends continuously on the recursive body. -/
@[fun_prop] theorem ωScottContinuous_approximants (n : ℕ) :
    ωScottContinuous (fun f : α →𝒄 α => f.approximants n) := by
  induction n with
  | zero => exact ωScottContinuous.const
  | succ n ih =>
      simp only [approximants_succ]
      exact ωScottContinuous_apply (f := fun x : α →𝒄 α => x) ωScottContinuous.id ih

/-- Taking the least fixed point depends continuously on the recursive body. -/
@[fun_prop] theorem ωScottContinuous_fix : ωScottContinuous (fix : (α →𝒄 α) → α) := by
  let c : Chain ((α →𝒄 α) →𝒄 α) :=
    ⟨fun n => .ofFun (fun f => f.approximants n) (ωScottContinuous_approximants n),
      fun _ _ h f => f.approximants.monotone h⟩
  exact (ωSup c).ωScottContinuous

/-- Least fixed point as a continuous map, for recursive definitions with
parameters that can themselves contain partial information. -/
@[expose] def fixContinuous : (α →𝒄 α) →𝒄 α := .ofFun fix ωScottContinuous_fix

end OmegaCompletePartialOrder.ContinuousHom
