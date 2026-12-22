/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Extracting one term of an infinite product

An infinite product is its factor at a point `a` times the product along an injection `g` that
misses `a` and reaches every other point where the factor is not one
(`tprod_eq_mul_tprod_comp`). Over an option type, with `g = some`, this is the factor at `none`
times the product over `some` (`tprod_option`). Mathlib states both for finite products
(`Fintype.prod_eq_mul_prod_subtype_ne`, `Fintype.prod_option`), and `finprod_option` for finite
support. The additive forms are `tsum_eq_add_tsum_comp` and `tsum_option`.
-/

public section

-- upstream candidate

variable {α β γ : Type*} [CommMonoid α] [TopologicalSpace α] [ContinuousMul α] [T2Space α]

/-- An infinite product is its factor at `a` times the product along an injection that misses
`a` and reaches every other point where the factor is not one. -/
@[to_additive /-- An infinite sum is its term at `a` plus the sum along an injection that misses
`a` and reaches every other point where the term is not zero. -/]
theorem tprod_eq_mul_tprod_comp {f : β → α} {g : γ → β} (hg : g.Injective) (a : β)
    (hga : ∀ c, g c ≠ a) (hfg : ∀ b, b ≠ a → f b ≠ 1 → b ∈ Set.range g)
    (hf : Multipliable (f ∘ g)) :
    ∏' b, f b = f a * ∏' c, f (g c) := by
  classical
  have hsupp : Function.mulSupport (Function.update f a 1) ⊆ Set.range g := fun b hb => by
    by_cases h : b = a
    · subst h
      simp at hb
    · exact hfg b h (by simpa [Function.update_of_ne h] using hb)
  have hcomp : Function.update f a 1 ∘ g = f ∘ g :=
    funext fun c => Function.update_of_ne (hga c) _ _
  have hupdate : Multipliable (Function.update f a 1) :=
    (hg.multipliable_iff fun x hx => Function.notMem_mulSupport.mp fun h => hx (hsupp h)).mp
      (hcomp ▸ hf)
  rw [hupdate.tprod_eq_mul_tprod_ite' a, ← hg.tprod_eq]
  · exact congrArg _ (tprod_congr fun c => by simp [hga c])
  · intro b hb
    exact hsupp (by simpa [Function.update_apply] using hb)

/-- A product over an option type is the factor at `none` times the product over `some`. -/
@[to_additive /-- A sum over an option type is the term at `none` plus the sum over `some`. -/]
theorem tprod_option (f : Option β → α) (hf : Multipliable (f ∘ some)) :
    ∏' x : Option β, f x = f none * ∏' x : β, f (some x) :=
  tprod_eq_mul_tprod_comp (Option.some_injective β) none Option.some_ne_none
    (fun _ hb _ => (Option.ne_none_iff_exists'.mp hb).imp fun _ h => h.symm) hf
