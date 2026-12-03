/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Control.Do.Spec
public import PolyFun.Control.Monad.Support.WP

/-!
# Loop rules for monadic support

`for` loops elaborate to `forIn` / `forIn'` over the iterated container, and `forM` / `foldlM`
are their common special cases. Under the demonic interpretation `wp x post = AllOutputs post x`
(`MonadAttach.toWPMonadDemonic`), core's list-loop specifications `Spec.forIn'_list`,
`Spec.forIn_list`, and `Spec.foldlM_list`, together with the `forM` rule `Spec.forM_list` of
`PolyFun/Control/Do/Spec.lean`, give invariant rules for the "always" judgment. The angelic
interpretation (`MonadAttach.toWPMonadAngelic`) gives the "sometimes" rules from the list
specifications for `forIn` and `forIn'`. The rules use support judgments directly,
without `vcgen` or `Triple`. Containers whose loop is the loop over the
list `ForIn.toList` computes (`Std.Internal.PureForIn`: lists, arrays, ranges, slices, iterators,
and `Option` / `Vector` via `ToCslib.Control.ForIn`) reduce to the list rules.

Invariants follow core's shape: a predicate on the elements consumed so far, the elements
remaining, and the accumulator. The rules are directed reasoning steps, not equations, and are
therefore untagged. The rules take a lawful monad. For attachment, the universal rules require
`LawfulMonadAttach` and the existential rules require `ExactMonadAttach`.

## Main statements

- `MonadAttach.allOutputs_forIn_list_of_inv`, `MonadAttach.allOutputs_forIn'_list_of_inv`:
  invariant rules for every possible output of a `for` loop over a list.
- `MonadAttach.allOutputs_foldlM_list_of_inv`, `MonadAttach.allOutputs_forM_list_of_inv`: the
  same rules for `List.foldlM` and `List.forM`.
- `MonadAttach.allOutputs_forIn_of_pureForIn`: the invariant rule for every
  `Std.Internal.PureForIn` container.
- `MonadAttach.someOutput_forIn_list_of_inv`, `MonadAttach.someOutput_forIn'_list_of_inv`: under
  exact support, some possible output of the loop satisfies the invariant.
-/

@[expose] public section

universe u v w w'

open Std.WP

namespace MonadAttach

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [MonadAttach m]
  {ι : Type w} {β : Type u}

section Demonic

variable [LawfulMonadAttach m]

/-! ## Lists -/

/-- `allOutputs_forIn_list_of_inv` for `forIn'`, whose body also receives a proof that the
element belongs to the list. -/
theorem allOutputs_forIn'_list_of_inv {xs : List ι} {init : β}
    {f : (a : ι) → a ∈ xs → β → m (ForInStep β)} (inv : List ι → List ι → β → Prop)
    (step : ∀ pref cur suff (h : xs = pref ++ cur :: suff) b, inv pref (cur :: suff) b →
      AllOutputs (fun r => match r with
        | .yield b' => inv (pref ++ [cur]) suff b'
        | .done b' => inv xs [] b') (f cur (by simp [h]) b))
    (hinit : inv [] xs init) : AllOutputs (inv xs []) (forIn' xs init f) := by
  let inst := toWPMonadDemonic (m := m)
  exact (toWPMonadDemonic_triple_iff _ _ _ _).mp
    (Spec.forIn'_list (m := m) inv (eposts := Lean.Order.bot) fun pref cur suff h b =>
      (toWPMonadDemonic_triple_iff _ _ _ _).mpr (step pref cur suff h b)) hinit

/-- If the invariant holds initially and every possible step result meets its obligation,
then every loop result satisfies `inv xs []`. To yield, advance the invariant by one element.
To exit early, establish the final invariant directly. -/
theorem allOutputs_forIn_list_of_inv {xs : List ι} {init : β} {f : ι → β → m (ForInStep β)}
    (inv : List ι → List ι → β → Prop)
    (step : ∀ pref cur suff, xs = pref ++ cur :: suff → ∀ b, inv pref (cur :: suff) b →
      AllOutputs (fun r => match r with
        | .yield b' => inv (pref ++ [cur]) suff b'
        | .done b' => inv xs [] b') (f cur b))
    (hinit : inv [] xs init) : AllOutputs (inv xs []) (forIn xs init f) := by
  let inst := toWPMonadDemonic (m := m)
  exact (toWPMonadDemonic_triple_iff _ _ _ _).mp
    (Spec.forIn_list (m := m) inv (eposts := Lean.Order.bot) fun pref cur suff h b =>
      (toWPMonadDemonic_triple_iff _ _ _ _).mpr (step pref cur suff h b)) hinit

/-- `allOutputs_forIn_list_of_inv` with an invariant on the accumulator alone. -/
theorem allOutputs_forIn_list_of_const_inv {xs : List ι} {init : β} {f : ι → β → m (ForInStep β)}
    (inv : β → Prop)
    (step : ∀ cur ∈ xs, ∀ b, inv b →
      AllOutputs (fun r => match r with | .yield b' => inv b' | .done b' => inv b') (f cur b))
    (hinit : inv init) : AllOutputs inv (forIn xs init f) :=
  allOutputs_forIn_list_of_inv (fun _ _ b => inv b)
    (fun _ cur _ h b hb =>
      step cur (by rw [h]; exact List.mem_append_right _ (List.Mem.head _)) b hb)
    hinit

/-- The demonic invariant rule for `List.foldlM`: every possible result of each step
re-establishes the invariant one element further on. -/
theorem allOutputs_foldlM_list_of_inv {xs : List ι} {init : β} {f : β → ι → m β}
    (inv : List ι → List ι → β → Prop)
    (step : ∀ pref cur suff, xs = pref ++ cur :: suff → ∀ b, inv pref (cur :: suff) b →
      AllOutputs (fun b' => inv (pref ++ [cur]) suff b') (f b cur))
    (hinit : inv [] xs init) : AllOutputs (inv xs []) (xs.foldlM f init) := by
  let inst := toWPMonadDemonic (m := m)
  exact (toWPMonadDemonic_triple_iff _ _ _ _).mp
    (Spec.foldlM_list (m := m) inv (eposts := Lean.Order.bot) fun pref cur suff h b =>
      (toWPMonadDemonic_triple_iff _ _ _ _).mpr (step pref cur suff h b)) hinit

/-- The demonic invariant rule for `List.forM`, with an invariant on the consumed and remaining
elements only. -/
theorem allOutputs_forM_list_of_inv {xs : List ι} {f : ι → m PUnit}
    (inv : List ι → List ι → Prop)
    (step : ∀ pref cur suff, xs = pref ++ cur :: suff → inv pref (cur :: suff) →
      AllOutputs (fun _ => inv (pref ++ [cur]) suff) (f cur))
    (hinit : inv [] xs) : AllOutputs (fun _ => inv xs []) (xs.forM f) := by
  let inst := toWPMonadDemonic (m := m)
  rw [List.forM_eq_forM]
  exact (toWPMonadDemonic_triple_iff _ _ _ _).mp
    (Spec.forM_list (m := m) (fun pref suff _ => inv pref suff) (epost := Lean.Order.bot)
      fun pref cur suff h => (toWPMonadDemonic_triple_iff _ _ _ _).mpr (step pref cur suff h))
    hinit

/-! ## Containers iterating over a list -/

/-- `allOutputs_forIn_list_of_inv` for every container whose loop is the loop over the list
`ForIn.toList xs`. -/
theorem allOutputs_forIn_of_pureForIn {ρ : Type w'} [ForIn m ρ ι] [ForIn Id ρ ι]
    [Std.Internal.PureForIn m ρ ι] (xs : ρ) {init : β} {f : ι → β → m (ForInStep β)}
    (inv : List ι → List ι → β → Prop)
    (step : ∀ pref cur suff, ForIn.toList xs = pref ++ cur :: suff → ∀ b,
      inv pref (cur :: suff) b →
      AllOutputs (fun r => match r with
        | .yield b' => inv (pref ++ [cur]) suff b'
        | .done b' => inv (ForIn.toList xs) [] b') (f cur b))
    (hinit : inv [] (ForIn.toList xs) init) :
    AllOutputs (inv (ForIn.toList xs) []) (forIn xs init f) := by
  rw [Std.Internal.PureForIn.forIn_eq]
  exact allOutputs_forIn_list_of_inv inv step hinit

end Demonic

section Angelic

variable [ExactMonadAttach m]

/-! ## Angelic twins -/

/-- `someOutput_forIn_list_of_inv` for `forIn'`, whose body also receives a proof that the
element belongs to the list. -/
theorem someOutput_forIn'_list_of_inv {xs : List ι} {init : β}
    {f : (a : ι) → a ∈ xs → β → m (ForInStep β)} (inv : List ι → List ι → β → Prop)
    (step : ∀ pref cur suff (h : xs = pref ++ cur :: suff) b, inv pref (cur :: suff) b →
      SomeOutput (fun r => match r with
        | .yield b' => inv (pref ++ [cur]) suff b'
        | .done b' => inv xs [] b') (f cur (by simp [h]) b))
    (hinit : inv [] xs init) : SomeOutput (inv xs []) (forIn' xs init f) := by
  let inst := toWPMonadAngelic (m := m)
  exact (toWPMonadAngelic_triple_iff _ _ _ _).mp
    (Spec.forIn'_list (m := m) inv (eposts := Lean.Order.bot) fun pref cur suff h b =>
      (toWPMonadAngelic_triple_iff _ _ _ _).mpr (step pref cur suff h b)) hinit

/-- Suppose the invariant holds initially and each step has some possible result that advances
the invariant by one element or establishes the final invariant on early exit. Then the loop
can return a result satisfying `inv xs []`. -/
theorem someOutput_forIn_list_of_inv {xs : List ι} {init : β} {f : ι → β → m (ForInStep β)}
    (inv : List ι → List ι → β → Prop)
    (step : ∀ pref cur suff, xs = pref ++ cur :: suff → ∀ b, inv pref (cur :: suff) b →
      SomeOutput (fun r => match r with
        | .yield b' => inv (pref ++ [cur]) suff b'
        | .done b' => inv xs [] b') (f cur b))
    (hinit : inv [] xs init) : SomeOutput (inv xs []) (forIn xs init f) := by
  let inst := toWPMonadAngelic (m := m)
  exact (toWPMonadAngelic_triple_iff _ _ _ _).mp
    (Spec.forIn_list (m := m) inv (eposts := Lean.Order.bot) fun pref cur suff h b =>
      (toWPMonadAngelic_triple_iff _ _ _ _).mpr (step pref cur suff h b)) hinit

end Angelic

end MonadAttach
