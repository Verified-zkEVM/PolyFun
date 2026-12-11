/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Monad.Support
public import PolyFun.PFunctor.Handler.Stateful.Combinators

/-!
# Projections of stateful handlers

`Stateful.IsProjection decorated base inv proj` says that the state map
`proj : S → T` projects the stateful handler `decorated` onto `base` on the
states satisfying `inv`. From an `inv` state, every possible next state of a
`decorated` step satisfies `inv` again, and projecting the step's state gives
the step of `base` from the projected state. Possible results are read through
`MonadAttach.support` in the base monad `m`.

Use `IsProjection.run_eq` when a representation invariant justifies the state map. For
example, a handler may answer from a redundant field `d` by returning `d / 2`. To project
its state `(n, d)` to `n`, show that `d = 2 * n` holds initially, every possible successor
preserves it, and each projected step agrees with the base handler. In an `Option` handler
a failing step has no successors, but its projected computation must still agree on failure.

`IsProjection.fst_map_run_eq` forgets the final states on both sides. Its conclusion is an
equality in the base monad, so a caller can substitute one value computation for the other.
When the one-step equation holds everywhere, `Stateful.run_map_eq_of_apply_map_eq` needs
only a lawful monad.

`run_fixSnd_of_snd_invariant` handles a read-only parameter in the second component. Here the
state map sends `s` to `(s, t₀)`. The caller can restore the full final state because each
possible successor of a state with second component `t₀` still has second component `t₀`.

## Main definitions

* `PFunctor.Handler.Stateful.IsProjection`: a state map projects one stateful handler onto
  another on the states that satisfy an invariant.

## Main statements

* `PFunctor.Handler.Stateful.IsProjection.run_eq`: from an invariant state, projecting a run
  gives the base run from the projected state.
* `PFunctor.Handler.Stateful.IsProjection.fst_map_run_eq`: dropping the final states of those
  two runs gives equal computations in the base monad.
* `PFunctor.Handler.Stateful.run_fixSnd_of_snd_invariant`: when every possible successor keeps
  a fixed second component, restoring it after a run of `fixSnd` gives the full run.
-/

public section

universe u v uA

namespace PFunctor
namespace Handler
namespace Stateful

open MonadAttach

variable {m : Type u → Type v} [Monad m] [MonadAttach m] {S T : Type u}
variable {P : PFunctor.{uA, u}}

/-- The state map `proj` projects `decorated` onto `base` on the states
satisfying `inv`. Every possible step of `decorated` from an `inv` state stays in
`inv`, and projecting its state gives the step of `base` from the projected
state. -/
structure IsProjection (decorated : Stateful m S P) (base : Stateful m T P)
    (inv : S → Prop) (proj : S → T) : Prop where
  /-- Every possible next state of a step from an `inv` state satisfies `inv`. -/
  preserves_inv : ∀ a s, inv s → ∀ r ∈ support ((decorated a).run s), inv r.2
  /-- Projecting the state of a step from an `inv` state gives the step of `base`. -/
  map_run : ∀ a s, inv s →
    Prod.map _root_.id proj <$> (decorated a).run s = (base a).run (proj s)

namespace IsProjection

variable {decorated : Stateful m S P} {base : Stateful m T P}
variable {inv : S → Prop} {proj : S → T}

/-- A projection of one step is a projection of every finite program: running
from an `inv` state and projecting the final state is running `base` from the
projected state. -/
theorem run_eq [LawfulMonad m] [WeaklyLawfulMonadAttach m]
    (h : IsProjection decorated base inv proj) {α : Type u} :
    ∀ (x : FreeM P α) (s : S), inv s →
      Prod.map _root_.id proj <$> decorated.run x s = base.run x (proj s)
  | .pure a, s, _ => by simp
  | .liftBind a k, s, hs => by
    rw [run_liftBind, run_liftBind, map_bind, ← h.map_run a s hs, bind_map_left]
    exact bind_congr_of_forall_mem_support _ fun r hr =>
      run_eq h (k r.1) r.2 (h.preserves_inv a s hs r hr)

/-- From an `inv` state, discarding both final states gives equal computations of the value in
`m`. This retains the base effects, including failure or the order of results in a list. -/
theorem fst_map_run_eq [LawfulMonad m] [WeaklyLawfulMonadAttach m]
    (h : IsProjection decorated base inv proj) {α : Type u} (x : FreeM P α) (s : S)
    (hs : inv s) :
    Prod.fst <$> decorated.run x s = Prod.fst <$> base.run x (proj s) := by
  rw [← h.run_eq x s hs, Functor.map_map]
  rfl

/-- With the trivial invariant, a projection is a state map commuting with every
step. -/
theorem of_map_run
    (hproj : ∀ a s, Prod.map _root_.id proj <$> (decorated a).run s = (base a).run (proj s)) :
    IsProjection decorated base (fun _ => True) proj where
  preserves_inv _ _ _ _ _ := trivial
  map_run a s _ := hproj a s

/-- The identity state map projects every handler onto itself. -/
theorem refl [LawfulMonad m] (h : Stateful m S P) :
    IsProjection h h (fun _ => True) _root_.id :=
  of_map_run fun a s => by simp [Prod.map_id]

end IsProjection

/-- If every possible step from `(s, t₀)` returns a state with second component `t₀`, then
reinstating `t₀` at the end of a `fixSnd` run recovers the full run. A handler may read `t₀`
to choose its answers. -/
theorem run_fixSnd_of_snd_invariant [LawfulMonad m] [WeaklyLawfulMonadAttach m]
    (h : Stateful m (S × T) P) (t₀ : T)
    (hfixed : ∀ a s, ∀ r ∈ support ((h a).run (s, t₀)), r.2.2 = t₀)
    {α : Type u} (x : FreeM P α) (s : S) :
    Prod.map _root_.id (fun s' => (s', t₀)) <$> (fixSnd h t₀).run x s = h.run x (s, t₀) := by
  refine run_map_eq_of_apply_map_eq (fixSnd h t₀) h (fun s' => (s', t₀)) ?_ x s
  intro a s
  rw [fixSnd_apply_run, Functor.map_map, ← bind_pure_comp]
  calc
    _ = ((h a).run (s, t₀) >>= pure) := by
      apply bind_congr_of_forall_mem_support
      rintro ⟨b, s', t'⟩ hr
      obtain rfl := hfixed a s (b, s', t') hr
      rfl
    _ = _ := bind_pure _

end Stateful
end Handler
end PFunctor
