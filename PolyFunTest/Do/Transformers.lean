/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Control.Do.Spec
public import PolyFun.Control.Do.Run
public import PolyFun.Control.Do.MOfFn
public import PolyFunTest.Do.Fixtures

/-!
# The transformers' constructors, lifts, runners and loops on core's `vcgen`

The rules of `PolyFun.Control.Do.Spec` for `StateT.mk`, `StateT.lift`, running a `StateT` with
the state discarded, `OptionT.mk`, `ExceptT.mk`, `ExceptT.lift`, running an `OptionT` or `ExceptT`
into a postcondition of the returned option or result, `List.mapM` with a loop invariant, and the
sequence combinators `<*` and `*>`, and the rule of `PolyFun.Control.Do.MOfFn` for `Fin.mOfFn`
with a loop invariant, each over core's `Prop` reading of `Id`,
where the matcher applies the rule to the constructor, lift or runner before `vcgen` looks inside;
`Fin.mOfFn` over `StateT`, with a state-passing invariant; and both outcomes of `guard`
under propositional and lattice-valued readings.
-/

public section

open Std.WP

set_option experimental.vcgen true

namespace PolyFunTest.Transformers

/- `StateT.lift` through the base computation. -/
example : ⦃ fun _ => True ⦄ (StateT.lift (pure true : Id Bool) : StateT Nat Id Bool)
    ⦃ fun b _ => b = true ⦄ := by
  vcgen

/- A handler written with `StateT.mk` runs its body at the incoming state. -/
example : ⦃ fun _ => True ⦄ (StateT.mk fun s => (pure (true, s + 1) : Id (Bool × Nat)) :
    StateT Nat Id Bool) ⦃ fun _ s => 0 < s ⦄ := by
  vcgen
  simp

/- Running a `StateT` program at a state, with the final state discarded. -/
example : ⦃ True ⦄ ((do
      let b ← StateT.lift (pure true : Id Bool)
      set (1 : Nat)
      pure b : StateT Nat Id Bool).run' 0) ⦃ fun b => b = true ⦄ := by
  vcgen

/- Running a transformer exposes the initial state or environment to core. The
postcondition on state observes both the returned value and the final state. -/
example (n : Nat) : wp ((do
    let x ← get
    set (x + 1)
    pure x : StateT Nat Id Nat).run n)
    (fun z => z.1 = n ∧ z.2 = n + 1) Lean.Order.bot := by
  rw [StateT.wp_run_eq]
  vcgen

example (n : Nat) : wp ((do
    let x ← read
    pure (x + 1) : ReaderT Nat Id Nat).run n)
    (fun z => z = n + 1) Lean.Order.bot := by
  rw [ReaderT.wp_run_eq]
  vcgen

/- The equations need no monad structure on the base, only an interpretation of the run's type.
Asking for `[Monad m]` or `[WPMonad m _ _]` in the state equation breaks this. -/
example {m : Type → Type} [WP (m (Nat × Nat)) (Nat × Nat) Prop EStack⟨⟩] (x : StateT Nat m Nat)
    (h : ∀ s, wp x (fun a s' => a ≤ s') Lean.Order.bot s) (n : Nat) :
    wp (x.run n) (fun z => z.1 ≤ z.2) Lean.Order.bot := by
  rw [StateT.wp_run_eq]
  exact h n

/- `vcgen` has no rule for a run, so a run inside a bind goes through a triple about the run. The
continuation reads the final state, which a rule that restored the initial one would get wrong. -/
example {m : Type → Type} [Monad m] [WPMonad m Prop EStack⟨⟩] (n : Nat) :
    ⦃ True ⦄ (do
      let z ← (do let x ← get; set (x + 1); pure x : StateT Nat m Nat).run n
      pure z.2 : m Nat) ⦃ fun k => k = n + 1 ⦄ := by
  have h : ⦃ True ⦄ (do let x ← get; set (x + 1); pure x : StateT Nat m Nat).run n
      ⦃ fun z => z.2 = n + 1 ⦄ := by
    rw [Triple.iff, StateT.wp_run_eq]
    vcgen
  vcgen [h]

/- An `OptionT` lift succeeds; running it observes the option. -/
example : ⦃ True ⦄ (OptionT.lift (pure true : Id Bool) : OptionT Id Bool).run
    ⦃ fun o => o = some true ⦄ := by
  vcgen

/- `OptionT.mk` is read through the option its body returns. -/
example : ⦃ True ⦄ (OptionT.mk (pure (some true) : Id (Option Bool)) : OptionT Id Bool).run
    ⦃ fun o => o = some true ⦄ := by
  vcgen
  simp [Lean.Order.pushOption]

/- An `ExceptT` lift succeeds; running it observes the result. -/
example : ⦃ True ⦄ (ExceptT.lift (pure true : Id Bool) : ExceptT String Id Bool).run
    ⦃ fun r => r = .ok true ⦄ := by
  vcgen

/- `ExceptT.mk` is read through the result its body returns. -/
example : ⦃ True ⦄ (ExceptT.mk (pure (.ok true) : Id (Except String Bool)) :
    ExceptT String Id Bool).run ⦃ fun r => r = .ok true ⦄ := by
  vcgen
  simp [Lean.Order.pushExcept]

/- `List.mapM` with an invariant relating the outputs so far to the elements consumed. -/
example : ⦃ True ⦄ ([1, 2, 3].mapM fun n => (pure (n + 1) : Id Nat))
    ⦃ fun bs => bs.length = 3 ⦄ := by
  vcgen invariants
    · fun pref _ bs => bs.length = pref.length
  all_goals simp_all

/- `Fin.mOfFn` with an invariant on the results collected so far: after `k` steps, the result at
each index is twice that index. -/
example (n : Nat) : ⦃ True ⦄ (Fin.mOfFn n fun i => (pure (2 * i.val) : Id Nat))
    ⦃ fun v => ∀ i, v i = 2 * i.val ⦄ := by
  vcgen invariants
    · fun _ v => ∀ i, v i = 2 * i.val
  · exact Fin.elim0 ‹_›
  · rename_i k hk v hv i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hv i

/-- A `Fin.mOfFn` family whose steps each advance a counter. -/
def countSteps (n : Nat) : StateT Nat Id (Fin n → Nat) :=
  Fin.mOfFn n fun i => do
    modify (· + 1)
    pure i.val

/- Over `StateT`, the invariant is state-passing: after `k` steps the counter has advanced by
`k`. -/
example (n : Nat) : ⦃ fun s => s = 0 ⦄ countSteps n ⦃ fun _ s => s = n ⦄ := by
  vcgen [countSteps] invariants
    · fun k _ s => s = k
  simp_all

/- The sequence combinators keep the first, respectively the second, value. -/
example : ⦃ True ⦄ ((pure true : Id Bool) <* (pure 0 : Id Nat)) ⦃ fun b => b = true ⦄ := by
  vcgen

example : ⦃ True ⦄ ((pure 0 : Id Nat) *> (pure true : Id Bool)) ⦃ fun b => b = true ⦄ := by
  vcgen

/-! ## Propositional and quantitative guards -/

example : ⦃ True ⦄ (guard (2 < 1) : OptionT Id Unit)
    ⦃ fun _ => False; estack⟨fun _ => True⟩ ⦄ := by
  vcgen
  exact absurd ‹2 < 1› (by decide)

section Lattice

open scoped PolyFunTest.Det.ENatWP

/- A successful guard preserves the extended-natural postcondition. -/
example : ⦃ (3 : ℕ∞) ⦄ (do guard (1 < 2); OptionT.lift (pure 3 : Det ℕ∞) : OptionT Det ℕ∞)
    ⦃ fun n => n; estack⟨fun _ => 0⟩ ⦄ := by
  vcgen
  exact absurd ‹¬ (1 < 2)› (by decide)

end Lattice

end PolyFunTest.Transformers
