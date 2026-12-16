/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cursor.Sum

/-!
# Pulling a specification back along a stateful handler

A stateful handler implements each operation of `P` by a program over `Q` that reads and writes a
state. `PFunctor.OpSpec.statePullback` reads a call of `P` in a state by folding a specification
of `Q` over that program, so its carrier is a function of the state. Folding the pullback over a
program of `P` is folding the specification over the run of the handled program
(`PFunctor.FreeM.wpFold_run_liftM`), so every statement about specifications with a carrier
`σ → l` applies to runs of stateful handlers.
-/

public section

universe uA uB uA₂ uB₂ w

namespace PFunctor

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}} {l : Type w} {σ : Type uB}

/-- Pull a specification of `Q` back along a stateful handler: a call at `a` in the state `s` is
specified by the fold of `Ψ` over the handler's program for `a` run from `s`. -/
@[expose] def OpSpec.statePullback (handler : (a : P.A) → StateT σ (FreeM Q) (P.B a))
    (Ψ : OpSpec Q l) : OpSpec P (σ → l) :=
  fun a k s => FreeM.wpFold Ψ ((handler a).run s) fun z => k z.1 z.2

/-- The pullback of a monotone specification is monotone. -/
theorem OpSpec.statePullback_monotone [Preorder l]
    (handler : (a : P.A) → StateT σ (FreeM Q) (P.B a)) {Ψ : OpSpec Q l} (hΨ : Ψ.Monotone) :
    (Ψ.statePullback handler).Monotone :=
  fun _ _ _ hk _ => FreeM.wpFold_mono hΨ _ fun z => hk z.1 z.2

/-- The pullback of an additive specification is additive. -/
theorem OpSpec.statePullback_additive [Add l]
    (handler : (a : P.A) → StateT σ (FreeM Q) (P.B a)) {Ψ : OpSpec Q l} (hΨ : Ψ.Additive) :
    (Ψ.statePullback handler).Additive :=
  fun a k₁ k₂ => funext fun s =>
    FreeM.wpFold_add hΨ ((handler a).run s) (fun z => k₁ z.1 z.2) fun z => k₂ z.1 z.2

namespace FreeM

/-- Folding a specification over the run of a program through a stateful handler is folding its
pullback over the program. -/
theorem wpFold_run_liftM {α : Type uB} (handler : (a : P.A) → StateT σ (FreeM Q) (P.B a))
    (Ψ : OpSpec Q l) (program : FreeM P α) (post : α → σ → l) (state : σ) :
    wpFold Ψ ((program.liftM handler).run state) (fun z => post z.1 z.2) =
      wpFold (Ψ.statePullback handler) program post state := by
  induction program generalizing state with
  | pure result => rfl
  | lift_bind a next ih =>
    change wpFold Ψ ((handler a >>= fun b => (next b).liftM handler).run state)
      (fun z => post z.1 z.2) = _
    rw [StateT.run_bind]
    change wpFold Ψ (FreeM.bind ((handler a).run state)
      fun p : P.B a × σ => ((next p.1).liftM handler).run p.2) (fun z => post z.1 z.2) = _
    rw [wpFold_bind']
    exact congrArg (wpFold Ψ ((handler a).run state)) (funext fun p => ih p.1 p.2)

end FreeM

end PFunctor
