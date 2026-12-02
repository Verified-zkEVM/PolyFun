/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Monad.Iter

/-!
# Iteration through monad transformers

The state, reader, exception and option transformers preserve iteration (`MonadIter` in
`PolyFun/Control/Monad/Iter.lean`). Each runs the loop in the base monad. `StateT` threads the
state through the loop input, `ReaderT` fixes the environment for the whole loop, and `ExceptT`
and `OptionT` turn failure into an early exit. Over `ITree F` these instances make
`StateT σ (ITree F)`, `ReaderT ρ (ITree F)`, `ExceptT ε (ITree F)` and `OptionT (ITree F)`
iterative. Each transformer is a lawful iterative monad whenever the base is.

## Main definitions

* `StateT.instMonadIter`, `ReaderT.instMonadIter`, `ExceptT.instMonadIter`,
  `OptionT.instMonadIter`: the iteration of each transformer, run as a loop in the base monad.
* `StateT.stateBody`, `ExceptT.exceptBody`, `OptionT.optionBody`: the loop body that the base
  monad runs.
* `StateT.instLawfulMonadIter`, `ReaderT.instLawfulMonadIter`, `ExceptT.instLawfulMonadIter`,
  `OptionT.instLawfulMonadIter`: the iteration laws, inherited from the base monad.

## Main statements

* `StateT.run_iterM` gives the base loop with `StateT.stateBody`.
* `ReaderT.run_iterM` runs the body at the given environment on each iteration.
* `ExceptT.run_iterM` gives the base loop with `ExceptT.exceptBody`.
* `OptionT.run_iterM` gives the base loop with `OptionT.optionBody`.

## Implementation notes

The state and reader instances compare runs pointwise in the state or environment. The exception
and option instances compare the base computations, including their early-exit outcomes.

## References

These instances are the Rocq `InteractionTrees` instances `MonadIter_stateT`, `MonadIter_readerT`,
`MonadIter_eitherT` and `MonadIter_optionT` (`theories/Basics/Basics.v`; [XZHHMPZ20] in
`REFERENCES.md`).
-/

@[expose] public section

universe u v

/-! ## State -/

namespace StateT

variable {m : Type u → Type v} {σ : Type u} [Monad m]

/-- A state-monadic loop body paired with the state: the body of the base loop that
`StateT.instMonadIter` runs. -/
def stateBody {α β γ : Type u} (f : β → StateT σ m (γ ⊕ α)) (p : β × σ) :
    m ((γ × σ) ⊕ (α × σ)) :=
  (fun q => Sum.map (·, q.2) (·, q.2) q.1) <$> (f p.1).run p.2

/-- Run the loop in the base monad, threading the state through the loop state. -/
instance instMonadIter [MonadIter m] : MonadIter (StateT σ m) where
  iterM f init := fun s => iterM (stateBody f) (init, s)

@[simp] theorem run_iterM [MonadIter m] {α β : Type u} (f : β → StateT σ m (β ⊕ α)) (init : β)
    (s : σ) : (iterM f init).run s = iterM (stateBody f) (init, s) :=
  rfl

end StateT

/-! ## Reader -/

namespace ReaderT

variable {m : Type u → Type v} {ρ : Type u}

/-- Run the loop in the base monad with the environment fixed. -/
instance instMonadIter [MonadIter m] : MonadIter (ReaderT ρ m) where
  iterM f init := fun r => iterM (fun b => (f b).run r) init

@[simp] theorem run_iterM [MonadIter m] {α β : Type u} (f : β → ReaderT ρ m (β ⊕ α)) (init : β)
    (r : ρ) :
    (iterM f init).run r = iterM (fun b => (f b).run r) init :=
  rfl

end ReaderT

/-! ## Exceptions -/

namespace ExceptT

variable {m : Type u → Type v} {ε : Type u} [Monad m]

/-- An exception-monadic loop body as the body of the base loop that `ExceptT.instMonadIter`
runs: an exception ends the loop with that exception. -/
def exceptBody {α β γ : Type u} (f : β → ExceptT ε m (γ ⊕ α)) (b : β) : m (γ ⊕ Except ε α) :=
  (fun
    | .error e => .inr (.error e)
    | .ok (.inl next) => .inl next
    | .ok (.inr result) => .inr (.ok result)) <$> (f b).run

/-- Run the loop in the base monad; an exception ends the loop with that exception. -/
instance instMonadIter [MonadIter m] : MonadIter (ExceptT ε m) where
  iterM f init := ExceptT.mk <| iterM (exceptBody f) init

@[simp] theorem run_iterM [MonadIter m] {α β : Type u} (f : β → ExceptT ε m (β ⊕ α)) (init : β) :
    (iterM f init).run = iterM (exceptBody f) init :=
  rfl

end ExceptT

/-! ## Option -/

namespace OptionT

variable {m : Type u → Type v} [Monad m]

/-- An option-monadic loop body as the body of the base loop that `OptionT.instMonadIter` runs:
failure ends the loop with `none`. -/
def optionBody {α β γ : Type u} (f : β → OptionT m (γ ⊕ α)) (b : β) : m (γ ⊕ Option α) :=
  (fun
    | none => .inr none
    | some (.inl next) => .inl next
    | some (.inr result) => .inr (some result)) <$> (f b).run

/-- Run the loop in the base monad; failure ends the loop with `none`. -/
instance instMonadIter [MonadIter m] : MonadIter (OptionT m) where
  iterM f init := OptionT.mk <| iterM (optionBody f) init

@[simp] theorem run_iterM [MonadIter m] {α β : Type u} (f : β → OptionT m (β ⊕ α)) (init : β) :
    (iterM f init).run = iterM (optionBody f) init :=
  rfl

end OptionT

/-! ## Lawfulness

The `ReaderT` and `StateT` instances take the base equivalence pointwise in the environment or
state. The `ExceptT` and `OptionT` instances take it on the runs (`Eqv x.run y.run`). For
`ReaderT` and `StateT`, each law is the base law at the run bodies, followed by an equality in
the base monad that reassociates the `match` under `run`. The `ReaderT` equalities hold case by
case on the loop step; the `StateT` ones also use the base monad's laws. -/

namespace ReaderT

variable {m : Type u → Type v} {ρ : Type u} [Monad m] [LawfulMonad m] [MonadIter m]
  [LawfulMonadIter m]

open LawfulMonadIter in
/-- `ReaderT ρ m` is a lawful iterative monad when `m` is. Two computations are equivalent when
their runs are equivalent in `m` for every environment. -/
instance instLawfulMonadIter : LawfulMonadIter (ReaderT ρ m) where
  Eqv x y := ∀ r, Eqv (x.run r) (y.run r)
  eqv_refl _ _ := eqv_refl _
  eqv_symm h r := eqv_symm (h r)
  eqv_trans h₁ h₂ r := eqv_trans (h₁ r) (h₂ r)
  bind_eqv hxy hfg r := bind_eqv (hxy r) fun a => hfg a r
  iter_eqv hfg init r := iter_eqv (fun b => hfg b r) init
  iter_unfold body init r :=
    eqv_trans (iter_unfold (fun b => (body b).run r) init)
      (eqv_of_eq (bind_congr fun v => by cases v <;> rfl))
  iter_natural body k init r :=
    eqv_trans (iter_natural (fun b => (body b).run r) (fun a => (k a).run r) init)
      (eqv_of_eq (congrArg (iterM · init) (funext fun b =>
        bind_congr fun v => by cases v <;> rfl)))
  iter_dinatural f g init r :=
    eqv_trans
      (eqv_of_eq (congrArg (iterM · init) (funext fun a =>
        bind_congr fun v => by cases v <;> rfl)))
      (eqv_trans (iter_dinatural (fun a => (f a).run r) (fun b => (g b).run r) init)
        (eqv_of_eq (bind_congr fun v => by
          cases v with
          | inl b =>
            exact congrArg (iterM · b) (funext fun b => bind_congr fun v => by cases v <;> rfl)
          | inr result => rfl)))
  iter_codiagonal body init r :=
    eqv_trans (iter_codiagonal (fun a => (body a).run r) init)
      (eqv_of_eq (congrArg (iterM · init) (funext fun a =>
        bind_congr fun v => by rcases v with _ | _ | _ <;> rfl)))
  iter_uniform φ f g h init r :=
    iter_uniform φ (fun b => (f b).run r) (fun c => (g c).run r) (fun b => h b r) init

end ReaderT

namespace StateT

variable {m : Type u → Type v} {σ : Type u} [Monad m] [LawfulMonad m]

/-- Unfolded form of the paired loop body. -/
theorem stateBody_eq {α β γ : Type u} (f : β → StateT σ m (γ ⊕ α)) (p : β × σ) :
    stateBody f p = (f p.1).run p.2 >>= fun q => pure (Sum.map (·, q.2) (·, q.2) q.1) :=
  map_eq_pure_bind _ _

variable [MonadIter m] [LawfulMonadIter m]

open LawfulMonadIter in
/-- `StateT σ m` is a lawful iterative monad when `m` is. Two computations are equivalent when
their runs are equivalent in `m` from every initial state. -/
instance instLawfulMonadIter : LawfulMonadIter (StateT σ m) where
  Eqv x y := ∀ s, Eqv (x.run s) (y.run s)
  eqv_refl _ _ := eqv_refl _
  eqv_symm h s := eqv_symm (h s)
  eqv_trans h₁ h₂ s := eqv_trans (h₁ s) (h₂ s)
  bind_eqv hxy hfg s := by
    simp only [StateT.run_bind]
    exact bind_eqv (hxy s) fun p => hfg p.1 p.2
  iter_eqv {α β} {f g} hfg init s := by
    rw [run_iterM, run_iterM]
    exact iter_eqv (fun p => map_eqv _ (hfg p.1 p.2)) (init, s)
  iter_unfold body init s := by
    rw [run_iterM]
    refine eqv_trans (iter_unfold (stateBody body) (init, s)) (eqv_of_eq ?_)
    simp only [stateBody_eq, StateT.run_bind, bind_assoc, pure_bind]
    refine bind_congr fun q => ?_
    rcases q with ⟨_ | _, s'⟩ <;> simp only [Sum.map_inl, Sum.map_inr, StateT.run_pure,
      run_iterM]
  iter_natural body k init s := by
    rw [StateT.run_bind, run_iterM, run_iterM]
    refine eqv_trans (iter_natural (stateBody body) (fun q => (k q.1).run q.2) (init, s))
      (eqv_of_eq (congrArg (iterM · (init, s)) (funext fun p => ?_)))
    simp only [stateBody_eq, StateT.run_bind, bind_assoc, pure_bind]
    refine bind_congr fun q => ?_
    rcases q with ⟨_ | _, s'⟩ <;> simp only [Sum.map_inl, Sum.map_inr, StateT.run_pure,
      StateT.run_bind, bind_assoc, pure_bind]
  iter_dinatural f g init s := by
    rw [StateT.run_bind, run_iterM]
    refine eqv_trans (eqv_of_eq (congrArg (iterM · (init, s)) (funext fun p => ?_)))
      (eqv_trans (iter_dinatural (stateBody f) (stateBody g) (init, s)) (eqv_of_eq ?_))
    · simp only [stateBody_eq, StateT.run_bind, bind_assoc, pure_bind]
      refine bind_congr fun q => ?_
      rcases q with ⟨_ | _, s'⟩ <;> simp only [Sum.map_inl, Sum.map_inr, StateT.run_pure, pure_bind]
    · simp only [stateBody_eq, bind_assoc, pure_bind]
      refine bind_congr fun q => ?_
      rcases q with ⟨_ | _, s'⟩
      · rw [run_iterM]
        refine congrArg (iterM · _) (funext fun p => ?_)
        simp only [stateBody_eq, StateT.run_bind, bind_assoc]
        grind
      · simp only [Sum.map_inr, StateT.run_pure]
  iter_codiagonal {α β} body init s := by
    let inner : α × σ → m ((α × σ) ⊕ ((α × σ) ⊕ (β × σ))) := fun p =>
      (fun q => Sum.map (·, q.2) (Sum.map (·, q.2) (·, q.2)) q.1) <$> (body p.1).run p.2
    rw [run_iterM, run_iterM]
    refine eqv_trans (iter_eqv (fun p => ?_) (init, s))
      (eqv_trans (iter_codiagonal inner (init, s))
        (eqv_of_eq (congrArg (iterM · (init, s)) (funext fun p => ?_))))
    · change Eqv ((fun q : (α ⊕ β) × σ => Sum.map (·, q.2) (·, q.2) q.1) <$>
        iterM (stateBody body) (p.1, p.2)) (iterM inner p)
      rw [map_eq_pure_bind]
      refine eqv_trans (iter_natural (stateBody body) _ (p.1, p.2))
        (eqv_of_eq (congrArg (iterM · _) (funext fun r => ?_)))
      simp only [inner, stateBody_eq, map_eq_pure_bind, bind_assoc, pure_bind]
      refine bind_congr fun q => ?_
      rcases q with ⟨_ | _ | _, s'⟩ <;> simp
    · simp only [inner, stateBody_eq, StateT.run_bind, bind_assoc, pure_bind, map_eq_pure_bind]
      refine bind_congr fun q => ?_
      rcases q with ⟨_ | _ | _, s'⟩ <;> simp
  iter_uniform φ f g h init s := by
    rw [run_iterM, run_iterM]
    refine iter_uniform (Prod.map φ id) (stateBody f) (stateBody g) (fun p => ?_) (init, s)
    refine eqv_trans (map_eqv _ (h p.1 p.2)) (eqv_of_eq ?_)
    simp only [stateBody, StateT.run_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun q => by rcases q with ⟨_ | _, s'⟩ <;> rfl)

end StateT

namespace ExceptT

variable {m : Type u → Type v} {ε : Type u} [Monad m] [LawfulMonad m]

/-- The base loop body exposes errors as terminal outcomes. -/
theorem exceptBody_eq {α β γ : Type u} (f : β → ExceptT ε m (γ ⊕ α)) (b : β) :
    exceptBody f b = (f b).run >>= fun
      | .error e => pure (.inr (.error e))
      | .ok (.inl next) => pure (.inl next)
      | .ok (.inr result) => pure (.inr (.ok result)) := by
  rw [exceptBody, map_eq_pure_bind]
  grind

variable [MonadIter m] [LawfulMonadIter m]

open LawfulMonadIter in
/-- `ExceptT ε m` is a lawful iterative monad when `m` is. Two computations are equivalent when
their runs, which return an error or a result, are equivalent in `m`. -/
instance instLawfulMonadIter : LawfulMonadIter (ExceptT ε m) where
  Eqv x y := Eqv (m := m) x.run y.run
  eqv_refl _ := eqv_refl _
  eqv_symm h := eqv_symm h
  eqv_trans h₁ h₂ := eqv_trans h₁ h₂
  bind_eqv hxy hfg := by
    simp only [ExceptT.run_bind]
    exact bind_eqv hxy fun value => by cases value with
      | error e => exact eqv_refl _
      | ok a => exact hfg a
  iter_eqv hfg init := iter_eqv (fun b => map_eqv _ (hfg b)) init
  iter_unfold body init := by
    rw [run_iterM]
    refine eqv_trans (iter_unfold (exceptBody body) init) (eqv_of_eq ?_)
    simp only [exceptBody_eq, ExceptT.run_bind, bind_assoc]
    refine bind_congr fun value => ?_
    rcases value with e | (_ | _) <;> simp only [pure_bind, run_iterM, ExceptT.run_pure]
  iter_natural body k init := by
    rw [ExceptT.run_bind, run_iterM, run_iterM]
    refine eqv_trans (iter_natural (exceptBody body) _ init)
      (eqv_of_eq (congrArg (iterM · init) (funext fun b => ?_)))
    simp only [exceptBody_eq, ExceptT.run_bind, bind_assoc]
    refine bind_congr fun value => ?_
    rcases value with e | (next | result)
    · simp only [pure_bind]
    · simp only [pure_bind, ExceptT.run_pure]
    · simp only [pure_bind, ExceptT.run_bind, ExceptT.run_pure, bind_assoc]
      grind
  iter_dinatural f g init := by
    rw [ExceptT.run_bind, run_iterM]
    refine eqv_trans (eqv_of_eq (congrArg (iterM · init) (funext fun a => ?_)))
      (eqv_trans (iter_dinatural (exceptBody f) (exceptBody g) init) (eqv_of_eq ?_))
    · simp only [exceptBody_eq, ExceptT.run_bind, bind_assoc]
      refine bind_congr fun value => ?_
      rcases value with e | (_ | _) <;> simp only [ExceptT.run_pure, pure_bind]
    · simp only [exceptBody_eq, bind_assoc]
      refine bind_congr fun value => ?_
      rcases value with e | (b | result)
      · simp only [pure_bind]
      · simp only [pure_bind, run_iterM]
        refine congrArg (iterM · b) (funext fun b => ?_)
        simp only [exceptBody_eq, ExceptT.run_bind, bind_assoc]
        refine bind_congr fun value => ?_
        rcases value with e | (_ | _) <;> simp only [ExceptT.run_pure, pure_bind]
      · simp only [pure_bind, ExceptT.run_pure]
  iter_codiagonal {α β} body init := by
    let inner : α → m (α ⊕ (α ⊕ Except ε β)) := fun a =>
      (fun
        | .error e => .inr (.inr (.error e))
        | .ok (.inl next) => .inl next
        | .ok (.inr (.inl next)) => .inr (.inl next)
        | .ok (.inr (.inr result)) => .inr (.inr (.ok result))) <$> (body a).run
    rw [run_iterM]
    refine eqv_trans (iter_eqv (fun a => ?_) init)
      (eqv_trans (iter_codiagonal inner init)
        (eqv_of_eq (congrArg (iterM · init) (funext fun a => ?_))))
    · simp only [exceptBody_eq, run_iterM]
      refine eqv_trans (iter_natural (exceptBody body) _ a)
        (eqv_of_eq (congrArg (iterM · a) (funext fun b => ?_)))
      simp only [inner, exceptBody_eq, map_eq_pure_bind, bind_assoc]
      refine bind_congr fun value => ?_
      rcases value with e | (_ | _ | _) <;> simp only [pure_bind]
    · simp only [inner, exceptBody_eq, ExceptT.run_bind, bind_assoc, pure_bind,
        map_eq_pure_bind]
      refine bind_congr fun value => ?_
      rcases value with e | (_ | _ | _) <;> simp only [ExceptT.run_pure, pure_bind]
  iter_uniform φ f g h init := by
    rw [run_iterM, run_iterM]
    refine iter_uniform φ (exceptBody f) (exceptBody g) (fun b => ?_) init
    refine eqv_trans (map_eqv _ (h b)) (eqv_of_eq ?_)
    simp only [exceptBody, ExceptT.run_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun value => by rcases value with e | (_ | _) <;> rfl)

end ExceptT

namespace OptionT

variable {m : Type u → Type v} [Monad m] [LawfulMonad m]

/-- The base loop body exposes failure as a terminal outcome. -/
theorem optionBody_eq {α β γ : Type u} (f : β → OptionT m (γ ⊕ α)) (b : β) :
    optionBody f b = (f b).run >>= fun
      | none => pure (.inr (none))
      | some (.inl next) => pure (.inl next)
      | some (.inr result) => pure (.inr (some result)) := by
  rw [optionBody, map_eq_pure_bind]
  grind

variable [MonadIter m] [LawfulMonadIter m]

open LawfulMonadIter in
/-- `OptionT m` is a lawful iterative monad when `m` is. Two computations are equivalent when
their runs, which return `none` or a result, are equivalent in `m`. -/
instance instLawfulMonadIter : LawfulMonadIter (OptionT m) where
  Eqv x y := Eqv (m := m) x.run y.run
  eqv_refl _ := eqv_refl _
  eqv_symm h := eqv_symm h
  eqv_trans h₁ h₂ := eqv_trans h₁ h₂
  bind_eqv hxy hfg := by
    simp only [OptionT.run_bind]
    exact bind_eqv hxy fun value => by cases value with
      | none => exact eqv_refl _
      | some a => exact hfg a
  iter_eqv hfg init := iter_eqv (fun b => map_eqv _ (hfg b)) init
  iter_unfold body init := by
    rw [run_iterM]
    refine eqv_trans (iter_unfold (optionBody body) init) (eqv_of_eq ?_)
    simp only [optionBody_eq, OptionT.run_bind, Option.elimM, bind_assoc]
    refine bind_congr fun value => ?_
    rcases value with _ | (_ | _) <;>
      simp only [Option.elim, pure_bind, run_iterM, OptionT.run_pure]
  iter_natural body k init := by
    rw [OptionT.run_bind, Option.elimM, run_iterM, run_iterM]
    refine eqv_trans (iter_natural (optionBody body) _ init)
      (eqv_of_eq (congrArg (iterM · init) (funext fun b => ?_)))
    simp only [optionBody_eq, OptionT.run_bind, Option.elimM, bind_assoc]
    refine bind_congr fun value => ?_
    rcases value with _ | (next | result)
    · simp only [Option.elim, pure_bind]
    · simp only [Option.elim, pure_bind, OptionT.run_pure]
    · simp only [Option.elim, pure_bind, OptionT.run_bind, Option.elimM,
        OptionT.run_pure, bind_assoc]
      grind
  iter_dinatural f g init := by
    rw [OptionT.run_bind, Option.elimM, run_iterM]
    refine eqv_trans (eqv_of_eq (congrArg (iterM · init) (funext fun a => ?_)))
      (eqv_trans (iter_dinatural (optionBody f) (optionBody g) init) (eqv_of_eq ?_))
    · simp only [optionBody_eq, OptionT.run_bind, Option.elimM, bind_assoc]
      refine bind_congr fun value => ?_
      rcases value with _ | (_ | _) <;> simp only [Option.elim, OptionT.run_pure, pure_bind]
    · simp only [optionBody_eq, bind_assoc]
      refine bind_congr fun value => ?_
      rcases value with _ | (b | result)
      · simp only [Option.elim, pure_bind]
      · simp only [Option.elim, pure_bind, run_iterM]
        refine congrArg (iterM · b) (funext fun b => ?_)
        simp only [optionBody_eq, OptionT.run_bind, Option.elimM, bind_assoc]
        refine bind_congr fun value => ?_
        rcases value with _ | (_ | _) <;> simp only [Option.elim, OptionT.run_pure, pure_bind]
      · simp only [Option.elim, pure_bind, OptionT.run_pure]
  iter_codiagonal {α β} body init := by
    let inner : α → m (α ⊕ (α ⊕ Option β)) := fun a =>
      (fun
        | none => .inr (.inr (none))
        | some (.inl next) => .inl next
        | some (.inr (.inl next)) => .inr (.inl next)
        | some (.inr (.inr result)) => .inr (.inr (some result))) <$> (body a).run
    rw [run_iterM]
    refine eqv_trans (iter_eqv (fun a => ?_) init)
      (eqv_trans (iter_codiagonal inner init)
        (eqv_of_eq (congrArg (iterM · init) (funext fun a => ?_))))
    · simp only [optionBody_eq, run_iterM]
      refine eqv_trans (iter_natural (optionBody body) _ a)
        (eqv_of_eq (congrArg (iterM · a) (funext fun b => ?_)))
      simp only [inner, optionBody_eq, map_eq_pure_bind, bind_assoc]
      refine bind_congr fun value => ?_
      rcases value with _ | (_ | _ | _) <;> simp only [pure_bind]
    · simp only [inner, optionBody_eq, OptionT.run_bind, Option.elimM, bind_assoc, pure_bind,
        map_eq_pure_bind]
      refine bind_congr fun value => ?_
      rcases value with _ | (_ | _ | _) <;> simp only [Option.elim, OptionT.run_pure, pure_bind]
  iter_uniform φ f g h init := by
    rw [run_iterM, run_iterM]
    refine iter_uniform φ (optionBody f) (optionBody g) (fun b => ?_) init
    refine eqv_trans (map_eqv _ (h b)) (eqv_of_eq ?_)
    simp only [optionBody, OptionT.run_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun value => by rcases value with _ | (_ | _) <;> rfl)

end OptionT
