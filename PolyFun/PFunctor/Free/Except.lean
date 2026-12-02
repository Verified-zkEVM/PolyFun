/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Basic
public import PolyFun.PFunctor.Handler

/-!
# Explicit exceptional answers

`P.withExcept ε` is the interface `P` with the same operations, where every answer is a value of
`Except ε`: an error of type `ε` or an ordinary answer of `P`. `PFunctor.FreeM.withExcept`
adapts a program over `P` to this interface. The adapted program stops at the first error answer
and returns that error. `PFunctor.FreeM.withExcept` is a fold over the program, and interpreting
the adapted program gives exactly the interpretation of the original program in `ExceptT`
(`PFunctor.FreeM.liftM_withExcept`). The definitions allow independent universes for errors,
answers and results. The comparison with `ExceptT` puts all three in the universe of the monad's
argument.

## Main definitions

- `PFunctor.withExcept`: the interface whose answers may be errors.
- `PFunctor.FreeM.withExcept`: adapt a program to error answers, returning its first error.
- `PFunctor.Handler.exceptAnswers`: turn a handler in `ExceptT ε m` into a handler in `m` whose
  answers carry the errors.

## Main statements

- `PFunctor.FreeM.withExcept_bind`: adapting a bind continues only after an ordinary result.
- `PFunctor.FreeM.liftM_withExcept`: interpreting the adapted program is running the `ExceptT`
  interpretation of the original program.
-/

public section

universe uA uB uε uα uβ u v

namespace PFunctor

/-- The interface `P` with the same operations, where an answer at `a` is a value of
`Except ε (P.B a)`: an error of type `ε` or an ordinary answer of `P`. -/
@[expose, reducible] def withExcept (P : PFunctor.{uA, uB}) (ε : Type uε) :
    PFunctor.{uA, max uε uB} where
  A := P.A
  B a := Except ε (P.B a)

namespace FreeM

variable {P : PFunctor.{uA, uB}} {ε : Type uε} {α : Type uα} {β : Type uβ}

/-- Adapt a finite client to explicit exceptional answers, returning its first error. -/
@[expose] def withExcept (program : FreeM P α) : FreeM (P.withExcept ε) (Except ε α) :=
  foldFreeM (P := P) (β := FreeM (P.withExcept ε) (Except ε α))
    (fun value => .pure (.ok value))
    (fun a next => FreeM.liftBind (P := P.withExcept ε) a fun
      | .error error => .pure (.error error)
      | .ok answer => next answer) program

@[simp] theorem withExcept_pure (value : α) :
    withExcept (ε := ε) (pure value : FreeM P α) = pure (.ok value) := by
  unfold withExcept
  rw [foldFreeM_pure]
  rfl

/-- An error answer returns immediately; only an ordinary answer enters the continuation. -/
@[freeM_unfold] theorem withExcept_liftBind (a : P.A) (next : P.B a → FreeM P α) :
    withExcept (ε := ε) (.liftBind a next) = .liftBind a (fun
      | .error error => .pure (.error error)
      | .ok answer => withExcept (next answer)) := by
  unfold withExcept
  rw [foldFreeM_liftBind]

/-- Adapting a dependent bind uses the ordinary exception-transformer continuation. -/
theorem withExcept_bind (program : FreeM P α) (next : α → FreeM P β) :
    withExcept (ε := ε) (program.bind next) =
      (withExcept program).bind (fun
        | .error error => .pure (.error error)
        | .ok value => withExcept (next value)) := by
  induction program with
  | pure value =>
    change withExcept (next value) = _
    rw [withExcept_pure]
    rfl
  | lift_bind a rest ih =>
    rw [← liftBind_eq]
    change withExcept (.liftBind a (fun answer => (rest answer).bind next)) = _
    rw [withExcept_liftBind, withExcept_liftBind]
    simp only [FreeM.bind]
    apply congrArg (FreeM.liftBind (P := P.withExcept ε) a)
    funext answer
    cases answer with
    | error error => rfl
    | ok answer => exact ih answer

end FreeM

namespace Handler

variable {P : PFunctor.{uA, u}} {ε : Type u} {m : Type u → Type v}

/-- Turn a handler of `P` in `ExceptT ε m` into a handler of `P.withExcept ε` in `m`. A call runs
the handler's computation and returns its `Except ε` result as the answer. -/
@[expose, simps] def exceptAnswers (handler : Handler (ExceptT ε m) P) :
    Handler m (P.withExcept ε) where
  toFun a := (handler a).run

end Handler

namespace FreeM

variable {P : PFunctor.{uA, u}} {ε α : Type u} {m : Type u → Type v} [Monad m]

/-- Interpreting `withExcept program` with `handler.exceptAnswers` gives the same computation in
`m` as running the interpretation of `program` with `handler` in `ExceptT ε m`. -/
theorem liftM_withExcept (handler : Handler (ExceptT ε m) P) (program : FreeM P α) :
    (withExcept program).liftM handler.exceptAnswers = (program.liftM handler).run := by
  induction program with
  | pure value => rw [withExcept_pure]; rfl
  | lift_bind a next ih =>
    rw [← liftBind_eq, withExcept_liftBind]
    change (handler.exceptAnswers a >>= fun answer => (match answer with
      | .error error => FreeM.pure (Except.error error)
      | .ok value => withExcept (next value) : FreeM (P.withExcept ε) (Except ε α)).liftM
        handler.exceptAnswers) =
        ((handler a >>= fun value => (next value).liftM handler).run)
    rw [ExceptT.run_bind]
    apply congrArg (Bind.bind (handler a).run)
    funext answer
    cases answer with
    | error error => rfl
    | ok value => exact ih value

end FreeM
end PFunctor
