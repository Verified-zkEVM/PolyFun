/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler

/-!
# Fixtures for the application-lemma linter

Handlers that `PolyFunTest.Lint.HandlerApply` checks from another module, as `runLinter` checks
every library declaration. Each docstring says which lemma the handler has.
-/

@[expose] public section

namespace PFunctor.HandlerApplyFixtures

/-- An interface of natural-number requests and answers. -/
abbrev Nats : PFunctor.{0, 0} := ⟨ℕ, fun _ => ℕ⟩

/-- Has no lemma. -/
def missing : Handler Id Nats where toFun a := a

/-- Has a generated application lemma. -/
@[simps] def tagged : Handler Id Nats where toFun a := a

/-- Has only an equation for the handler itself. -/
def selfEq : Handler Id Nats where toFun a := a

theorem selfEq_eq : selfEq = ⟨fun a => a⟩ := rfl

/-- Has only an equation for one instance of the family. -/
def shift (k : ℕ) : Handler Id Nats where toFun a := a + k

theorem shift_zero : shift 0 = ⟨fun a => a⟩ := rfl

/-- Has only an equation for its answer function, unapplied. -/
def coerced : Handler Id Nats where toFun a := a

theorem coe_coerced : ⇑coerced = fun a => a := rfl

/-- Has a hand-written equation for its answer under a `run`, in the form `StateT` handlers use. -/
def counting : Handler (StateT ℕ Id) Nats where toFun a s := (a, s + 1)

theorem run_counting (a s : ℕ) : (counting a).run s = (a, s + 1) := rfl

/-- Has no lemma in this module; the test module adds a `simp` lemma. -/
def elsewhere : Handler Id Nats where toFun a := a

/-- A family of handlers with no lemma. -/
def family (k : ℕ) : Handler Id Nats where toFun a := a * k

/-- Reaches the constructor only after recursion, so the linter does not check it. -/
def recursive : ℕ → Handler Id Nats
  | 0 => ⟨fun a => a⟩
  | k + 1 => ⟨fun a => Id.run (recursive k a) + 1⟩

/-- A one-field function structure that is not a handler. -/
structure Box where
  /-- The function. -/
  run : ℕ → ℕ

/-- Is built by `Box.mk`, which the linter does not check. -/
def boxed : Box := ⟨fun a => a⟩

end PFunctor.HandlerApplyFixtures
