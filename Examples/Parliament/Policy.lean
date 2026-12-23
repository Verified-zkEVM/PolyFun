/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Rulebook

/-!
# Policies and the lenient reading

A `Policy` gives each rule of order a `Severity`. The lenient reading `RuleProgram.lenient` is a
second handler for the interface of rule programs. At a rule that does not hold it consults the
policy: it stops, or records the breach and continues, or continues without a record. It always
stops at an impossibility, because the program has no continuation there.

`RuleProgram.read` runs a program under a policy. It returns the result or the rejection, and
the breaches recorded on the way. The breaches are kept when the reading is rejected.

## Main definitions

* `Parliament.Severity`, `Parliament.Policy`: what a breach of each rule does.
* `RuleProgram.lenient`, `RuleProgram.read`: the lenient handler and its run.
* `RuleProgram.diagnose`: every rule a program breaches before it ends.

## Main statements

* `RuleProgram.read_strict`: under the policy that enforces every rule, the lenient reading is
  the strict one and records nothing.
* `RuleProgram.read_eq_ok_nil_iff`: under a policy that turns no rule off, a program is read
  with a result and no recorded breach exactly when the strict reading returns that result.
-/

@[expose] public section

namespace Parliament

open PFunctor

/-- What a reading does at a rule of order that does not hold. -/
inductive Severity where
  /-- Stop. The act is refused. -/
  | enforce
  /-- Record the breach and continue. -/
  | flag
  /-- Continue without a record. The rule is not in force in this assembly. -/
  | off
  deriving DecidableEq, Repr

/-- An assembly's choice of severity for each rule of order. -/
abbrev Policy := RuleCode → Severity

namespace Policy

/-- The policy that enforces every rule. -/
def strict : Policy := fun _ => .enforce

/-- The policy that enforces no rule and records every breach. -/
def audit : Policy := fun _ => .flag

end Policy

namespace RuleProgram

variable {α : Type}

/-- The lenient reading under a policy. A rule that does not hold stops the program, is
recorded, or is passed over, as the policy says. An impossibility always stops the program. -/
def lenient (policy : Policy) : Handler (ExceptT Rejection (StateM (List RuleCode))) RuleSig where
  toFun
    | .require code holds =>
      if holds then pure ()
      else match policy code with
        | .enforce => throw (.breach code)
        | .flag => ExceptT.lift (modify (· ++ [code]))
        | .off => pure ()
    | .reject reason => throw (.impossible reason)

@[simp]
theorem lenient_require (policy : Policy) (code : RuleCode) (holds : Bool) :
    lenient policy (.require code holds) =
      if holds then pure ()
      else match policy code with
        | .enforce => throw (.breach code)
        | .flag => ExceptT.lift (modify (· ++ [code]))
        | .off => pure () := rfl

@[simp]
theorem lenient_reject (policy : Policy) (reason : Impossible) :
    lenient policy (.reject reason) = throw (.impossible reason) := rfl

/-- Read a program under a policy: its result or the rejection, and the breaches recorded before
the reading ended, in order. -/
def read (policy : Policy) (program : RuleProgram α) : Except Rejection α × List RuleCode :=
  ((program.liftM (lenient policy)).run.run []).run

/-- Every rule the program breaches before it ends or reaches an impossibility. The strict
reading reports only the first of them. -/
def diagnose (program : RuleProgram α) : List RuleCode :=
  (read Policy.audit program).2

/-- Starting the lenient reading with breaches already recorded only prepends them. -/
theorem run_liftM_lenient (policy : Policy) (program : RuleProgram α) (log : List RuleCode) :
    ((program.liftM (lenient policy)).run.run log).run =
      ((read policy program).1, log ++ (read policy program).2) := by
  induction program generalizing log with
  | pure a => simp [read, FreeM.liftM]
  | liftBind op continuation ih =>
    simp only [read]
    cases op with
    | require code holds =>
      cases holds
      · cases h : policy code <;> simp [FreeM.liftM, h, ih]
      · simp [FreeM.liftM, ih]
    | reject reason => simp [FreeM.liftM]

/-- Under the policy that enforces every rule, the lenient reading is the strict one and records
nothing. -/
theorem read_strict (program : RuleProgram α) :
    read Policy.strict program = (program.evaluate, []) := by
  induction program with
  | pure a => rfl
  | liftBind op continuation ih =>
    cases op with
    | require code holds =>
      cases holds
      · rfl
      · exact ih ()
    | reject reason => rfl

/-- A program that is in order reads the same under every policy, with no recorded breach. -/
theorem read_of_evaluate_eq_ok (policy : Policy) {program : RuleProgram α} {a : α}
    (h : program.evaluate = .ok a) : read policy program = (.ok a, []) := by
  induction program with
  | pure a' => cases h; rfl
  | liftBind op continuation ih =>
    cases op with
    | require code holds =>
      cases holds
      · exact nomatch h
      · exact ih () h
    | reject reason => exact nomatch h

/-- Under a policy that turns no rule off, a reading with a result and no recorded breach is a
strict one. -/
theorem evaluate_eq_ok_of_read {policy : Policy} (enforced : ∀ code, policy code ≠ .off)
    {program : RuleProgram α} {a : α} (h : read policy program = (.ok a, [])) :
    program.evaluate = .ok a := by
  induction program with
  | pure a' => exact congrArg Prod.fst h
  | liftBind op continuation ih =>
    cases op with
    | require code holds =>
      cases holds
      · have step := run_liftM_lenient policy (continuation ())
        simp only [read] at h
        cases hp : policy code
        · simp [FreeM.liftM, hp] at h
        · simp [FreeM.liftM, hp, step] at h
        · exact absurd hp (enforced code)
      · exact ih () h
    | reject reason => exact nomatch h

/-- Under a policy that turns no rule off, a program is read with a result and no recorded
breach exactly when the strict reading returns that result. -/
theorem read_eq_ok_nil_iff {policy : Policy} (enforced : ∀ code, policy code ≠ .off)
    (program : RuleProgram α) (a : α) :
    read policy program = (.ok a, []) ↔ program.evaluate = .ok a :=
  ⟨evaluate_eq_ok_of_read enforced, read_of_evaluate_eq_ok policy⟩

end RuleProgram

end Parliament
