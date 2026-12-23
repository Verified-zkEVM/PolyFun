/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Codes
public import PolyFun.PFunctor.Free.WP

/-!
# Rule programs and their strict reading

A rule program lists the premises of one command in order and then returns a result. It is a
free program over the interface `RuleSig`, which has two kinds of position:

* `RuleOp.require code holds` checks a rule of order. It has one direction, so the program
  continues in the same way whether or not the rule holds. What a breach does is left to the
  reading of the program.
* `RuleOp.reject reason` has no direction. The program stops there under every reading.

A reading is a handler for `RuleSig`. This module gives the strict one, `RuleProgram.strict`,
which stops at the first breach. `Examples/Parliament/Policy.lean` gives the readings that record
a breach and continue.

The same program also has a reading as a proposition, with no handler: `RuleProgram.inOrder`
is a per-operation specification, and `FreeM.wpFold` folds it over the program.
`RuleProgram.Derives` is that fold at the postcondition "the result is `a`", and
`RuleProgram.evaluate_eq_ok_iff` says that the strict reading succeeds exactly when it holds.

## Main definitions

* `Parliament.RuleSig`, `Parliament.RuleProgram`: the interface and its free programs.
* `RuleProgram.rule`, `RuleProgram.reject`, `RuleProgram.ensure`, `RuleProgram.need`: the
  instructions that procedures are written with.
* `RuleProgram.strict`, `RuleProgram.evaluate`: the strict handler and its run.
* `RuleProgram.inOrder`, `RuleProgram.Derives`: the reading as a proposition.

## Main statements

* `RuleProgram.wpFold_inOrder_iff`: the fold of `inOrder` at a postcondition holds exactly when
  the strict reading returns a result that satisfies it.
* `RuleProgram.derives_bind_iff`: a sequenced program derives a result through an intermediate
  one.
-/

@[expose] public section

namespace Parliament

open PFunctor

/-- One instruction of a rule program. -/
inductive RuleOp where
  /-- Check a rule of order. The program continues whether or not the rule holds. -/
  | require (code : RuleCode) (holds : Bool)
  /-- Stop, because the command describes no act in the current state. -/
  | reject (reason : Impossible)

/-- The interface of rule programs. A checked rule has one answer and a rejection has none. -/
abbrev RuleSig : PFunctor.{0, 0} :=
  ⟨RuleOp, fun
    | .require .. => Unit
    | .reject _ => Empty⟩

/-- A rule program: the premises of a command in order, then a result or an impossibility. -/
abbrev RuleProgram : Type → Type := FreeM RuleSig

namespace RuleProgram

variable {α β : Type}

/-! ## Instructions -/

/-- Check a rule of order. A reading decides what happens when it does not hold. -/
def rule (code : RuleCode) (holds : Bool) : RuleProgram Unit :=
  FreeM.lift (P := RuleSig) (.require code holds)

/-- Stop, because the command describes no act in the current state. -/
def reject (reason : Impossible) : RuleProgram α :=
  FreeM.liftBind (P := RuleSig) (.reject reason) fun impossible => impossible.elim

/-- Stop with `reason` unless a condition on the state holds. No reading can pass a failed
`ensure`, in contrast with a failed `rule`. -/
def ensure (holds : Bool) (reason : Impossible) : RuleProgram Unit :=
  if holds then pure () else reject reason

/-- Take the value of an option, and stop with `reason` if there is none. -/
def need (value : Option α) (reason : Impossible) : RuleProgram α :=
  match value with
  | some value => pure value
  | none => reject reason

/-! ## The strict reading -/

/-- The strict reading: a breached rule or an impossibility ends the program. -/
def strict : Handler (Except Rejection) RuleSig where
  toFun
    | .require code holds => if holds then pure () else throw (.breach code)
    | .reject reason => throw (.impossible reason)

@[simp]
theorem strict_require (code : RuleCode) (holds : Bool) :
    strict (.require code holds) = if holds then pure () else throw (.breach code) := rfl

@[simp]
theorem strict_reject (reason : Impossible) :
    strict (.reject reason) = throw (.impossible reason) := rfl

/-- Read a program strictly: its result, or the first rejection. -/
def evaluate (program : RuleProgram α) : Except Rejection α :=
  program.liftM strict

@[simp]
theorem evaluate_pure (a : α) : (pure a : RuleProgram α).evaluate = .ok a := rfl

@[simp]
theorem evaluate_bind (program : RuleProgram α) (next : α → RuleProgram β) :
    (program >>= next).evaluate = program.evaluate >>= fun a => (next a).evaluate :=
  FreeM.liftM_bind _ program next

@[simp]
theorem evaluate_rule (code : RuleCode) (holds : Bool) :
    (rule code holds).evaluate = if holds then .ok () else .error (.breach code) := by
  cases holds <;> rfl

@[simp]
theorem evaluate_reject (reason : Impossible) :
    (reject reason : RuleProgram α).evaluate = .error (.impossible reason) := rfl

@[simp]
theorem evaluate_ensure (holds : Bool) (reason : Impossible) :
    (ensure holds reason).evaluate = if holds then .ok () else .error (.impossible reason) := by
  cases holds <;> rfl

@[simp]
theorem evaluate_need (value : Option α) (reason : Impossible) :
    (need value reason).evaluate = value.elim (.error (.impossible reason)) .ok := by
  cases value <;> rfl

/-! ## The reading as a proposition -/

/-- The specification of one instruction: a checked rule must hold, and a rejection never does.
Folding it over a program with `FreeM.wpFold` states that every premise on the way to the result
holds. -/
def inOrder : OpSpec RuleSig Prop
  | .require _ holds, continuation => holds = true ∧ continuation ()
  | .reject _, _ => False

theorem inOrder_monotone : inOrder.Monotone := by
  rintro (⟨code, holds⟩ | reason) k k' h
  · exact fun ⟨holds, rest⟩ => ⟨holds, h () rest⟩
  · exact fun impossible => impossible

@[simp]
theorem wpFold_inOrder_rule (code : RuleCode) (holds : Bool) (post : Unit → Prop) :
    (rule code holds).wpFold inOrder post ↔ holds = true ∧ post () := Iff.rfl

@[simp]
theorem wpFold_inOrder_reject (reason : Impossible) (post : α → Prop) :
    (reject reason : RuleProgram α).wpFold inOrder post ↔ False := Iff.rfl

@[simp]
theorem wpFold_inOrder_ensure (holds : Bool) (reason : Impossible) (post : Unit → Prop) :
    (ensure holds reason).wpFold inOrder post ↔ holds = true ∧ post () := by
  cases holds <;> simp [ensure]

@[simp]
theorem wpFold_inOrder_need (value : Option α) (reason : Impossible) (post : α → Prop) :
    (need value reason).wpFold inOrder post ↔ ∃ a, value = some a ∧ post a := by
  cases value <;> simp [need]

/-- The fold of `inOrder` at a postcondition holds exactly when the strict reading returns a
result that satisfies the postcondition. -/
theorem wpFold_inOrder_iff (program : RuleProgram α) (post : α → Prop) :
    program.wpFold inOrder post ↔ ∃ a, program.evaluate = .ok a ∧ post a := by
  induction program with
  | pure a => simp
  | liftBind op continuation ih =>
    cases op with
    | require code holds =>
      cases holds
      · exact ⟨fun h => absurd h.1 Bool.false_ne_true, fun ⟨_, h, _⟩ => nomatch h⟩
      · exact (and_iff_right rfl).trans (ih ())
    | reject reason => exact ⟨False.elim, fun ⟨_, h, _⟩ => nomatch h⟩

/-- `program.Derives a`: every premise of the program holds, and it returns `a`. -/
def Derives (program : RuleProgram α) (a : α) : Prop :=
  program.wpFold inOrder (· = a)

/-- The strict reading returns `a` exactly when the program derives `a`. -/
theorem evaluate_eq_ok_iff (program : RuleProgram α) (a : α) :
    program.evaluate = .ok a ↔ program.Derives a := by
  simp [Derives, wpFold_inOrder_iff]

theorem Derives.unique {program : RuleProgram α} {a b : α}
    (ha : program.Derives a) (hb : program.Derives b) : a = b :=
  Except.ok.inj
    (((evaluate_eq_ok_iff program a).mpr ha).symm.trans ((evaluate_eq_ok_iff program b).mpr hb))

@[simp]
theorem derives_pure (a b : α) : (pure a : RuleProgram α).Derives b ↔ a = b := Iff.rfl

@[simp]
theorem derives_map (f : α → β) (program : RuleProgram α) (b : β) :
    (f <$> program).Derives b ↔ program.wpFold inOrder fun a => f a = b := by
  simp [Derives]

/-- A sequenced program derives `b` exactly when its first part satisfies "the rest derives
`b`". This is the form that `simp` unfolds a procedure with. -/
theorem derives_bind (program : RuleProgram α) (next : α → RuleProgram β) (b : β) :
    (program >>= next).Derives b ↔ program.wpFold inOrder fun a => (next a).Derives b := by
  simp [Derives, FreeM.wpFold_bind]

/-- A sequenced program derives a result through an intermediate one. -/
theorem derives_bind_iff (program : RuleProgram α) (next : α → RuleProgram β) (b : β) :
    (program >>= next).Derives b ↔ ∃ a, program.Derives a ∧ (next a).Derives b := by
  rw [derives_bind, wpFold_inOrder_iff]
  simp [evaluate_eq_ok_iff]

/-- A program that starts by checking a rule derives a result exactly when the rule holds and the
rest derives it. -/
@[simp]
theorem derives_rule_bind (code : RuleCode) (holds : Bool) (next : Unit → RuleProgram β) (b : β) :
    (rule code holds >>= next).Derives b ↔ holds = true ∧ (next ()).Derives b := by
  simp [derives_bind]

@[simp]
theorem derives_ensure_bind (holds : Bool) (reason : Impossible) (next : Unit → RuleProgram β)
    (b : β) : (ensure holds reason >>= next).Derives b ↔ holds = true ∧ (next ()).Derives b := by
  simp [derives_bind]

@[simp]
theorem derives_need_bind (value : Option α) (reason : Impossible) (next : α → RuleProgram β)
    (b : β) :
    (need value reason >>= next).Derives b ↔ ∃ a, value = some a ∧ (next a).Derives b := by
  simp [derives_bind]

end RuleProgram

end Parliament
