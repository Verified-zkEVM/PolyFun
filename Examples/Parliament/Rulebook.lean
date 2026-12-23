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

A handler can also return a rule program. `RuleProgram.restrict` substitutes one that checks a
rule which is not in force as a rule that holds. The result has the same interface, so every
reading applies to it.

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

* `RuleProgram.inForce`, `RuleProgram.restrict`: the program of an assembly that does not apply
  every rule. It is the substitution of a handler from rule programs to rule programs.

## Main statements

* `RuleProgram.wpFold_inOrder_restrict`: the restricted program is in order exactly when the
  program is in order under the pulled-back specification.
* `RuleProgram.Derives.restrict_mono`: an assembly that applies fewer rules accepts every
  program that a stricter one accepts.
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

/-! ## Rules that are not in force -/

/-- Rewrite one instruction for an assembly that applies only the rules that `applies` selects.
A rule that is not in force is checked as a rule that holds. -/
def inForce (applies : RuleCode → Bool) : Handler RuleProgram RuleSig where
  toFun
    | .require code holds => rule code (holds || !applies code)
    | .reject reason => reject reason

@[simp]
theorem inForce_require (applies : RuleCode → Bool) (code : RuleCode) (holds : Bool) :
    inForce applies (.require code holds) = rule code (holds || !applies code) := rfl

@[simp]
theorem inForce_reject (applies : RuleCode → Bool) (reason : Impossible) :
    inForce applies (.reject reason) = reject reason := rfl

/-- The rule program of an assembly that applies only the rules that `applies` selects. The
result is again a rule program, so every reading passes over the other rules. -/
def restrict (applies : RuleCode → Bool) (program : RuleProgram α) : RuleProgram α :=
  program.liftM (inForce applies)

@[simp]
theorem restrict_pure (applies : RuleCode → Bool) (a : α) :
    (pure a : RuleProgram α).restrict applies = pure a := rfl

@[simp]
theorem restrict_bind (applies : RuleCode → Bool) (program : RuleProgram α)
    (next : α → RuleProgram β) :
    (program >>= next).restrict applies =
      program.restrict applies >>= fun a => (next a).restrict applies :=
  FreeM.liftM_bind _ program next

@[simp]
theorem restrict_rule (applies : RuleCode → Bool) (code : RuleCode) (holds : Bool) :
    (rule code holds).restrict applies = rule code (holds || !applies code) := by
  simp [restrict, rule]

@[simp]
theorem restrict_reject (applies : RuleCode → Bool) (reason : Impossible) :
    (reject reason : RuleProgram α).restrict applies = reject reason :=
  congrArg (FreeM.liftBind (P := RuleSig) (.reject reason))
    (funext fun impossible : Empty => impossible.elim)

@[simp]
theorem restrict_ensure (applies : RuleCode → Bool) (holds : Bool) (reason : Impossible) :
    (ensure holds reason).restrict applies = ensure holds reason := by
  cases holds <;> simp [ensure]

@[simp]
theorem restrict_need (applies : RuleCode → Bool) (value : Option α) (reason : Impossible) :
    (need value reason).restrict applies = need value reason := by
  cases value <;> simp [need]

/-- Restricting a program that starts by checking a rule restricts the check and then the
rest. -/
theorem restrict_liftBind_require (applies : RuleCode → Bool) (code : RuleCode) (holds : Bool)
    (continuation : Unit → RuleProgram α) :
    restrict applies (FreeM.liftBind (P := RuleSig) (.require code holds) continuation) =
      FreeM.liftBind (P := RuleSig) (.require code (holds || !applies code))
        fun u => restrict applies (continuation u) := rfl

/-- An assembly that applies every rule reads the program itself. -/
theorem restrict_true (program : RuleProgram α) : program.restrict (fun _ => true) = program := by
  induction program with
  | pure a => rfl
  | liftBind op continuation ih =>
    cases op with
    | require code holds =>
      simp only [restrict, FreeM.liftM, inForce_require, Bool.not_true, Bool.or_false]
      exact congrArg _ (funext fun u => ih u)
    | reject reason =>
      exact congrArg (FreeM.liftBind (P := RuleSig) (.reject reason))
        (funext fun impossible : Empty => impossible.elim)

/-- The specification of one instruction for an assembly that applies only the rules that
`applies` selects. A checked rule must hold or be out of force, and a rejection never holds. -/
def inOrderUnder (applies : RuleCode → Bool) : OpSpec RuleSig Prop
  | .require code holds, continuation => (holds = true ∨ applies code = false) ∧ continuation ()
  | .reject _, _ => False

/-- `inOrderUnder applies` is the pullback of `inOrder` along the handler that takes rules out
of force. -/
theorem pullback_inForce (applies : RuleCode → Bool) :
    inOrder.pullback (inForce applies) = inOrderUnder applies := by
  funext op continuation
  cases op with
  | require code holds =>
    cases holds <;> cases h : applies code <;>
      simp [OpSpec.pullback, inOrderUnder, h]
  | reject reason => rfl

/-- The restricted program is in order exactly when the program is in order for the assembly.
This is `FreeM.wpFold_liftM` for the handler that takes rules out of force. -/
theorem wpFold_inOrder_restrict (applies : RuleCode → Bool) (program : RuleProgram α)
    (post : α → Prop) :
    (program.restrict applies).wpFold inOrder post ↔
      program.wpFold (inOrderUnder applies) post := by
  rw [restrict, FreeM.wpFold_liftM, pullback_inForce]

/-- An assembly that applies fewer rules accepts every program that a stricter one accepts. -/
theorem Derives.restrict_mono {stricter applies : RuleCode → Bool}
    (fewer : ∀ code, applies code = true → stricter code = true) {program : RuleProgram α}
    {a : α} (h : (program.restrict stricter).Derives a) : (program.restrict applies).Derives a := by
  rw [Derives, wpFold_inOrder_restrict] at h ⊢
  induction program with
  | pure a' => exact h
  | liftBind op continuation ih =>
    cases op with
    | require code holds =>
      refine ⟨h.1.imp_right fun off => ?_, ih () h.2⟩
      cases happlies : applies code
      · rfl
      · exact absurd (fewer code happlies) (by simp [off])
    | reject reason => exact h.elim

/-- Taking rules out of force never rejects a program that is in order. -/
theorem Derives.restrict (applies : RuleCode → Bool) {program : RuleProgram α} {a : α}
    (h : program.Derives a) : (program.restrict applies).Derives a := by
  rw [← restrict_true program] at h
  exact h.restrict_mono fun _ _ => rfl

/-- A restricted program that starts by checking a rule derives a result exactly when the rule
holds or is not in force, and the rest derives the result. -/
theorem derives_restrict_rule_bind (applies : RuleCode → Bool) (code : RuleCode) (holds : Bool)
    (next : Unit → RuleProgram β) (b : β) :
    ((rule code holds >>= next).restrict applies).Derives b ↔
      (holds || !applies code) = true ∧ ((next ()).restrict applies).Derives b := by
  simp

theorem derives_restrict_ensure_bind (applies : RuleCode → Bool) (holds : Bool)
    (reason : Impossible) (next : Unit → RuleProgram β) (b : β) :
    ((ensure holds reason >>= next).restrict applies).Derives b ↔
      holds = true ∧ ((next ()).restrict applies).Derives b := by
  simp

end RuleProgram

end Parliament
