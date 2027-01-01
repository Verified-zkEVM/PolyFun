/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import PolyFun.Control.Monad.Measure.Relational.Deterministic
public import PolyFun.PFunctor.Handler.Stateful.Relational.Measure

/-!
# Relational lifts of stateful handlers up to a bad event

Regression checks for `Handler.Stateful.relWP_run`,
`Handler.Stateful.relWP_run_until_bad_of_lossless` and its event bound, in the coupling algebra
over `Option`. Two positive examples relate handlers with different state types. Three
counterexamples show that the coupling of two runs can fail without the mass hypotheses:

* the left handler fails from a bad state (no left losslessness after the bad step);
* the right handler fails from the state that it reaches after the bad step (no right
  losslessness);
* both handlers have the same success mass at every query from every state. However, the answer of
  the bad step selects continuations of different mass (equal per-query mass does not suffice).

In the first two counterexamples the other hypotheses of
`Handler.Stateful.relWP_run_until_bad_of_lossless` are proved. In the third, the per-query coupling,
absorption and equal per-query failure probabilities are proved. Each counterexample refutes the
coupling of the runs of a concrete program.

The budgeted lift `Handler.Stateful.relWP_run_until_bad_of_isRollBound` relates a counter and a
capped counter within a budget, including the zero budget. A program over budget refutes the
coupling of the runs while the other hypotheses hold, so the budget is needed. A last example shows
why the budgeted lift asks `afterBad` only for programs within budget: with a handler that fails
on forbidden requests, the obligation over all programs is false.

An event-bound example with different returned values shows that the bad-event term of
`Handler.Stateful.prEvent_run_le_add_prEvent_bad` can be needed in full.

A one-frame context checks `Handler.Stateful.relWP_run_plug` with two different holes, and a
control shows that unrelated holes give unrelated plugged runs. A shared prefix followed by
different continuations checks `Handler.Stateful.prEvent_run_bind_le_add_prEvent_bad`, with two
handlers whose continuations agree only from related states. For one handler
(`Handler.Stateful.prEvent_run_bind_le_add_prEvent_bad_self`) the bad-event term is again needed in
full.
-/

@[expose] public section

namespace PolyFunTest.PFunctor.Handler.Stateful.Relational

open _root_.PFunctor MAlgRelOrdered MeasureTheory

attribute [local instance] ExpectationWP.couplingAlgebra

/-- In the coupling algebra over `Option`, two present outputs are related by `R` when their
values are. -/
theorem relWP_some_some {α β : Type} (a : α) (b : β) {R : α → β → Prop} (h : R a b) :
    RelWP (some a : Option α) (some b : Option β) R := by
  rw [ExpectationWP.couplingAlgebra_relWP_iff]
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  exact (ExpectationWP.relWP_some_some_iff a b R).2 h

/-- In the coupling algebra over `Option`, two absent outputs are related by every relation: the
zero measure couples them. -/
theorem relWP_none_none {α β : Type} (R : α → β → Prop) :
    RelWP (none : Option α) (none : Option β) R := by
  rw [ExpectationWP.couplingAlgebra_relWP_iff]
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  exact ⟨⟨0, ⟨by simp [Measure.fst], by simp [Measure.snd]⟩⟩, by simp⟩

/-- In the coupling algebra over `Option`, an absent output is related to no present output. -/
theorem not_relWP_none_some {α β : Type} (b : β) (R : α → β → Prop) :
    ¬RelWP (none : Option α) (some b : Option β) R := by
  rw [ExpectationWP.couplingAlgebra_relWP_iff]
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  exact ExpectationWP.not_relWP_of_mass_ne _ _ (by simp) R

/-- In the coupling algebra over `Option`, a present output is related to no absent output. -/
theorem not_relWP_some_none {α β : Type} (a : α) (R : α → β → Prop) :
    ¬RelWP (some a : Option α) (none : Option β) R := by
  rw [ExpectationWP.couplingAlgebra_relWP_iff]
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  exact ExpectationWP.not_relWP_of_mass_ne _ _ (by simp) R

/-! ## The plain relational lift -/

/-- One request, answered by a number. -/
abbrev counter : PFunctor.{0, 0} := ⟨Unit, fun _ => Nat⟩

/-- Answer with the count and increment it. -/
def counting : Handler.Stateful Option Nat counter where
  toFun _ n := some (n, n + 1)

/-- Answer with the length of a log and extend the log. -/
def logging : Handler.Stateful Option (List Unit) counter where
  toFun _ l := some (l.length, () :: l)

/-- The two handlers return the same answers whenever the count is the length of the log, for
every program. -/
example {α : Type} (p : FreeM counter α) :
    RelWP (counting.run p 0) (logging.run p [])
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ z₁.2 = z₂.2.length) :=
  Handler.Stateful.relWP_run counting logging (fun n l => n = l.length)
    (fun _ n l h => relWP_some_some _ _ ⟨h, by simp [h]⟩) p 0 [] rfl

/-! ## A coupling up to a bad event -/

/-- One request, answered by `()`. -/
abbrev unitQuery : PFunctor.{0, 0} := ⟨Unit, fun _ => Unit⟩

/-- Ask twice. -/
def twice : FreeM unitQuery Unit :=
  FreeM.liftBind () fun _ => FreeM.liftBind () fun _ => pure ()

/-- Set the flag at every request. -/
def flagging : Handler.Stateful Option Bool unitQuery where
  toFun _ _ := some ((), true)

/-- Keep no state. -/
def plain : Handler.Stateful Option Unit unitQuery where
  toFun _ _ := some ((), ())

/-- The runs of `flagging` and `plain` are coupled up to the flag, for every program. -/
example {α : Type} (p : FreeM unitQuery α) :
    RelWP (flagging.run p false) (plain.run p ())
      (fun z₁ z₂ => z₁.2 = true ∨ (z₁.1 = z₂.1 ∧ True)) :=
  Handler.Stateful.relWP_run_until_bad_of_lossless flagging plain (fun _ _ => True) (· = true)
    (fun _ _ _ _ _ => relWP_some_some _ _ (Or.inl rfl))
    (fun _ _ _ => show prFail (some ((), true)) = 0 from prFail_pure _)
    (fun _ _ _ => by simp [flagging, StateT.run])
    (fun _ _ => show prFail (some ((), ())) = 0 from prFail_pure _) p false () (Or.inr trivial)

/-- The event bound for `flagging` and `plain` on a program with two requests. -/
example (E : Unit → Prop) :
    prEvent ((fun z => E z.1) <$> flagging.run twice false) ≤
      prEvent ((fun z => E z.1) <$> plain.run twice ()) +
        prEvent ((fun z => z.2 = true) <$> flagging.run twice false) :=
  Handler.Stateful.prEvent_run_le_add_prEvent_bad flagging plain (fun _ _ => True) (· = true)
    (fun _ _ _ _ _ => relWP_some_some _ _ (Or.inl rfl))
    (fun _ _ _ => show prFail (some ((), true)) = 0 from prFail_pure _)
    (fun _ _ _ => by simp [flagging, StateT.run])
    (fun _ _ => show prFail (some ((), ())) = 0 from prFail_pure _)
    E twice false () (Or.inr trivial)

/-! ## The bad-event term of the event bound -/

/-- One request, answered by a Boolean. -/
abbrev boolQuery : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- Ask once and return the answer. -/
def askBool : FreeM boolQuery Bool :=
  FreeM.liftBind () pure

/-- Answer `true` and set the flag. -/
def answerTrue : Handler.Stateful Option Bool boolQuery where
  toFun _ _ := some (true, true)

/-- Answer `false` and keep no state. -/
def answerFalse : Handler.Stateful Option Unit boolQuery where
  toFun _ _ := some (false, ())

/-- The event bound for `answerTrue` and `answerFalse`, with the event that the answer is `true`. -/
theorem answerTrue_event_le :
    prEvent ((fun z => z.1 = true) <$> answerTrue.run askBool false) ≤
      prEvent ((fun z => z.1 = true) <$> answerFalse.run askBool ()) +
        prEvent ((fun z => z.2 = true) <$> answerTrue.run askBool false) :=
  Handler.Stateful.prEvent_run_le_add_prEvent_bad answerTrue answerFalse (fun _ _ => True)
    (· = true) (fun _ _ _ _ _ => relWP_some_some _ _ (Or.inl rfl))
    (fun _ _ _ => show prFail (some (true, true)) = 0 from prFail_pure _)
    (fun _ _ _ => by simp [answerTrue, StateT.run])
    (fun _ _ => show prFail (some (false, ())) = 0 from prFail_pure _)
    (· = true) askBool false () (Or.inr trivial)

/-- The bound above is tight: the left run returns `true` with probability one, the right run
never does, and the left run ends flagged with probability one. Without the bad-event term the
bound would fail. -/
example :
    prEvent ((fun z => z.1 = true) <$> answerTrue.run askBool false) = 1 ∧
      prEvent ((fun z => z.1 = true) <$> answerFalse.run askBool ()) = 0 ∧
      prEvent ((fun z => z.2 = true) <$> answerTrue.run askBool false) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [askBool, answerTrue, answerFalse, StateT.run]

/-! ## The left handler fails after the bad step -/

/-- Fail from a flagged state, otherwise set the flag. -/
def failAfterFlag : Handler.Stateful Option Bool unitQuery where
  toFun _ s := if s then none else some ((), true)

/-- The per-query coupling holds from unflagged states. -/
example : ∀ (q : unitQuery.A) (s₁ : Bool) (s₂ : Unit), True → ¬s₁ = true →
    RelWP ((failAfterFlag q).run s₁) ((plain q).run s₂)
      (fun r₁ r₂ => r₁.2 = true ∨ (r₁.1 = r₂.1 ∧ True)) := by
  rintro _ s₁ _ _ hs
  simp only [Bool.not_eq_true] at hs
  subst hs
  exact relWP_some_some _ _ (Or.inl rfl)

/-- Flagged states are absorbing almost surely: the failing step has the zero measure. -/
example : ∀ (q : unitQuery.A) (t : Bool), t = true →
    letI : MeasurableSpace (unitQuery.B q × Bool) := ⊤
    ∀ᵐ z ∂evalDist ((failAfterFlag q).run t), z.2 = true := by
  rintro _ _ rfl
  simp [failAfterFlag, StateT.run]

/-- The right handler is lossless. -/
example : ∀ (q : unitQuery.A) (t : Unit), prFail ((plain q).run t) = 0 :=
  fun _ _ => show prFail (some ((), ())) = 0 from prFail_pure _

/-- The left handler is not lossless from a flagged state. -/
example : ¬prFail ((failAfterFlag ()).run true) = 0 := by
  let _ : MeasurableSpace (unitQuery.B () × Bool) := ⊤
  simp [failAfterFlag, StateT.run, prFail_eq_defect, Measure.defect]

/-- The runs of a program with two requests are not coupled: the left run fails. -/
example : ¬RelWP (failAfterFlag.run twice false) (plain.run twice ())
    (fun z₁ z₂ => z₁.2 = true ∨ (z₁.1 = z₂.1 ∧ True)) :=
  not_relWP_none_some (((), ()) : Unit × Unit) _

/-! ## The right handler fails after the bad step -/

/-- The per-query coupling holds from related unflagged states. -/
example : ∀ (q : unitQuery.A) (s₁ s₂ : Bool), s₂ = false → ¬s₁ = true →
    RelWP ((flagging q).run s₁) ((failAfterFlag q).run s₂)
      (fun r₁ r₂ => r₁.2 = true ∨ (r₁.1 = r₂.1 ∧ r₂.2 = false)) := by
  rintro _ _ _ rfl _
  exact relWP_some_some _ _ (Or.inl rfl)

/-- The left handler is lossless and absorbing. -/
example : ∀ (q : unitQuery.A) (t : Bool), t = true →
    prFail ((flagging q).run t) = 0 ∧
      letI : MeasurableSpace (unitQuery.B q × Bool) := ⊤
      ∀ᵐ z ∂evalDist ((flagging q).run t), z.2 = true := by
  rintro _ _ rfl
  exact ⟨show prFail (some ((), true)) = 0 from prFail_pure _, by simp [flagging, StateT.run]⟩

/-- The right handler is not lossless from the flagged state that it reaches. -/
example : ¬prFail ((failAfterFlag ()).run true) = 0 := by
  let _ : MeasurableSpace (unitQuery.B () × Bool) := ⊤
  simp [failAfterFlag, StateT.run, prFail_eq_defect, Measure.defect]

/-- The runs of a program with two requests are not coupled: the right run fails. -/
example : ¬RelWP (flagging.run twice false) (failAfterFlag.run twice false)
    (fun z₁ z₂ => z₁.2 = true ∨ (z₁.1 = z₂.1 ∧ z₂.2 = false)) :=
  not_relWP_some_none (((), true) : Unit × Bool) _

/-! ## Equal per-query mass does not suffice -/

/-- Request `false` is answered by a Boolean; request `true` is answered by `()`. -/
abbrev branching : PFunctor.{0, 0} := ⟨Bool, fun q => cond q Unit Bool⟩

/-- Answer `true` to request `false` and set the flag; fail at request `true`. -/
def branchLeft : Handler.Stateful Option Bool branching where
  toFun
    | false => fun _ => some (true, true)
    | true => fun _ => none

/-- Answer `false` to request `false`; fail at request `true`. -/
def branchRight : Handler.Stateful Option Unit branching where
  toFun
    | false => fun _ => some (false, ())
    | true => fun _ => none

/-- Ask request `false`; on the answer `true`, ask request `true`. -/
def branchProgram : FreeM branching Unit :=
  FreeM.liftBind false fun a =>
    cond (show Bool from a) (FreeM.liftBind true fun _ => pure ()) (pure ())

/-- The two handlers have the same failure probability at every request from every state. -/
example : ∀ (q : branching.A) (s₁ : Bool) (s₂ : Unit),
    prFail ((branchLeft q).run s₁) = prFail ((branchRight q).run s₂) := by
  rintro (_ | _) _ _
  · exact (show prFail (some (true, true)) = 0 from prFail_pure _).trans
      (show prFail (some (false, ())) = 0 from prFail_pure _).symm
  · rfl

/-- The per-query coupling holds from every state: request `false` sets the flag, and request
`true` fails on both sides. -/
example : ∀ (q : branching.A) (s₁ : Bool) (s₂ : Unit),
    RelWP ((branchLeft q).run s₁) ((branchRight q).run s₂)
      (fun r₁ r₂ => r₁.2 = true ∨ (r₁.1 = r₂.1 ∧ True)) := by
  rintro (_ | _) _ _
  · exact relWP_some_some _ _ (Or.inl rfl)
  · exact relWP_none_none _

/-- Flagged states are absorbing almost surely. -/
example : ∀ (q : branching.A) (t : Bool), t = true →
    letI : MeasurableSpace (branching.B q × Bool) := ⊤
    ∀ᵐ z ∂evalDist ((branchLeft q).run t), z.2 = true := by
  rintro (_ | _) _ rfl <;> simp [branchLeft, StateT.run]

/-- The runs of `branchProgram` are not coupled: the left run takes the failing branch. -/
example : ¬RelWP (branchLeft.run branchProgram false) (branchRight.run branchProgram ())
    (fun z₁ z₂ => z₁.2 = true ∨ (z₁.1 = z₂.1 ∧ True)) :=
  not_relWP_none_some (((), ()) : Unit × Unit) _

/-! ## The budgeted lift -/

/-- In the coupling algebra over `Option`, two present outputs are related exactly when their
values are. -/
theorem relWP_some_some_iff {α β : Type} (a : α) (b : β) (R : α → β → Prop) :
    RelWP (some a : Option α) (some b : Option β) R ↔ R a b := by
  rw [ExpectationWP.couplingAlgebra_relWP_iff]
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  exact ExpectationWP.relWP_some_some_iff a b R

/-- Answer with the count, capped at `k`, and increment the count up to `k`. -/
def saturating (k : Nat) : Handler.Stateful Option Nat counter where
  toFun _ n := some (min n k, min (n + 1) k)

/-- A request is admitted while budget remains, and it spends one unit. -/
abbrev Within {α : Type} (p : FreeM counter α) (b : Nat) : Prop :=
  p.IsRollBound b (fun _ b => 0 < b) (fun _ b => b - 1)

/-- Suppose that budget `b` remains and the count plus `b` is at most `k`. Then one request keeps
both counts equal, with one unit less budget. -/
theorem counting_saturating_step (k : Nat) : ∀ (q : counter.A) (b : Nat) (s₁ s₂ : Nat), 0 < b →
    (s₁ = s₂ ∧ s₁ + b ≤ k) → ¬False →
    RelWP ((counting q).run s₁) ((saturating k q).run s₂)
      (fun r₁ r₂ => False ∨ (r₁.1 = r₂.1 ∧ (r₁.2 = r₂.2 ∧ r₁.2 + (b - 1) ≤ k))) := by
  rintro _ b s₁ _ hb ⟨rfl, hk⟩ -
  exact relWP_some_some _ _ (Or.inr ⟨by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega⟩)

/-- Within budget `k`, the counter and the counter capped at `k` return the same values. -/
example (k : Nat) {α : Type} (p : FreeM counter α) (hp : Within p k) :
    RelWP (counting.run p 0) ((saturating k).run p 0)
      (fun z₁ z₂ => False ∨ (z₁.1 = z₂.1 ∧ z₁.2 = z₂.2)) :=
  Handler.Stateful.relWP_run_until_bad_of_isRollBound counting (saturating k)
    (fun b n m => n = m ∧ n + b ≤ k) (· = ·) (fun _ => False) (fun _ _ _ h => h.1)
    (counting_saturating_step k) (fun _ _ _ _ _ _ _ hb => hb.elim) p k hp 0 0
    (Or.inr ⟨rfl, by omega⟩)

/-- With zero budget, only programs without requests qualify, and the lift still applies. -/
example {α : Type} (p : FreeM counter α) (hp : Within p 0) :
    RelWP (counting.run p 0) ((saturating 0).run p 0)
      (fun z₁ z₂ => False ∨ (z₁.1 = z₂.1 ∧ z₁.2 = z₂.2)) :=
  Handler.Stateful.relWP_run_until_bad_of_isRollBound counting (saturating 0)
    (fun b n m => n = m ∧ n + b ≤ 0) (· = ·) (fun _ => False) (fun _ _ _ h => h.1)
    (counting_saturating_step 0) (fun _ _ _ _ _ _ _ hb => hb.elim) p 0 hp 0 0
    (Or.inr ⟨rfl, le_rfl⟩)

/-- A request at zero budget is not admitted. -/
example : ¬Within (FreeM.liftBind (P := counter) () fun _ => pure ()) 0 := fun h => by
  simpa using ((FreeM.isRollBound_liftBind_iff _ _ _ _ _).1 h).1

/-- Ask twice and return the second answer. -/
def secondAnswer : FreeM counter Nat :=
  FreeM.liftBind () fun _ => FreeM.liftBind () fun a => pure a

/-- `secondAnswer` exceeds budget `1`, and the two runs end in different states. With `k = 1`,
`counting_saturating_step 1` gives the per-query judgment, and the runs start at budget `1` from
related states. Only `IsRollBound` fails. -/
example : ¬RelWP (counting.run secondAnswer 0) ((saturating 1).run secondAnswer 0)
    (fun z₁ z₂ => False ∨ (z₁.1 = z₂.1 ∧ z₁.2 = z₂.2)) := by
  change ¬RelWP (some ((1 : Nat), (2 : Nat))) (some ((1 : Nat), (1 : Nat))) _
  rw [relWP_some_some_iff]
  simp

/-- `secondAnswer` exceeds budget `1`: the second request comes at budget `0`. -/
example : ¬Within secondAnswer 1 := fun h => by
  have h' := ((FreeM.isRollBound_liftBind_iff _ _ _ _ _).1 h).2 0
  simpa using ((FreeM.isRollBound_liftBind_iff _ _ _ _ _).1 h').1

/-! ## `afterBad` only for programs within budget -/

/-- Two requests: `true` is admitted by the budget, `false` never is. -/
abbrev gated : PFunctor.{0, 0} := ⟨Bool, fun _ => Unit⟩

/-- Set the flag at an admitted request and fail at a forbidden one. -/
def flagOrFail : Handler.Stateful Option Bool gated where
  toFun q _ := if q then some ((), true) else none

/-- Answer every request and keep no state. -/
def answerAll : Handler.Stateful Option Unit gated where
  toFun _ _ := some ((), ())

/-- An `afterBad` obligation over all programs fails for `flagOrFail` and `answerAll`: from a
flagged state, the forbidden request fails on the left while the right program returns. The
budgeted lift asks `afterBad` only for programs within budget, which never make the forbidden
request. -/
example : ¬RelWP (flagOrFail.run (FreeM.liftBind false pure) true)
    (answerAll.run (pure () : FreeM gated Unit) ()) (fun z₁ _ => z₁.2 = true) :=
  not_relWP_none_some (((), ()) : Unit × Unit) _

/-! ## A shared context and a shared prefix

`Handler.Stateful.relWP_run_plug` relates the runs of two programs plugged into one context. The
control after its check shows that it needs related holes: the run takes the frame into the hole,
and unrelated holes give unrelated runs.

`Handler.Stateful.prEvent_run_bind_le_add_prEvent_bad` bounds an event after a shared prefix. The
check with `counting` and `logging` fails if the bound asks for its continuations to be coupled from
unrelated states, and the control after it shows that they are not. The two bounds on continuations
of `askBool`, one for each side, fail if the bad-event term is dropped. The last check computes both
probabilities, and so shows that neither bound holds without the term. -/

/-- Ask once: at `true` continue at the hole, at `false` return `0`. -/
def askFrame : FreeM.Context boolQuery Nat :=
  [⟨⟨(), true⟩, fun _ => pure 0⟩]

/-- With `answerTrue` on both sides, the hole that returns `1` at once and the hole that asks again
before returning `1` give runs with equal values. -/
example (s : Bool) :
    RelWP (answerTrue.run (askFrame.plug (pure 1)) s)
      (answerTrue.run (askFrame.plug (FreeM.liftBind () fun _ => pure 1)) s)
      (fun z₁ z₂ => z₁.1 = z₂.1) :=
  Handler.Stateful.relWP_run_plug answerTrue answerTrue (· = ·)
    (fun _ _ _ _ => relWP_some_some _ _ ⟨rfl, rfl⟩) (fun _ _ _ _ => rfl) askFrame
    (fun s₁ _ _ => show RelWP (some ((1 : Nat), s₁)) (some ((1 : Nat), true)) _ from
      relWP_some_some _ _ rfl) s s rfl

/-- Control: holes returning `1` and `2` are unrelated, and so are the plugged runs, because
`answerTrue` takes the frame into the hole. -/
example : ¬RelWP (answerTrue.run (askFrame.plug (pure 1)) false)
    (answerTrue.run (askFrame.plug (pure 2)) false) (fun z₁ z₂ => z₁.1 = z₂.1) := by
  change ¬RelWP (some ((1 : Nat), true)) (some ((2 : Nat), true)) _
  rw [relWP_some_some_iff]
  decide

/-- Ask for the count and return it. -/
def askCount : FreeM counter Nat :=
  FreeM.liftBind () pure

/-- Ask for the count, ask again, and return the first answer. -/
def askCountTwice : FreeM counter Nat :=
  FreeM.liftBind () fun n => FreeM.liftBind () fun _ => pure n

/-- After any shared prefix, `counting` on `askCountTwice` returns `k` at most as often as `logging`
on `askCount`. The continuations agree because the count is the length of the log. -/
example {β : Type} (p : FreeM counter β) (k : Nat) :
    prEvent ((fun z => z.1 = k) <$> counting.run (p >>= fun _ => askCountTwice) 0) ≤
      prEvent ((fun z => z.1 = k) <$> logging.run (p >>= fun _ => askCount) []) +
        prEvent ((fun _ => False) <$> counting.run (p >>= fun _ => askCountTwice) 0) :=
  Handler.Stateful.prEvent_run_bind_le_add_prEvent_bad counting logging (fun n l => n = l.length)
    (fun _ n l h => relWP_some_some _ _ ⟨h, by simp [h]⟩) p
    (fun _ n l h => show RelWP (some (n, n + 2)) (some (l.length, () :: l)) _ from
      relWP_some_some _ _ (Or.inr fun hk => h ▸ hk)) 0 [] rfl

/-- Control: from the count `1` and the empty log the same continuations return `1` and `0`. -/
example : ¬RelWP (counting.run askCountTwice 1) (logging.run askCount [])
    (fun z₁ z₂ => False ∨ (z₁.1 = 1 → z₂.1 = 1)) := by
  change ¬RelWP (some (1, 3)) (some (0, [()])) _
  rw [relWP_some_some_iff]
  decide

/-- After the shared prefix `askBool`, the continuations return `true` and `false`, related up to
the bad event that the left value is `true`. -/
theorem prefix_event_le :
    prEvent ((fun z => z.1 = true) <$> answerTrue.run (askBool >>= fun _ => pure true) false) ≤
      prEvent ((fun z => z.1 = true) <$> answerTrue.run (askBool >>= fun _ => pure false) false) +
        prEvent ((fun z => z.1 = true) <$> answerTrue.run (askBool >>= fun _ => pure true) false) :=
  Handler.Stateful.prEvent_run_bind_le_add_prEvent_bad_self answerTrue askBool
    (f₁ := fun _ => pure true) (f₂ := fun _ => pure false) (bad := fun z => z.1 = true)
    (fun _ _ => relWP_some_some _ _ (Or.inl rfl)) (fun z => z.1 = true) false

/-- The right-hand bound for the same continuations in the other order, with the bad event that the
left value is `false`. -/
theorem prefix_event_right_le :
    prEvent ((fun z => z.1 = true) <$> answerTrue.run (askBool >>= fun _ => pure true) false) ≤
      prEvent ((fun z => z.1 = true) <$> answerTrue.run (askBool >>= fun _ => pure false) false) +
        prEvent ((fun z => z.1 = false) <$>
          answerTrue.run (askBool >>= fun _ => pure false) false) :=
  Handler.Stateful.prEvent_run_bind_right_le_add_prEvent_bad_self answerTrue askBool
    (f₁ := fun _ => pure false) (f₂ := fun _ => pure true) (bad := fun z => z.1 = false)
    (fun _ _ => relWP_some_some _ _ (Or.inl rfl)) (fun z => z.1 = true) false

/-- Both prefix bounds are tight: the first run returns `true` with probability one, the
second never does, and the first run ends in a bad outcome with probability one. -/
example :
    prEvent ((fun z => z.1 = true) <$> answerTrue.run (askBool >>= fun _ => pure true) false) = 1 ∧
      prEvent ((fun z => z.1 = true) <$>
        answerTrue.run (askBool >>= fun _ => pure false) false) = 0 := by
  change prEvent ((fun z => z.1 = true) <$> (some (true, true) : Option (Bool × Bool))) = 1 ∧
    prEvent ((fun z => z.1 = true) <$> (some (false, true) : Option (Bool × Bool))) = 0
  constructor <;> simp

end PolyFunTest.PFunctor.Handler.Stateful.Relational
