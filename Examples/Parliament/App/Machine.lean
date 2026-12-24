/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Minutes.Render
public import Examples.Parliament.App.Options
public import Examples.Parliament.Retraction
public import PolyFun.PFunctor.Dynamical.DynComputation.Resumable

/-! # The terminal application's explicit persistence and publication protocol -/

@[expose] public section

namespace Parliament.App

/-- Operator actions are distinct from parliamentary commands and never imply adjournment.
`enter` gives the commands of one line. With `override`, a step that breaches a rule of order
is recorded with its breach. With `imply`, a command is entered after the routine steps that it
implies. `undo` takes the last recorded steps back. `attempt` reads the commands of a line and
records nothing, and `options` asks which lines are in order. -/
inductive Action where
  | enter (commands : List (Command wordDomain)) (override : Bool := false)
      (imply : Bool := false)
  | undo (steps : Nat)
  | attempt (commands : List (Command wordDomain)) (imply : Bool := false)
  | options
  | judge
  | export
  | status
  | audit
  | quit
  | note (message : String)
  | invalid (message : String)

/-- Typed application effects, interpreted by a real or simulated backend. -/
inductive Effect (config : Configuration) where
  | read (state : AssemblyState wordDomain)
  | clock
  | judge (request : JudgmentRequest wordDomain)
  | tell (message : String)
  | persist (journal : Journal wordDomain config.rules)
  | publish (journal : Journal wordDomain config.rules)
      (payload : Artifacts config.metadata journal)

/-- Backend failures are explicit responses, never a successful publication certificate. -/
def Effect.Response {config : Configuration} : Effect config → Type
  | .read _ => Except String Action
  | .clock => Except String Instant
  | .judge request => Except String (Option (JudgmentReply request))
  | .tell _ | .persist _ | .publish .. => Except String Unit

/-- Polynomial effect signature shared by the IO executable and deterministic tests. -/
def Effects (config : Configuration) : PFunctor where
  A := Effect config
  B := Effect.Response

/-- Successful or failed application exit with its last acknowledged journal. -/
structure Exit (config : Configuration) where
  /-- Last journal acknowledged after successful persistence. -/
  journal : Journal wordDomain config.rules
  /-- Process status; zero means the requested draft export completed. -/
  code : UInt32

/-- Operational phases; a validated successor is uncommitted until persistence succeeds. -/
inductive State (config : Configuration) where
  | ready (journal : Journal wordDomain config.rules)
  | stamp (journal : Journal wordDomain config.rules) (commands : List (Command wordDomain))
      (override : Bool := false) (imply : Bool := false)
  | persist (journal : Journal wordDomain config.rules) (entered : Entered journal)
  | retract (journal : Journal wordDomain config.rules) (steps : Nat)
  | attempt (journal : Journal wordDomain config.rules) (commands : List (Command wordDomain))
      (imply : Bool)
  | survey (journal : Journal wordDomain config.rules)
  | judge (journal : Journal wordDomain config.rules) (request : JudgmentRequest wordDomain)
  | publish (journal : Journal wordDomain config.rules) (exitAfter : Bool)
  | notice (journal : Journal wordDomain config.rules) (message : String)
      (exitCode : Option UInt32 := none)
  | done (result : Exit config)

/-- Read the last acknowledged meeting state, excluding any candidate awaiting persistence. -/
def State.committed {config : Configuration} : State config → Journal wordDomain config.rules
  | .ready journal | .stamp journal .. | .persist journal _ | .retract journal _ |
    .attempt journal .. | .survey journal | .judge journal _ | .publish journal _ |
    .notice journal .. => journal
  | .done result => result.journal

/-- The text of a rejection: the reason, then the names of any further rules of order the
input breaches in this state. When the same command would be recorded with an override, the
text says how to enter it. -/
def rejectionNotice (rules : Rules) (state : AssemblyState wordDomain)
    (input : Input wordDomain) (rejection : Rejection) : String :=
  let others := (breaches rules state input).filter fun code => rejection != .breach code
  let also := if others.isEmpty then "" else
    "; also breached: " ++ ", ".intercalate (others.map (·.name))
  let hint := match rejection, step rules state { input with override := true } with
    | .breach _, .ok _ => ". Enter `!` to record it as it happened"
    | _, _ => ""
  s!"{rejection.describe}{also}{hint}"

/-- The line of the shorthand for a command in a state, for a notice. -/
def stepText (state : AssemblyState wordDomain) (command : Command wordDomain) : String :=
  (Shorthand.write state command).getD "a command with no line"

/-- The notice for a line that was refused. It names the step when the line implied it or when
other steps came before it, and it says that none of them was kept. `outcome` begins the
notice, and `kept` says whether the line was to be recorded. -/
def refusalNotice (rules : Rules) (refused : Refused wordDomain)
    (outcome : String := "Rejected") (kept : Bool := true) : String :=
  let step := stepText refused.before refused.input.command
  let place := if refused.implied then s!" at `{step}`, a step that the line implies"
    else if refused.entered > 0 then s!" at `{step}`" else ""
  let nothing := if kept && refused.entered > 0 then ". Nothing from this line was entered"
    else ""
  s!"{outcome}{place}: " ++
    rejectionNotice rules refused.before refused.input refused.rejection ++ nothing

/-- The rules of order that a step breaches, with their citations. -/
def breachText (flags : List RuleCode) : String :=
  ", ".intercalate (flags.map fun code => s!"{code.name} [RONR {code.cite}]")

/-- The notice for a line that was entered. A line of one step gives its revision, and the
rules of order that it breaches. A line of several steps lists them. -/
def acceptanceNotice {rules : Rules} {journal : Journal wordDomain rules}
    (entered : Entered journal) : String :=
  match entered.steps with
  | [] => "Nothing was entered."
  | [step] =>
    if step.flags.isEmpty then s!"Accepted revision {step.revision}."
    else s!"Recorded revision {step.revision} out of order: {breachText step.flags}."
  | first :: rest =>
    let last := (rest.getLast?.getD first).revision
    s!"Accepted revisions {first.revision} to {last}:" ++
      String.join ((first :: rest).map fun step =>
        let notes := (if step.implied then ["implied"] else []) ++
          (if step.flags.isEmpty then [] else [s!"out of order: {breachText step.flags}"])
        s!"\n  {stepText step.before step.command}" ++
          (if notes.isEmpty then "" else s!" ({"; ".intercalate notes})"))

/-- What a line would do if it were entered now. Nothing is recorded. -/
def attemptNotice {rules : Rules} (journal : Journal wordDomain rules) (now : Instant)
    (commands : List (Command wordDomain)) (imply : Bool) : String :=
  match journal.enter now false imply commands with
  | .error refused => refusalNotice rules refused "Would be rejected" false
  | .ok entered =>
    match entered.steps with
    | [] => "This line would enter nothing."
    | [_] => "In order. Nothing was recorded."
    | steps => "In order. Nothing was recorded. The line would enter:" ++
        String.join (steps.map fun step =>
          s!"\n  {stepText step.before step.command}" ++ if step.implied then " (implied)" else "")

/-- Pure validation prepares persistence. A line that is refused, or that enters nothing,
retains the current certified journal. -/
def prepare {config : Configuration} (journal : Journal wordDomain config.rules)
    (now : Instant) (commands : List (Command wordDomain)) (override imply : Bool) :
    State config :=
  match journal.enter now override imply commands with
  | .error refused => .notice journal (refusalNotice config.rules refused)
  | .ok entered =>
    if entered.steps.isEmpty then .notice journal (acceptanceNotice entered)
    else .persist journal entered

/-- Only a successful persistence response installs the extended journal. -/
def finishPersist {config : Configuration} (journal : Journal wordDomain config.rules)
    (entered : Entered journal) (response : Except String Unit) : State config :=
  match response with
  | .ok () => .notice entered.next (acceptanceNotice entered)
  | .error error =>
    .notice journal ("Journal persistence failed; stop and recover by replay. " ++ error) (some 1)

/-- The journal with its last `steps` recorded steps taken back. Each step is noted in the
words of the shorthand. -/
def taken {rules : Rules} (journal : Journal wordDomain rules) (steps : Nat) :
    Journal wordDomain rules := journal.undo stepText steps

/-- The notice for steps that were taken back, in the order in which they had been entered. -/
def retractionNotice {rules : Rules} (journal : Journal wordDomain rules) (steps : Nat) :
    String :=
  match ((taken journal steps).retracted.drop journal.retracted.length).reverse with
  | [] => "Nothing was taken back."
  | [step] => s!"Took back revision {step.revision}: {step.text}"
  | first :: rest =>
    let last := (rest.getLast?.getD first).revision
    s!"Took back revisions {first.revision} to {last}:" ++
      String.join ((first :: rest).map fun step => s!"\n  {step.text}")

/-- Only a successful persistence response installs the journal without the steps. -/
def finishRetract {config : Configuration} (journal : Journal wordDomain config.rules)
    (steps : Nat) (response : Except String Unit) : State config :=
  match response with
  | .ok () => .notice (taken journal steps) (retractionNotice journal steps)
  | .error error =>
    .notice journal ("Journal persistence failed; stop and recover by replay. " ++ error) (some 1)

/-- Take steps back when the journal has that many. -/
def retract {config : Configuration} (journal : Journal wordDomain config.rules) (steps : Nat) :
    State config :=
  let recorded := journal.history.inputs.length
  if steps == 0 then .notice journal "Nothing was taken back."
  else if recorded < steps then
    .notice journal (if recorded == 0 then "The journal has no recorded step to take back."
      else s!"The journal has {recorded} recorded steps, so {steps} cannot be taken back.")
  else .retract journal steps

/-- Process one operator action without performing IO inside the procedural state machine. -/
def handleAction {config : Configuration} (journal : Journal wordDomain config.rules) :
    Action → State config
  | .enter commands override imply => .stamp journal commands override imply
  | .undo steps => retract journal steps
  | .attempt commands imply => .attempt journal commands imply
  | .options => .survey journal
  | .judge => match journal.state.judgment with
    | some request => .judge journal request
    | none => .notice journal "No judgment is outstanding."
  | .export => .publish journal false
  | .quit => .publish journal true
  | .status => .notice journal
      s!"Meeting {journal.state.calendar.meeting}, revision {journal.state.revision}; \
        phase {phaseText journal.state.phase}; {journal.state.pending.length} pending questions; \
        {journal.state.suspended.length} suspended bundles.{notInForceText config.rules}"
  | .audit => .notice journal (auditText journal)
  | .note message => .notice journal message
  | .invalid message => .notice journal ("Input error: " ++ message)

/-- A single observable application interaction or a final return. -/
def machineStep (config : Configuration) (state : State config) :
    Exit config ⊕ (Effects config).Obj (State config) :=
  match state with
  | .done result => .inl result
  | .ready journal => .inr ⟨.read journal.state, fun response => match response with
      | .ok action => handleAction journal action
      | .error error => .notice journal ("Input failed: " ++ error) (some 1)⟩
  | .stamp journal commands override imply => .inr ⟨.clock, fun response => match response with
      | .ok now => prepare journal now commands override imply
      | .error error => .notice journal ("Clock failed: " ++ error) (some 1)⟩
  | .persist journal entered =>
    .inr ⟨.persist entered.next, finishPersist journal entered⟩
  | .retract journal steps => .inr ⟨.persist (taken journal steps), finishRetract journal steps⟩
  | .attempt journal commands imply => .inr ⟨.clock, fun response => match response with
      | .ok now => .notice journal (attemptNotice journal now commands imply)
      | .error error => .notice journal ("Clock failed: " ++ error) (some 1)⟩
  | .survey journal => .inr ⟨.clock, fun response => match response with
      | .ok now => .notice journal (Options.text journal now)
      | .error error => .notice journal ("Clock failed: " ++ error) (some 1)⟩
  | .judge journal request => .inr ⟨.judge request, fun response => match response with
      | .ok (some reply) => .stamp journal [reply.command journal.state.chair]
      | .ok none => .ready journal
      | .error error => .notice journal ("Judgment input failed: " ++ error) (some 1)⟩
  | .publish journal exitAfter =>
    .inr ⟨.publish journal (artifacts config.metadata journal), fun response => match response with
      | .ok () => .notice journal s!"Published draft revision {journal.state.revision}."
          (if exitAfter then some 0 else none)
      | .error error => .notice journal ("Draft publication failed: " ++ error)
          (if exitAfter then some 1 else none)⟩
  | .notice journal message exitCode => .inr ⟨.tell message, fun response => match response with
      | .error _ => .done ⟨journal, 1⟩
      | .ok () => match exitCode with
        | some code => .done ⟨journal, code⟩
        | none => .ready journal⟩

/-- An executable returning dynamical system; the generic IO driver interprets its exposed
effects. -/
def application (config : Configuration) :
    PFunctor.DynSystem.DynComputation (Effects config)
      (Journal wordDomain config.rules) (Exit config) :=
  PFunctor.DynSystem.DynComputation.ofStep (machineStep config) .ready

theorem prepare_preserves_committed {config : Configuration}
    (journal : Journal wordDomain config.rules) (now : Instant)
    (commands : List (Command wordDomain)) (override imply : Bool) :
    (prepare journal now commands override imply).committed = journal := by
  unfold prepare
  split
  · rfl
  · split <;> rfl

theorem failed_persistence_preserves {config : Configuration}
    (journal : Journal wordDomain config.rules) (entered : Entered journal) (error : String) :
    (finishPersist journal entered (.error error)).committed = journal := rfl

/-- A line whose persistence succeeds installs exactly the journal that was persisted. -/
theorem successful_persistence_installs {config : Configuration}
    (journal : Journal wordDomain config.rules) (entered : Entered journal) :
    (finishPersist journal entered (.ok ())).committed = entered.next := rfl

/-- A line whose persistence succeeds adds its inputs after those of the journal. -/
theorem successful_persistence_extends {config : Configuration}
    (journal : Journal wordDomain config.rules) (entered : Entered journal) :
    ∃ added, (finishPersist journal entered (.ok ())).committed.history.inputs =
      journal.history.inputs ++ added := entered.grows.inputs

/-- Steps whose removal is persisted are taken back, and the journal that is installed is the
one that was persisted. -/
theorem successful_retraction_installs {config : Configuration}
    (journal : Journal wordDomain config.rules) (steps : Nat) :
    (finishRetract journal steps (.ok ())).committed = taken journal steps := rfl

theorem failed_retraction_preserves {config : Configuration}
    (journal : Journal wordDomain config.rules) (steps : Nat) (error : String) :
    (finishRetract journal steps (.error error)).committed = journal := rfl

theorem retract_preserves_committed {config : Configuration}
    (journal : Journal wordDomain config.rules) (steps : Nat) :
    (retract journal steps).committed = journal := by
  unfold retract
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem committed_wellFormed {config : Configuration} (state : State config) :
    state.committed.state.WellFormed := state.committed.wellFormed

theorem handleAction_preserves_committed {config : Configuration}
    (journal : Journal wordDomain config.rules) (action : Action) :
    (handleAction journal action).committed = journal := by
  cases action with
  | enter commands override imply => rfl
  | undo steps => exact retract_preserves_committed journal steps
  | attempt commands imply => rfl
  | options => rfl
  | judge => simp only [handleAction]; cases journal.state.judgment <;> rfl
  | «export» => rfl
  | status => rfl
  | audit => rfl
  | quit => rfl
  | note message => rfl
  | invalid message => rfl

/-- Every response to every exposed query leaves the acknowledged journal as it was, adds
recorded steps to it, or takes recorded steps back. -/
theorem machineStep_safe (config : Configuration) (state : State config) :
    match machineStep config state with
    | .inl _ => True
    | .inr ⟨_, next⟩ =>
      ∀ response, state.committed.Revises (next response).committed := by
  cases state with
  | done result => trivial
  | ready journal =>
    intro response
    cases response with
    | error error => exact .refl
    | ok action =>
      change journal.Revises (handleAction journal action).committed
      rw [handleAction_preserves_committed]
      exact .refl
  | stamp journal commands override imply =>
    intro response
    cases response with
    | error error => exact .refl
    | ok now =>
      change journal.Revises (prepare journal now commands override imply).committed
      rw [prepare_preserves_committed]
      exact .refl
  | persist journal entered =>
    intro response
    cases response with
    | error error => exact .refl
    | ok response => cases response; exact entered.grows.revises
  | retract journal steps =>
    intro response
    cases response with
    | error error => exact .refl
    | ok response => cases response; exact Journal.revises_undo stepText steps journal
  | attempt journal commands imply =>
    intro response
    cases response <;> exact .refl
  | survey journal =>
    intro response
    cases response <;> exact .refl
  | judge journal request =>
    intro response
    cases response with
    | error error => exact .refl
    | ok answer =>
      cases answer with
      | none => exact .refl
      | some reply => exact .refl
  | publish journal exitAfter =>
    intro response
    cases response with
    | error error => exact .refl
    | ok response => cases response; exact .refl
  | notice journal message exitCode =>
    intro response
    cases response with
    | error error => exact .refl
    | ok response => cases response; cases exitCode <;> exact .refl

/-- No response to any exposed query loses an input. The acknowledged journal holds every
input that it held before, in its history or among the steps that were taken back. -/
theorem machineStep_keeps (config : Configuration) (state : State config) :
    match machineStep config state with
    | .inl _ => True
    | .inr ⟨_, next⟩ =>
      ∀ response, state.committed.entered.Subperm (next response).committed.entered := by
  have safe := machineStep_safe config state
  generalize machineStep config state = result at safe ⊢
  rcases result with exit | ⟨effect, next⟩
  · trivial
  · exact fun response => (safe response).entered

/-- Publication positions carry their own exact payload guarantee, for any backend whatsoever. -/
theorem publish_payload {config : Configuration} (journal : Journal wordDomain config.rules)
    (payload : Artifacts config.metadata journal) :
    payload.markdown = renderMarkdown config.metadata journal ∧
      payload.json = renderJson config.metadata journal := payload.faithful

end Parliament.App
