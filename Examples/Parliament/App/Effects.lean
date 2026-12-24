/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Minutes.Render
public import PolyFun.PFunctor.Basic

/-! # The effects of the terminal application as a sum of three interfaces

The application asks three kinds of thing of its backend, and each kind is a polynomial
interface of its own.

* `ConsoleSig` asks the operator for an action or for a ruling, and tells the operator a message.
* `ClockSig` asks for the time.
* `StoreSig config` writes a journal and publishes minutes.

`Effects config` is their sum. A backend is a handler for each summand, joined with
`PFunctor.Handler.sum`, so a backend can replace one interface and keep the others. Every answer
is an `Except String`: a backend reports a failure as an answer.
-/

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

/-! ## The console -/

/-- What the application asks of the operator. -/
inductive Ask where
  /-- Ask for the next action, and show the state of the assembly. -/
  | read (state : AssemblyState wordDomain)
  /-- Ask for the answer to an outstanding judgment. -/
  | judge (request : JudgmentRequest wordDomain)
  /-- Tell the operator a message. -/
  | tell (message : String)

/-- The answer to each request of the console. Reading the answer to a judgment gives `none`
when the operator cancels. -/
def Ask.Answer : Ask → Type
  | .read _ => Except String Action
  | .judge request => Except String (Option (JudgmentReply request))
  | .tell _ => Except String Unit

/-- The operator's console as a polynomial interface. -/
def ConsoleSig : PFunctor where
  A := Ask
  B := Ask.Answer

/-! ## The clock -/

/-- The clock as a polynomial interface. It has one request, and the answer is the time. -/
def ClockSig : PFunctor where
  A := Unit
  B _ := Except String Instant

/-! ## The storage -/

/-- What the application asks of its storage. -/
inductive Write (config : Configuration) where
  /-- Replace the stored journal. -/
  | persist (journal : Journal wordDomain config.rules)
  /-- Publish the minutes of a journal. The payload carries the proof that it is their
  rendering. -/
  | publish (journal : Journal wordDomain config.rules)
      (payload : Artifacts config.metadata journal)

/-- The storage as a polynomial interface. Each request is answered with success or with the
failure. A failure is never a successful publication certificate. -/
def StoreSig (config : Configuration) : PFunctor where
  A := Write config
  B _ := Except String Unit

/-! ## Their sum -/

/-- The effects of the application: the sum of the console, the clock and the storage. The IO
executable and the deterministic tests share it. -/
abbrev Effects (config : Configuration) : PFunctor :=
  ConsoleSig + ClockSig + StoreSig config

namespace Effects

variable {config : Configuration}

/-- Ask the operator for the next action. -/
def read (state : AssemblyState wordDomain) : (Effects config).A :=
  Sum.inl (Sum.inl (Ask.read state))

/-- Ask the operator for the answer to a judgment. -/
def judge (request : JudgmentRequest wordDomain) : (Effects config).A :=
  Sum.inl (Sum.inl (Ask.judge request))

/-- Tell the operator a message. -/
def tell (message : String) : (Effects config).A :=
  Sum.inl (Sum.inl (Ask.tell message))

/-- Ask for the time. -/
def clock : (Effects config).A :=
  Sum.inl (Sum.inr ())

/-- Replace the stored journal. -/
def persist (journal : Journal wordDomain config.rules) : (Effects config).A :=
  Sum.inr (Write.persist journal)

/-- Publish the minutes of a journal. -/
def publish (journal : Journal wordDomain config.rules)
    (payload : Artifacts config.metadata journal) : (Effects config).A :=
  Sum.inr (Write.publish journal payload)

end Effects

end Parliament.App
