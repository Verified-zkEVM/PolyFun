/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.Interaction.Concurrent.Run
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Fairness of dynamic concurrent runs

Fairness says that a run of a process does not neglect a scheduling obligation forever. The file
states it for a ticketed process (`Interaction.Concurrent.ProcessOver.Ticketed`), where every
complete step path carries a ticket that names a scheduling obligation. A ticket is enabled at
time `n` when some complete path of the current step has that ticket, and it fires when the path
the run takes has it. Weak fairness for a ticket says: if the ticket is enabled at every time from
some point on, it fires infinitely often. Strong fairness says: if the ticket is enabled
infinitely often, it fires infinitely often.

Fairness is stated for tickets, not for frontier events, because the event type at one residual
state need not be comparable with the event type at a later state. A ticket names the same
obligation across time.

## Main definitions

* `Interaction.Concurrent.ProcessOver.Run.EventuallyAlways`,
  `Interaction.Concurrent.ProcessOver.Run.InfinitelyOften`: a property of time indices holds from
  some time on, or at arbitrarily late times.
* `Interaction.Concurrent.ProcessOver.Ticketed.enabledAt`,
  `Interaction.Concurrent.ProcessOver.Ticketed.firedAt`: a ticket is enabled, or fired, at a
  given time of a run.
* `Interaction.Concurrent.ProcessOver.Ticketed.WeakFairOn`,
  `Interaction.Concurrent.ProcessOver.Ticketed.StrongFairOn`: weak and strong fairness for one
  ticket.
* `Interaction.Concurrent.ProcessOver.Ticketed.WeakFair`,
  `Interaction.Concurrent.ProcessOver.Ticketed.StrongFair`: weak and strong fairness for every
  ticket.

## Main statements

* `Interaction.Concurrent.ProcessOver.Ticketed.fired_implies_enabled`: the ticket that fires at a
  time is enabled at that time.
* `Interaction.Concurrent.ProcessOver.Ticketed.weakFair_of_strongFair`: a strongly fair run is
  weakly fair.

## Implementation notes

`EventuallyAlways` and `InfinitelyOften` are Mathlib's filter quantifiers `∀ᶠ` and `∃ᶠ` at
`Filter.atTop`, which makes the `Filter` API available to fairness and liveness arguments. The
`_iff` lemmas for `enabledAt`, `firedAt` and the fairness predicates state their definitions for
modules that import this file with an ordinary import. The `Interaction.Concurrent.Process`
versions fix the node context to `Interaction.Concurrent.StepContext`.
-/

public section

universe u v w w₂ w₃

namespace Interaction
namespace Concurrent

namespace ProcessOver
namespace Run

/-! ## Temporal operators

The two persistence operators are Mathlib's filter quantifiers at
`Filter.atTop`: "from some time onward" is `∀ᶠ`, and "at arbitrarily late
times" is `∃ᶠ`. Defining them that way rather than by hand makes the whole
`Filter` API (monotonicity, closure under conjunction, the interaction of the
two quantifiers) available to fairness and liveness arguments. cslib's
`ωSequence` temporal layer uses the same encoding.
-/

/-- `Always P` means that the temporal property `P` holds at every time
index. -/
def Always (P : Nat → Prop) : Prop := ∀ n, P n

/-- `Eventually P` means that `P` holds at some time index. -/
def Eventually (P : Nat → Prop) : Prop := ∃ n, P n

/-- `EventuallyAlways P` means that from some time onward, `P` keeps holding
forever: `P` holds eventually with respect to `Filter.atTop`. -/
def EventuallyAlways (P : Nat → Prop) : Prop := ∀ᶠ n in Filter.atTop, P n

/-- `InfinitelyOften P` means that `P` holds at arbitrarily late time indices:
`P` holds frequently with respect to `Filter.atTop`. -/
def InfinitelyOften (P : Nat → Prop) : Prop := ∃ᶠ n in Filter.atTop, P n

/-- Characterize eventual persistence by a cutoff after which the property
holds at every later index. -/
theorem eventuallyAlways_iff {P : Nat → Prop} :
    EventuallyAlways P ↔ ∃ N, ∀ n, N ≤ n → P n :=
  Filter.eventually_atTop

/-- Characterize infinite recurrence by the existence of a witness at or
after every requested index. -/
theorem infinitelyOften_iff {P : Nat → Prop} :
    InfinitelyOften P ↔ ∀ N, ∃ n, N ≤ n ∧ P n :=
  Filter.frequently_atTop

/-- A property that eventually holds forever also holds infinitely often. -/
theorem infinitelyOften_of_eventuallyAlways {P : Nat → Prop} :
    EventuallyAlways P → InfinitelyOften P :=
  Filter.Eventually.frequently

theorem always_mono {P Q : Nat → Prop} (himp : ∀ n, P n → Q n) : Always P → Always Q :=
  fun hP n => himp n (hP n)

theorem eventually_mono {P Q : Nat → Prop} (himp : ∀ n, P n → Q n) : Eventually P → Eventually Q :=
  fun h => h.imp himp

theorem eventuallyAlways_mono {P Q : Nat → Prop} (himp : ∀ n, P n → Q n) :
    EventuallyAlways P → EventuallyAlways Q :=
  fun hP => hP.mono himp

theorem infinitelyOften_mono {P Q : Nat → Prop} (himp : ∀ n, P n → Q n) :
    InfinitelyOften P → InfinitelyOften Q :=
  fun hP => hP.mono himp

end Run

namespace Ticketed

/--
`enabledAt ticketed run ticket n` means that at time `n`, there exists some
complete path of the current process step whose stable ticket is
`ticket`.
-/
def enabledAt {Γ : Interaction.TypeTree.Node.Context.{w, w₂}} (ticketed : ProcessOver.Ticketed Γ)
    (run : ProcessOver.Run ticketed.toProcess) (ticket : ticketed.Ticket) (n : Nat) : Prop :=
  ∃ tr : (ticketed.toProcess.step (run.state n)).tree.Path,
    ticketed.ticket (run.state n) tr = ticket

/--
`firedAt ticketed run ticket n` means that the actual path chosen by the
run at time `n` has stable ticket `ticket`.
-/
def firedAt {Γ : Interaction.TypeTree.Node.Context.{w, w₂}} (ticketed : ProcessOver.Ticketed Γ)
    (run : ProcessOver.Run ticketed.toProcess) (ticket : ticketed.Ticket) (n : Nat) : Prop :=
  ticketed.ticket (run.state n) (run.path n) = ticket

/--
Weak fairness for one ticket:
if the ticket is continuously enabled from some point onward, then it fires
infinitely often.
-/
def WeakFairOn {Γ : Interaction.TypeTree.Node.Context.{w, w₂}} (ticketed : ProcessOver.Ticketed Γ)
    (run : ProcessOver.Run ticketed.toProcess) (ticket : ticketed.Ticket) : Prop :=
  ProcessOver.Run.EventuallyAlways (enabledAt ticketed run ticket) →
    ProcessOver.Run.InfinitelyOften (firedAt ticketed run ticket)

/--
Strong fairness for one ticket:
if the ticket is enabled infinitely often, then it is fired infinitely often.
-/
def StrongFairOn {Γ : Interaction.TypeTree.Node.Context.{w, w₂}} (ticketed : ProcessOver.Ticketed Γ)
    (run : ProcessOver.Run ticketed.toProcess) (ticket : ticketed.Ticket) : Prop :=
  ProcessOver.Run.InfinitelyOften (enabledAt ticketed run ticket) →
    ProcessOver.Run.InfinitelyOften (firedAt ticketed run ticket)

/-- A run is weakly fair when every ticket is weakly fair. -/
def WeakFair {Γ : Interaction.TypeTree.Node.Context.{w, w₂}} (ticketed : ProcessOver.Ticketed Γ)
    (run : ProcessOver.Run ticketed.toProcess) : Prop :=
  ∀ ticket, WeakFairOn ticketed run ticket

/-- A run is strongly fair when every ticket is strongly fair. -/
def StrongFair {Γ : Interaction.TypeTree.Node.Context.{w, w₂}} (ticketed : ProcessOver.Ticketed Γ)
    (run : ProcessOver.Run ticketed.toProcess) : Prop :=
  ∀ ticket, StrongFairOn ticketed run ticket

/-- Enabledness has a concrete complete-path witness at the selected time. -/
theorem enabledAt_iff {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (ticketed : ProcessOver.Ticketed Γ) (run : ProcessOver.Run ticketed.toProcess)
    (ticket : ticketed.Ticket) (n : Nat) :
    enabledAt ticketed run ticket n ↔
      ∃ path : (ticketed.toProcess.step (run.state n)).tree.Path,
        ticketed.ticket (run.state n) path = ticket := Iff.rfl

/-- Firing identifies the ticket on the path actually taken by the run. -/
theorem firedAt_iff {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (ticketed : ProcessOver.Ticketed Γ) (run : ProcessOver.Run ticketed.toProcess)
    (ticket : ticketed.Ticket) (n : Nat) :
    firedAt ticketed run ticket n ↔
      ticketed.ticket (run.state n) (run.path n) = ticket := Iff.rfl

/-- The persistence hypothesis and recurring-service conclusion of weak fairness. -/
theorem weakFairOn_iff {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (ticketed : ProcessOver.Ticketed Γ) (run : ProcessOver.Run ticketed.toProcess)
    (ticket : ticketed.Ticket) :
    WeakFairOn ticketed run ticket ↔
      (Run.EventuallyAlways (enabledAt ticketed run ticket) →
        Run.InfinitelyOften (firedAt ticketed run ticket)) := Iff.rfl

/-- The recurring-enablement hypothesis and recurring-service conclusion of strong fairness. -/
theorem strongFairOn_iff {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (ticketed : ProcessOver.Ticketed Γ) (run : ProcessOver.Run ticketed.toProcess)
    (ticket : ticketed.Ticket) :
    StrongFairOn ticketed run ticket ↔
      (Run.InfinitelyOften (enabledAt ticketed run ticket) →
        Run.InfinitelyOften (firedAt ticketed run ticket)) := Iff.rfl

/-- Weak fairness requires the contract for every stable ticket. -/
theorem weakFair_iff {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (ticketed : ProcessOver.Ticketed Γ) (run : ProcessOver.Run ticketed.toProcess) :
    WeakFair ticketed run ↔ ∀ ticket, WeakFairOn ticketed run ticket := Iff.rfl

/-- Strong fairness requires the contract for every stable ticket. -/
theorem strongFair_iff {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (ticketed : ProcessOver.Ticketed Γ) (run : ProcessOver.Run ticketed.toProcess) :
    StrongFair ticketed run ↔ ∀ ticket, StrongFairOn ticketed run ticket := Iff.rfl

/--
The actually fired ticket at time `n` is always enabled at time `n`.
-/
theorem fired_implies_enabled {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (ticketed : ProcessOver.Ticketed Γ) (run : ProcessOver.Run ticketed.toProcess)
    (ticket : ticketed.Ticket) (n : Nat) :
    firedAt ticketed run ticket n → enabledAt ticketed run ticket n :=
  fun hfired => ⟨run.path n, hfired⟩

/-- Strong fairness for one ticket implies weak fairness for that ticket. -/
theorem weakFairOn_of_strongFairOn {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (ticketed : ProcessOver.Ticketed Γ) (run : ProcessOver.Run ticketed.toProcess)
    (ticket : ticketed.Ticket) :
    StrongFairOn ticketed run ticket → WeakFairOn ticketed run ticket :=
  fun hStrong hEventually => hStrong (Run.infinitelyOften_of_eventuallyAlways hEventually)

/-- Strong fairness for every ticket implies weak fairness for every ticket. -/
theorem weakFair_of_strongFair {Γ : Interaction.TypeTree.Node.Context.{w, w₂}}
    (ticketed : ProcessOver.Ticketed Γ) (run : ProcessOver.Run ticketed.toProcess) :
    StrongFair ticketed run → WeakFair ticketed run :=
  fun hStrong ticket => weakFairOn_of_strongFairOn ticketed run ticket (hStrong ticket)

end Ticketed
end ProcessOver

namespace Process
namespace Run

/-- The closed-world specialization of `Always`. -/
abbrev Always := ProcessOver.Run.Always

/-- The closed-world specialization of `Eventually`. -/
abbrev Eventually := ProcessOver.Run.Eventually

/-- The closed-world specialization of `EventuallyAlways`. -/
abbrev EventuallyAlways := ProcessOver.Run.EventuallyAlways

/-- The closed-world specialization of `InfinitelyOften`. -/
abbrev InfinitelyOften := ProcessOver.Run.InfinitelyOften

theorem always_mono {P Q : Nat → Prop}
    (himp : ∀ n, P n → Q n) :
    Always P → Always Q :=
  ProcessOver.Run.always_mono himp

theorem eventually_mono {P Q : Nat → Prop}
    (himp : ∀ n, P n → Q n) :
    Eventually P → Eventually Q :=
  ProcessOver.Run.eventually_mono himp

theorem eventuallyAlways_mono {P Q : Nat → Prop}
    (himp : ∀ n, P n → Q n) :
    EventuallyAlways P → EventuallyAlways Q :=
  ProcessOver.Run.eventuallyAlways_mono himp

theorem infinitelyOften_mono {P Q : Nat → Prop}
    (himp : ∀ n, P n → Q n) :
    InfinitelyOften P → InfinitelyOften Q :=
  ProcessOver.Run.infinitelyOften_mono himp

end Run

namespace Ticketed

/-- The closed-world specialization of `enabledAt`. -/
abbrev enabledAt {Party : Type u} (ticketed : Process.Ticketed Party)
    (run : Process.Run ticketed.toProcess) (ticket : ticketed.Ticket) (n : Nat) : Prop :=
  ProcessOver.Ticketed.enabledAt ticketed run ticket n

/-- The closed-world specialization of `firedAt`. -/
abbrev firedAt {Party : Type u} (ticketed : Process.Ticketed Party)
    (run : Process.Run ticketed.toProcess) (ticket : ticketed.Ticket) (n : Nat) : Prop :=
  ProcessOver.Ticketed.firedAt ticketed run ticket n

/-- The closed-world specialization of weak fairness for one ticket. -/
abbrev WeakFairOn {Party : Type u} (ticketed : Process.Ticketed Party)
    (run : Process.Run ticketed.toProcess) (ticket : ticketed.Ticket) : Prop :=
  ProcessOver.Ticketed.WeakFairOn ticketed run ticket

/-- The closed-world specialization of strong fairness for one ticket. -/
abbrev StrongFairOn {Party : Type u} (ticketed : Process.Ticketed Party)
    (run : Process.Run ticketed.toProcess) (ticket : ticketed.Ticket) : Prop :=
  ProcessOver.Ticketed.StrongFairOn ticketed run ticket

/-- The closed-world specialization of weak fairness. -/
abbrev WeakFair {Party : Type u} (ticketed : Process.Ticketed Party)
    (run : Process.Run ticketed.toProcess) : Prop :=
  ProcessOver.Ticketed.WeakFair ticketed run

/-- The closed-world specialization of strong fairness. -/
abbrev StrongFair {Party : Type u} (ticketed : Process.Ticketed Party)
    (run : Process.Run ticketed.toProcess) : Prop :=
  ProcessOver.Ticketed.StrongFair ticketed run

theorem fired_implies_enabled {Party : Type u} (ticketed : Process.Ticketed Party)
    (run : Process.Run ticketed.toProcess) (ticket : ticketed.Ticket) (n : Nat) :
    firedAt ticketed run ticket n → enabledAt ticketed run ticket n :=
  ProcessOver.Ticketed.fired_implies_enabled ticketed run ticket n

/-- Strong fairness for one closed-process ticket implies weak fairness for it. -/
theorem weakFairOn_of_strongFairOn {Party : Type u} (ticketed : Process.Ticketed Party)
    (run : Process.Run ticketed.toProcess) (ticket : ticketed.Ticket) :
    StrongFairOn ticketed run ticket → WeakFairOn ticketed run ticket :=
  ProcessOver.Ticketed.weakFairOn_of_strongFairOn ticketed run ticket

/-- Strong fairness for a closed-process run implies weak fairness. -/
theorem weakFair_of_strongFair {Party : Type u} (ticketed : Process.Ticketed Party)
    (run : Process.Run ticketed.toProcess) :
    StrongFair ticketed run → WeakFair ticketed run :=
  ProcessOver.Ticketed.weakFair_of_strongFair ticketed run

end Ticketed
end Process

end Concurrent
end Interaction
