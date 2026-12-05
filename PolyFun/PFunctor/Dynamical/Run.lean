/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Safety

/-!
# Running dynamical systems

This file gives the run semantics of dynamical systems: finite and infinite orbits of a general
`p`-system, and the classical input-driven semantics of Moore machines. A Moore machine consumes
a sequence of inputs, threads the state through its transition function and observes an output
at each visited state (Niu–Spivak [NS24], §4.1). An orbit records how a state evolves when one
direction is chosen at each step. `PolyFun/PFunctor/Dynamical/Refinement.lean` translates runs
of an implementation into runs of a specification.

## Main definitions

* `PFunctor.DynSystem.Prefix`: a finite orbit with one chosen direction per step.
  `Prefix.last` gives the final state. `Prefix.append` joins a prefix to one from its final state.
* `PFunctor.DynSystem.ReachableIn`: `n`-step reachability, meaning some length-`n` finite orbit
  connects the two states. `ReachableIn.add` composes it and `ReachableIn.split` cuts it.
* `PFunctor.DynSystem.Run`: an infinite orbit, given by the state at each time, the direction
  chosen there and the proof that the states follow the transition. `Run.take` truncates it to
  a `Prefix`. `Run.eventsUpTo` and `Run.ticketsUpTo` read off events and tickets using the
  corresponding maps from `PolyFun/PFunctor/Dynamical/Safety.lean`.
* `PFunctor.DynSystem.Run.RelUpTo`: step-by-step matching of the first `n` steps of two runs
  by a `StepRel`.
* `PFunctor.DynSystem.Run.Rel`: step-by-step matching of two runs at every finite length.
* `PFunctor.MooreMachine.run`: the final state after folding `MooreMachine.transition` over a
  list of inputs.
* `PFunctor.MooreMachine.trace`: the list of outputs observed along the way. As in the classical
  Moore semantics, it has one more output than inputs and includes the initial output.
* `PFunctor.MooreMachine.outputOn`: the final output after consuming a word.
* `PFunctor.MooreMachine.stateStream`: the state at each time when the machine is driven by an
  infinite input stream.
* `PFunctor.DeterministicAutomaton.Accepts`: language membership for a Boolean automaton.
* `PFunctor.HaltingAutomaton.acceptsFrom`, `PFunctor.HaltingAutomaton.Accepts`: acceptance by a
  halting automaton, which reaches its first accept state exactly at the end of the word.
* `PFunctor.MooreMachine.streamRun`, `PFunctor.Closed.iterateRun`: the input-stream and
  closed-system orbits as generic `Run`s.

## Main statements

* `PFunctor.MooreMachine.state_eq_stateStream`: at each time, the state of a Moore run agrees
  with the stream driven by the run's initial state and directions.
* `PFunctor.Closed.state_eq_iterate`: at time `n`, the state of a closed run is the `n`-th
  iterate of its initial state.
* `PFunctor.MooreMachine.trace_memoryless`: a memoryless machine outputs its initial state and then
  the function's value at each input.
* `PFunctor.MooreMachine.accepts_toHalting_iff`: the halting automaton of a Moore machine accepts a
  word exactly when its run outputs `true` at the end of the word and `false` before.
* `PFunctor.DynSystem.reachableIn_ofGraph_one_iff`: one step of a graph system follows one edge.

## References

Niu–Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe u u₁ u₂ uA uB uA₂ uB₂ uO uI w

namespace PFunctor

namespace DynSystem

variable {S : Type u} {p : PFunctor.{uA, uB}} {q : PFunctor.{uA₂, uB₂}}

/-! ## Finite and infinite orbits -/

/-- A length-`n` finite orbit of a `p`-system from `st`: at each step, a chosen
direction at the exposed position, then a shorter orbit from the successor
state. Unlike a run to quiescence, a `Prefix` may stop at any state, making it
the finite-truncation object for infinite runs (see `Run.take`). -/
inductive Prefix (s : DynSystem S p) : S → ℕ → Sort _ where
  | /-- The empty orbit. -/
    nil {st : S} : Prefix s st 0
  | /-- Extend an orbit by one chosen direction at the current state. -/
    step {st : S} {n : ℕ} (d : p.B (s.expose st)) :
      Prefix s (s.update st d) n → Prefix s st n.succ

namespace Prefix

/-- The stable event labels attached to the steps of a finite orbit. -/
def events {s : DynSystem S p} {Event : Type w} (eventMap : s.EventMap Event) :
    {st : S} → {n : ℕ} → Prefix s st n → List Event
  | _, _, .nil => []
  | st, _, .step d tail => eventMap st d :: tail.events eventMap

/-- The stable tickets attached to the steps of a finite orbit. -/
def tickets {s : DynSystem S p} {Ticket : Type w} (ticketMap : s.TicketMap Ticket) :
    {st : S} → {n : ℕ} → Prefix s st n → List Ticket
  | _, _, .nil => []
  | st, _, .step d tail => ticketMap st d :: tail.tickets ticketMap

/-- The final state visited by a finite orbit. -/
def last {s : DynSystem S p} : {st : S} → {n : ℕ} → Prefix s st n → S
  | st, _, .nil => st
  | _, _, .step _ tail => tail.last

@[simp] theorem events_nil {s : DynSystem S p} {Event : Type w}
    (eventMap : s.EventMap Event) {st : S} :
    events eventMap (.nil : Prefix s st 0) = [] := rfl

@[simp] theorem tickets_nil {s : DynSystem S p} {Ticket : Type w}
    (ticketMap : s.TicketMap Ticket) {st : S} :
    tickets ticketMap (.nil : Prefix s st 0) = [] := rfl

@[simp] theorem events_step {s : DynSystem S p} {Event : Type w}
    (eventMap : s.EventMap Event) {st : S} {n : ℕ}
    (d : p.B (s.expose st)) (tail : Prefix s (s.update st d) n) :
    events eventMap (.step d tail) = eventMap st d :: tail.events eventMap := rfl

@[simp] theorem tickets_step {s : DynSystem S p} {Ticket : Type w}
    (ticketMap : s.TicketMap Ticket) {st : S} {n : ℕ}
    (d : p.B (s.expose st)) (tail : Prefix s (s.update st d) n) :
    tickets ticketMap (.step d tail) = ticketMap st d :: tail.tickets ticketMap := rfl

@[simp] theorem last_nil {s : DynSystem S p} {st : S} :
    (.nil : Prefix s st 0).last = st := rfl

@[simp] theorem last_step {s : DynSystem S p} {st : S} {n : ℕ}
    (d : p.B (s.expose st)) (tail : Prefix s (s.update st d) n) :
    (Prefix.step d tail).last = tail.last := rfl

/-- Join an orbit with an orbit starting at its last state. The second orbit's length comes
first, which is the order the recursion produces. -/
def append {s : DynSystem S p} : {st : S} → {m : ℕ} → (pre : Prefix s st m) → {n : ℕ} →
    Prefix s pre.last n → Prefix s st (n + m)
  | _, _, .nil, _, post => post
  | _, _, .step d tail, _, post => .step d (tail.append post)

@[simp] theorem nil_append {s : DynSystem S p} {st : S} {n : ℕ} (post : Prefix s st n) :
    (Prefix.nil (s := s) (st := st)).append post = post := rfl

@[simp] theorem step_append {s : DynSystem S p} {st : S} {m n : ℕ} (d : p.B (s.expose st))
    (tail : Prefix s (s.update st d) m) (post : Prefix s (Prefix.step d tail).last n) :
    (Prefix.step d tail).append post = .step d (tail.append post) := rfl

theorem last_append {s : DynSystem S p} {st : S} {m n : ℕ} (pre : Prefix s st m)
    (post : Prefix s pre.last n) : (pre.append post).last = post.last := by
  induction pre with
  | nil => rfl
  | step d tail ih => exact ih post

theorem events_append {s : DynSystem S p} {Event : Type w} (eventMap : s.EventMap Event)
    {st : S} {m n : ℕ} (pre : Prefix s st m) (post : Prefix s pre.last n) :
    (pre.append post).events eventMap = pre.events eventMap ++ post.events eventMap := by
  induction pre with
  | nil => rfl
  | step d tail ih => simpa using ih post

/-- An orbit's event trace has the orbit's length. -/
theorem length_events {s : DynSystem S p} {Event : Type w} (eventMap : s.EventMap Event)
    {st : S} {n : ℕ} (pre : Prefix s st n) : (pre.events eventMap).length = n := by
  induction pre with
  | nil => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

end Prefix

/-! ## Reachability -/

/-- `ReachableIn s n st st'`: the state `st'` is reachable from `st` in exactly
`n` steps of the system `s` under some choice of directions: some length-`n`
finite orbit from `st` ends at `st'`. -/
def ReachableIn (s : DynSystem S p) (n : ℕ) (st st' : S) : Prop :=
  ∃ pre : Prefix s st n, pre.last = st'

/-- Every state is reachable from itself in zero steps. -/
theorem ReachableIn.refl (s : DynSystem S p) (st : S) :
    s.ReachableIn 0 st st :=
  ⟨.nil, rfl⟩

/-- Reachability extends by one leading step along any direction at the
current state. -/
theorem ReachableIn.step {s : DynSystem S p} {n : ℕ} {st st' : S}
    (d : p.B (s.expose st)) (h : s.ReachableIn n (s.update st d) st') :
    s.ReachableIn (n + 1) st st' := by
  obtain ⟨pre, hpre⟩ := h
  exact ⟨.step d pre, hpre⟩

@[simp] theorem reachableIn_zero_iff {s : DynSystem S p} {st st' : S} :
    s.ReachableIn 0 st st' ↔ st' = st := by
  constructor
  · rintro ⟨pre, hpre⟩
    cases pre
    exact hpre.symm
  · rintro rfl
    exact .refl s _

/-- Reachability composes, with the second orbit's length first, as in `Prefix.append`. -/
theorem ReachableIn.add' {s : DynSystem S p} {m n : ℕ} {st mid st' : S}
    (first : s.ReachableIn m st mid) (second : s.ReachableIn n mid st') :
    s.ReachableIn (n + m) st st' := by
  obtain ⟨pre, rfl⟩ := first
  obtain ⟨post, rfl⟩ := second
  exact ⟨pre.append post, pre.last_append post⟩

/-- Reachability composes. -/
theorem ReachableIn.add {s : DynSystem S p} {m n : ℕ} {st mid st' : S}
    (first : s.ReachableIn m st mid) (second : s.ReachableIn n mid st') :
    s.ReachableIn (m + n) st st' :=
  Nat.add_comm n m ▸ first.add' second

/-- An orbit of length `n + m` splits after its first `m` steps. -/
theorem ReachableIn.split {s : DynSystem S p} : ∀ {m : ℕ} {st : S} {n : ℕ} {st' : S},
    s.ReachableIn (n + m) st st' → ∃ mid, s.ReachableIn m st mid ∧ s.ReachableIn n mid st'
  | 0, st, _, _, h => ⟨st, ReachableIn.refl s st, h⟩
  | m + 1, _, _, _, ⟨.step d tail, hlast⟩ =>
      let ⟨mid, hm, hn⟩ := ReachableIn.split (m := m) ⟨tail, hlast⟩
      ⟨mid, ReachableIn.step d hm, hn⟩

/-- An infinite orbit of a `p`-system: the state at each time, the direction
chosen there, and the proof that the state stream follows the transition
function. The run does not introduce an operational state space of its own; it
records how a state evolves when one direction is chosen at each time. -/
structure Run (s : DynSystem S p) where
  /-- The state at time `n`. -/
  state : ℕ → S
  /-- The direction chosen at the state visited at time `n`. -/
  dir : (n : ℕ) → p.B (s.expose (state n))
  /-- The state stream follows the transition function. -/
  next_state : ∀ n, state (n + 1) = s.update (state n) (dir n)

namespace Run

variable {s : DynSystem S p}

/-- The initial state of a run. -/
def initial (r : Run s) : S := r.state 0

/-- The first direction chosen by a run. -/
def head (r : Run s) : p.B (s.expose r.initial) := r.dir 0

/-- The tail of a run after its first step. -/
def tail (r : Run s) : Run s where
  state n := r.state n.succ
  dir n := r.dir n.succ
  next_state n := r.next_state n.succ

/-- The initial state of `r.tail` is the successor of `r.initial` along the
first chosen direction. -/
theorem tail_initial (r : Run s) : r.tail.initial = s.update r.initial r.head :=
  r.next_state 0

/-- The length-`n` finite orbit truncating an infinite run. -/
def take (r : Run s) : (n : ℕ) → Prefix s r.initial n
  | 0 => .nil
  | n + 1 => .step r.head (r.tail_initial ▸ r.tail.take n)

@[simp] theorem take_zero (r : Run s) : r.take 0 = Prefix.nil := rfl

@[simp] theorem take_succ (r : Run s) (n : ℕ) :
    r.take (n + 1) = Prefix.step r.head (r.tail_initial ▸ r.tail.take n) := rfl

/-- The stable event label attached to step `n` of a run. -/
def event {Event : Type w} (eventMap : s.EventMap Event) (r : Run s) (n : ℕ) : Event :=
  eventMap (r.state n) (r.dir n)

/-- The stable event labels attached to the first `n` steps of a run. -/
def eventsUpTo {Event : Type w} (eventMap : s.EventMap Event) (r : Run s) : ℕ → List Event
  | 0 => []
  | n + 1 => r.event eventMap 0 :: r.tail.eventsUpTo eventMap n

/-- The stable ticket attached to step `n` of a run. -/
def ticket {Ticket : Type w} (ticketMap : s.TicketMap Ticket) (r : Run s) (n : ℕ) : Ticket :=
  ticketMap (r.state n) (r.dir n)

/-- The stable tickets attached to the first `n` steps of a run. -/
def ticketsUpTo {Ticket : Type w} (ticketMap : s.TicketMap Ticket) (r : Run s) : ℕ → List Ticket
  | 0 => []
  | n + 1 => r.ticket ticketMap 0 :: r.tail.ticketsUpTo ticketMap n

@[simp] theorem eventsUpTo_zero {Event : Type w} (eventMap : s.EventMap Event) (r : Run s) :
    r.eventsUpTo eventMap 0 = [] := rfl

@[simp] theorem eventsUpTo_succ {Event : Type w} (eventMap : s.EventMap Event)
    (r : Run s) (n : ℕ) :
    r.eventsUpTo eventMap (n + 1) = r.event eventMap 0 :: r.tail.eventsUpTo eventMap n := rfl

@[simp] theorem ticketsUpTo_zero {Ticket : Type w} (ticketMap : s.TicketMap Ticket) (r : Run s) :
    r.ticketsUpTo ticketMap 0 = [] := rfl

@[simp] theorem ticketsUpTo_succ {Ticket : Type w} (ticketMap : s.TicketMap Ticket)
    (r : Run s) (n : ℕ) :
    r.ticketsUpTo ticketMap (n + 1) = r.ticket ticketMap 0 :: r.tail.ticketsUpTo ticketMap n := rfl

/-! ## Matching two runs step-by-step -/

variable {S₁ : Type u₁} {S₂ : Type u₂} {s₁ : DynSystem S₁ p} {s₂ : DynSystem S₂ q}

/-- `RelUpTo rel r₁ r₂ n` states that the first `n` steps of the runs `r₁` and
`r₂` match step-by-step according to `rel`. -/
def RelUpTo (rel : StepRel s₁ s₂) (r₁ : Run s₁) (r₂ : Run s₂) : ℕ → Prop
  | 0 => True
  | n + 1 => rel ⟨r₁.state 0, r₁.dir 0⟩ ⟨r₂.state 0, r₂.dir 0⟩ ∧
      RelUpTo rel r₁.tail r₂.tail n

/-- Every pair of runs matches for zero steps. -/
@[simp] theorem relUpTo_zero (rel : StepRel s₁ s₂) (r₁ : Run s₁) (r₂ : Run s₂) :
    RelUpTo rel r₁ r₂ 0 :=
  trivial

/-- Matching one more step consists of matching the heads and then matching
the tails for the remaining number of steps. -/
@[simp] theorem relUpTo_succ (rel : StepRel s₁ s₂) (r₁ : Run s₁) (r₂ : Run s₂)
    (n : ℕ) :
    RelUpTo rel r₁ r₂ (n + 1) ↔
      rel ⟨r₁.state 0, r₁.dir 0⟩ ⟨r₂.state 0, r₂.dir 0⟩ ∧
        RelUpTo rel r₁.tail r₂.tail n :=
  Iff.rfl

/-- `Rel rel r₁ r₂` states that every finite prefix of the runs `r₁` and `r₂`
matches according to `rel`. -/
def Rel (rel : StepRel s₁ s₂) (r₁ : Run s₁) (r₂ : Run s₂) : Prop :=
  ∀ n, RelUpTo rel r₁ r₂ n

/-- Pointwise step matching implies prefix matching of the first `n` steps. -/
theorem relUpTo_of_pointwise (rel : StepRel s₁ s₂) (r₁ : Run s₁) (r₂ : Run s₂)
    (hrel : ∀ n, rel ⟨r₁.state n, r₁.dir n⟩ ⟨r₂.state n, r₂.dir n⟩) :
    ∀ n, RelUpTo rel r₁ r₂ n := by
  intro n
  induction n generalizing r₁ r₂ with
  | zero => trivial
  | succ n ih => exact ⟨hrel 0, ih r₁.tail r₂.tail (fun k => hrel k.succ)⟩

/-- Prefix matching is equivalent to pointwise matching at every index in the
prefix. This is the elimination form of `RelUpTo`; unlike
`relUpTo_of_pointwise`, it requires no hypothesis about later steps. -/
theorem relUpTo_iff_pointwise (rel : StepRel s₁ s₂) (r₁ : Run s₁) (r₂ : Run s₂)
    (n : ℕ) :
    RelUpTo rel r₁ r₂ n ↔
      ∀ k, k < n → rel ⟨r₁.state k, r₁.dir k⟩ ⟨r₂.state k, r₂.dir k⟩ := by
  induction n generalizing r₁ r₂ with
  | zero => simp
  | succ n ih =>
      constructor
      · rintro ⟨hhead, htail⟩ k hk
        cases k with
        | zero => exact hhead
        | succ k =>
            exact (ih r₁.tail r₂.tail).mp htail k (Nat.lt_of_succ_lt_succ hk)
      · intro h
        exact ⟨h 0 (Nat.zero_lt_succ n),
          (ih r₁.tail r₂.tail).mpr fun k hk =>
            h k.succ (Nat.succ_lt_succ hk)⟩

/-- Pointwise step matching implies full run matching. -/
theorem rel_of_pointwise (rel : StepRel s₁ s₂) (r₁ : Run s₁) (r₂ : Run s₂)
    (hrel : ∀ n, rel ⟨r₁.state n, r₁.dir n⟩ ⟨r₂.state n, r₂.dir n⟩) : Rel rel r₁ r₂ :=
  relUpTo_of_pointwise rel r₁ r₂ hrel

/-- Full run matching is equivalent to matching the two concrete steps at
every time index. -/
theorem rel_iff_pointwise (rel : StepRel s₁ s₂) (r₁ : Run s₁) (r₂ : Run s₂) :
    Rel rel r₁ r₂ ↔
      ∀ n, rel ⟨r₁.state n, r₁.dir n⟩ ⟨r₂.state n, r₂.dir n⟩ := by
  constructor
  · intro h n
    exact (relUpTo_iff_pointwise rel r₁ r₂ (n + 1)).mp (h (n + 1)) n
      (Nat.lt_succ_self n)
  · exact rel_of_pointwise rel r₁ r₂

end Run

end DynSystem

namespace MooreMachine

variable {S : Type u} {O : Type uO} {I : Type uI}

/-- The state reached after consuming a list of inputs from `st`. -/
def run (m : MooreMachine S O I) (st : S) : List I → S := List.foldl m.transition st

/-- The list of outputs observed while consuming a word, including the initial
output. Its length is `inputs.length + 1`. -/
def trace (m : MooreMachine S O I) (st : S) : List I → List O
  | [] => [m.output st]
  | i :: is => m.output st :: m.trace (m.transition st i) is

/-- The final output after consuming a word from `st`. -/
def outputOn (m : MooreMachine S O I) (st : S) (is : List I) : O := m.output (m.run st is)

@[simp] theorem run_nil (m : MooreMachine S O I) (st : S) : m.run st [] = st := rfl

@[simp] theorem run_cons (m : MooreMachine S O I) (st : S) (i : I) (is : List I) :
    m.run st (i :: is) = m.run (m.transition st i) is := rfl

theorem run_append (m : MooreMachine S O I) (st : S) (is js : List I) :
    m.run st (is ++ js) = m.run (m.run st is) js := List.foldl_append

@[simp] theorem length_trace (m : MooreMachine S O I) (st : S) (is : List I) :
    (m.trace st is).length = is.length + 1 := by
  induction is generalizing st <;> simp [trace, *]

/-! ## Streams

The behavior of a Moore machine driven by an infinite stream of inputs
`ins : ℕ → I`: the state visited at each time, the output observed there, and the
identification with the finite `run` on every prefix. -/

/-- The state of the machine at time `n`, started from `st` and driven by the input
stream `ins`. -/
def stateStream (m : MooreMachine S O I) (st : S) (ins : ℕ → I) : ℕ → S
  | 0 => st
  | n + 1 => m.transition (m.stateStream st ins n) (ins n)

/-- The output observed at time `n` along the stream-driven run. -/
def outputStream (m : MooreMachine S O I) (st : S) (ins : ℕ → I) (n : ℕ) : O :=
  m.output (m.stateStream st ins n)

@[simp] theorem stateStream_zero (m : MooreMachine S O I) (st : S) (ins : ℕ → I) :
    m.stateStream st ins 0 = st := rfl

@[simp] theorem stateStream_succ (m : MooreMachine S O I) (st : S) (ins : ℕ → I) (n : ℕ) :
    m.stateStream st ins (n + 1) = m.transition (m.stateStream st ins n) (ins n) := rfl

/-- The stream-driven state at time `n` is the finite `run` on the first `n` inputs:
streams and finite runs agree on every prefix. -/
theorem stateStream_eq_run (m : MooreMachine S O I) (st : S) (ins : ℕ → I) (n : ℕ) :
    m.stateStream st ins n = m.run st ((List.range n).map ins) := by
  induction n <;> simp_all [List.range_succ, run_append]

/-! ### Memoryless machines -/

/-- Started at `o`, the memoryless machine of `f` outputs `o` and then `f` of each input in turn
(Niu–Spivak, Example 4.9 (p. 87)). -/
theorem trace_memoryless (f : I → O) (o : O) (is : List I) :
    (memoryless f).trace o is = o :: is.map f := by
  induction is generalizing o with
  | nil => rfl
  | cons i is ih => exact congrArg (o :: ·) (ih (f i))

/-- After a word ending in `i`, the memoryless machine of `f` is in the state `f i`, whatever the
earlier inputs and the initial state (Niu–Spivak, Example 4.9 (p. 87)). -/
theorem run_memoryless_append_singleton (f : I → O) (o : O) (is : List I) (i : I) :
    (memoryless f).run o (is ++ [i]) = f i := by
  rw [run_append]
  rfl

/-- Along an input stream, the memoryless machine of `f` outputs at time `n + 1` the value of `f`
at the input of time `n` (Niu–Spivak, Example 4.9 (p. 87)). -/
theorem outputStream_memoryless_succ (f : I → O) (o : O) (ins : ℕ → I) (n : ℕ) :
    (memoryless f).outputStream o ins (n + 1) = f (ins n) := rfl

end MooreMachine

namespace DeterministicAutomaton

variable {I : Type uI}

/-- Whether a Boolean deterministic automaton accepts a word: its final output is `true`. -/
def Accepts (a : DeterministicAutomaton Bool I) (w : List I) : Prop :=
  a.toMooreMachine.outputOn a.start w = true

/-- Acceptance is decidable: it compares the final output with `true`. -/
instance (a : DeterministicAutomaton Bool I) (w : List I) : Decidable (a.Accepts w) :=
  inferInstanceAs (Decidable (_ = true))

end DeterministicAutomaton

/-! ## Acceptance of halting automata -/

namespace HaltingAutomaton

variable {S : Type u} {A : Type uI}

/-- Whether a halting automaton accepts a word from the state `st`. The word is read letter by
letter through reject states, and an accept state is reached exactly at its end. A word that
reaches an accept state earlier is rejected, because the automaton halts there. -/
def acceptsFrom (h : HaltingAutomaton S A) : S → List A → Bool
  | st, [] => (h.expose st).isRight
  | st, a :: w => match h.out st with
    | ⟨Sum.inl _, k⟩ => h.acceptsFrom (k a) w
    | ⟨Sum.inr _, _⟩ => false

/-- A halting automaton started at `start` accepts the word `w` (Niu–Spivak, Example 4.21
(pp. 91–92)): the states visited along `w` reject before its end and accept at its end. -/
def Accepts (h : HaltingAutomaton S A) (start : S) (w : List A) : Prop :=
  h.acceptsFrom start w = true

/-- Acceptance is decidable: it compares `acceptsFrom` with `true`. -/
instance (h : HaltingAutomaton S A) (start : S) (w : List A) : Decidable (h.Accepts start w) :=
  inferInstanceAs (Decidable (_ = true))

end HaltingAutomaton

namespace MooreMachine

variable {S : Type u} {A : Type uI}

/-- On the empty word, the halting automaton of `m` accepts from `s` exactly when `s` has output
`true`. -/
theorem acceptsFrom_toHalting_nil (m : MooreMachine S Bool A) (s : S) :
    m.toHalting.acceptsFrom s [] = m.output s := by
  rw [HaltingAutomaton.acceptsFrom]
  dsimp only [toHalting, DynSystem.expose_mk']
  cases m.output s <;> rfl

/-- On a word `a :: w`, the halting automaton of `m` accepts from `s` exactly when `s` has output
`false` and it accepts `w` from the successor of `s` along `a`. -/
theorem acceptsFrom_toHalting_cons (m : MooreMachine S Bool A) (s : S) (a : A) (w : List A) :
    m.toHalting.acceptsFrom s (a :: w) =
      (!m.output s && m.toHalting.acceptsFrom (m.transition s a) w) := by
  rw [HaltingAutomaton.acceptsFrom]
  dsimp only [DynSystem.out, toHalting, DynSystem.expose_mk', DynSystem.update_mk']
  cases m.output s <;> rfl

/-- The halting automaton of `m` accepts `w` from `s` exactly when `w` ends at an output `true`
and every proper prefix of `w` ends at an output `false` (Niu–Spivak, Example 4.21 (pp. 91–92)):
the end of `w` is the first accept state of the run. -/
theorem accepts_toHalting_iff (m : MooreMachine S Bool A) (s : S) (w : List A) :
    m.toHalting.Accepts s w ↔
      m.outputOn s w = true ∧ ∀ k < w.length, m.outputOn s (w.take k) = false := by
  induction w generalizing s with
  | nil => simp [HaltingAutomaton.Accepts, acceptsFrom_toHalting_nil, outputOn]
  | cons a w ih =>
    have hacc : m.toHalting.Accepts s (a :: w) ↔
        m.output s = false ∧ m.toHalting.Accepts (m.transition s a) w := by
      unfold HaltingAutomaton.Accepts
      rw [acceptsFrom_toHalting_cons]
      cases m.output s <;> simp
    have hpre : (∀ k < (a :: w).length, m.outputOn s ((a :: w).take k) = false) ↔
        m.output s = false ∧ ∀ k < w.length, m.outputOn (m.transition s a) (w.take k) = false := by
      constructor
      · intro hk
        exact ⟨hk 0 (Nat.succ_pos _), fun k hk' => hk (k + 1) (Nat.succ_lt_succ hk')⟩
      · rintro ⟨h0, hk⟩ k hk'
        cases k with
        | zero => exact h0
        | succ k => exact hk k (Nat.lt_of_succ_lt_succ hk')
    rw [hacc, hpre, ih]
    exact and_left_comm

end MooreMachine

namespace DeterministicAutomaton

variable {I : Type uI}

/-- A Boolean deterministic automaton, read as a halting automaton from its start state, accepts
exactly the words that it accepts and none of whose proper prefixes it accepts (Niu–Spivak,
Example 4.21 (pp. 91–92)). -/
theorem accepts_toHalting_iff (a : DeterministicAutomaton.{u} Bool I) (w : List I) :
    a.toMooreMachine.toHalting.Accepts a.start w ↔
      a.Accepts w ∧ ∀ k < w.length, ¬ a.Accepts (w.take k) := by
  rw [MooreMachine.accepts_toHalting_iff]
  simp only [Accepts, Bool.not_eq_true]

end DeterministicAutomaton

/-! ## Graph systems -/

namespace DynSystem

variable {V : Type uA} {E : Type uB}

/-- In the system of a graph, a vertex `w` is reachable from `u` in one step exactly when some
edge has source `u` and target `w` (Niu–Spivak, Example 4.26 (p. 93)). -/
theorem reachableIn_ofGraph_one_iff (src tgt : E → V) (u w : V) :
    (ofGraph src tgt).ReachableIn 1 u w ↔ ∃ e, src e = u ∧ tgt e = w := by
  constructor
  · rintro ⟨pre, hlast⟩
    cases pre with
    | step d tail =>
      cases tail
      exact ⟨Subtype.val d, Subtype.property d, hlast⟩
  · rintro ⟨e, rfl, rfl⟩
    exact ReachableIn.step (⟨e, rfl⟩ : {e' : E // src e' = src e}) (ReachableIn.refl _ _)

end DynSystem

/-! ## Input streams and iterates as generic runs

The directions of a Moore machine are the constant input set, and an input stream is therefore
a choice of direction at each time. A closed system has trivial directions and exactly one run
from each state. The identifications below express the `stateStream` and `iterate` semantics
as generic `DynSystem.Run` orbits. -/

namespace MooreMachine

variable {S : Type u} {O : Type uO} {I : Type uI}

/-- The generic run of a Moore machine driven by an input stream: the states are
`stateStream` and the chosen directions are the inputs themselves. -/
def streamRun (m : MooreMachine S O I) (st : S) (ins : ℕ → I) : DynSystem.Run m :=
  ⟨m.stateStream st ins, ins, fun _ => rfl⟩

@[simp] theorem streamRun_state (m : MooreMachine S O I) (st : S) (ins : ℕ → I) :
    (m.streamRun st ins).state = m.stateStream st ins := rfl

@[simp] theorem streamRun_dir (m : MooreMachine S O I) (st : S) (ins : ℕ → I) :
    (m.streamRun st ins).dir = ins := rfl

/-- The state at time `n` of a generic Moore run equals the state at time `n` of
`MooreMachine.streamRun` with the same initial state and directions. Together with
`MooreMachine.streamRun_dir`, this shows that the entire run equals that `streamRun`. -/
theorem state_eq_stateStream (m : MooreMachine S O I) (run : DynSystem.Run m) (n : ℕ) :
    run.state n = m.stateStream run.initial run.dir n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run.next_state n, ih]; rfl

end MooreMachine

namespace Closed

variable {S : Type u}

/-- The unique generic run of a closed system from a state: its spine is the
`iterate` of states, and every direction is the trivial one. -/
def iterateRun (s : Closed S) (st : S) : DynSystem.Run s :=
  ⟨s.iterate st, fun _ => PUnit.unit, fun n => Function.iterate_succ_apply' s.step n st⟩

@[simp] theorem iterateRun_state (s : Closed S) (st : S) :
    (s.iterateRun st).state = s.iterate st := rfl

/-- Every generic run of a closed system is the `iterate` of its initial state.
Closed systems run autonomously, and their runs are therefore unique. -/
theorem state_eq_iterate (s : Closed S) (run : DynSystem.Run s) (n : ℕ) :
    run.state n = s.iterate run.initial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run.next_state n, ih]
    exact (Function.iterate_succ_apply' s.step n run.initial).symm

end Closed

end PFunctor
