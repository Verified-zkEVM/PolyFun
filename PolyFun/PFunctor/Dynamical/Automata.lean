/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Run
public import Cslib.Computability.Automata.DA.Basic
public import Mathlib.Computability.DFA

/-!
# Moore machines as CSLib and Mathlib automata

A Moore machine `S y^ S ⇆ O y^ I` is a functional transition system together with an output map,
and a `DeterministicAutomaton` adds a start state. These machines are defined in
`PolyFun/PFunctor/Dynamical/Basic.lean`. This file connects their runs and accepted languages to
CSLib's `Cslib.FLTS`, `Cslib.Automata.DA`, and `Cslib.Automata.DA.FinAcc` and Mathlib's `DFA`.
The bridges keep the state and input universes independent of each other. The run bridges also
keep the output universe independent, while the acceptance bridges specialize to `Bool`.
The laws below let proofs rewrite PolyFun runs and acceptance in terms of these libraries'
operations and predicates.

## Main definitions

* `PFunctor.MooreMachine.toFLTS`: the CSLib functional transition system of a Moore machine.
* `PFunctor.DeterministicAutomaton.toDA`: the CSLib deterministic automaton, forgetting the
  output.
* `PFunctor.DeterministicAutomaton.toFinAcc`, `PFunctor.DeterministicAutomaton.toDFA`: for
  Boolean output, the CSLib automaton on finite words and the Mathlib `DFA`, whose accepting
  states are those with output `true`.

## Main statements

* `PFunctor.MooreMachine.run_eq_mtr`: `MooreMachine.run` is CSLib's multistep transition
  `Cslib.FLTS.mtr`.
* `PFunctor.DeterministicAutomaton.stateStream_eq_run_toDA`: at each time, the CSLib run and the
  stream-driven Moore run from the start state reach the same state.
* `PFunctor.DeterministicAutomaton.accepts_toFinAcc_iff`: the CSLib automaton accepts exactly
  the words that `DeterministicAutomaton.Accepts` accepts.
* `PFunctor.DeterministicAutomaton.mem_accepts_toDFA`: the Mathlib language consists of exactly
  those words.
-/

@[expose] public section

universe u uO uI

namespace PFunctor

namespace MooreMachine

variable {S : Type u} {O : Type uO} {I : Type uI}

/-- The functional transition system of a Moore machine: its transition function, forgetting
the output. -/
def toFLTS (m : MooreMachine S O I) : Cslib.FLTS S I := ⟨m.transition⟩

@[simp] theorem toFLTS_tr (m : MooreMachine S O I) : m.toFLTS.tr = m.transition := rfl

/-- The state reached on a word is CSLib's multistep transition. -/
theorem run_eq_mtr (m : MooreMachine S O I) (st : S) (is : List I) :
    m.run st is = m.toFLTS.mtr st is := rfl

end MooreMachine

namespace DeterministicAutomaton

variable {O : Type uO} {I : Type uI}

/-- The CSLib deterministic automaton of a `DeterministicAutomaton`, forgetting the output. -/
def toDA (a : DeterministicAutomaton.{u} O I) : Cslib.Automata.DA a.State I :=
  { a.toMooreMachine.toFLTS with start := a.start }

/-- The CSLib infinite run of `a.toDA` is the stream-driven state of the Moore machine. -/
theorem stateStream_eq_run_toDA (a : DeterministicAutomaton.{u} O I)
    (xs : Cslib.ωSequence I) (n : ℕ) :
    a.toMooreMachine.stateStream a.start xs n = a.toDA.run xs n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [MooreMachine.stateStream_succ, ih]; rfl

/-- The CSLib automaton on finite words of a Boolean `DeterministicAutomaton`: its accepting
states are those with output `true`. -/
def toFinAcc (a : DeterministicAutomaton.{u} Bool I) : Cslib.Automata.DA.FinAcc a.State I :=
  { a.toDA with accept := {s | a.output s = true} }

/-- `toFinAcc` accepts exactly the words that `a` accepts. -/
theorem accepts_toFinAcc_iff (a : DeterministicAutomaton.{u} Bool I) (w : List I) :
    Cslib.Automata.Acceptor.Accepts a.toFinAcc w ↔ a.Accepts w := Iff.rfl

/-- The Mathlib `DFA` of a Boolean `DeterministicAutomaton`: its accepting states are those with
output `true`. -/
def toDFA (a : DeterministicAutomaton.{u} Bool I) : DFA I a.State where
  step := a.transition
  start := a.start
  accept := {s | a.output s = true}

/-- Evaluating `toDFA` on a word is running the Moore machine from the start state. -/
theorem eval_toDFA (a : DeterministicAutomaton.{u} Bool I) (w : List I) :
    a.toDFA.eval w = a.toMooreMachine.run a.start w := rfl

/-- The language of `toDFA` consists of the words that `a` accepts. -/
theorem mem_accepts_toDFA (a : DeterministicAutomaton.{u} Bool I) (w : List I) :
    w ∈ a.toDFA.accepts ↔ a.Accepts w := Iff.rfl

end DeterministicAutomaton

end PFunctor
