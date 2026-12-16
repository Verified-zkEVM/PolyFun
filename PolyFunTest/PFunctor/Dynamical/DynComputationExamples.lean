/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.DynComputation
import Mathlib.Tactic.NormNum

/-! # Returning dynamical computation examples -/

@[expose] public section

open PFunctor

namespace PFunctor.DynSystem.DynComputation

/-!
## Immediate return

`ofFn` and the `Pure` instance give computations that return at once, even over the empty
interface. `simp` evaluates the first view and the denotation of `pure`, so these checks fail if
those simp lemmas lose their attribute.
-/

/-- Immediately returning computations exist even over the empty interface,
which has no point that could supply unreachable interaction data. -/
def emptyOfFn : DynComputation 0 Nat Nat := ofFn (· + 1)

/-- The `Pure` instance ignores the input and returns its constant value. -/
def emptyPure : DynComputation 0 Nat Nat := pure 5

example : emptyPure.view (emptyPure.init 4) = Sum.inl 5 := by simp [emptyPure]

example : emptyPure.denote 4 = Resumption.pure 5 := by simp [emptyPure]

/-- A computation that perpetually exposes the unique query of `y`. -/
def querying : DynComputation.{0} y.{0, 0} Unit Nat where
  State := Unit
  toDynSystem := (fun _ : Unit => Sum.inl PUnit.unit) ⇆ fun _ _ => ()
  init := id

/-! ## Canonical resumption realizations -/

/-- A resumption realization preserves both its state-level view and its
state-free denotation. -/
def realizedQuerying : DynComputation y Unit Nat :=
  ofResumption fun _ => querying.denote ()

example : realizedQuerying.view (realizedQuerying.init ()) =
    Resumption.dest (querying.denote ()) := by
  simp [realizedQuerying]

example : realizedQuerying.denote () = querying.denote () := by
  simp [realizedQuerying]

/-! ## Sequential composition -/

/-- Over the empty interface, two immediate computations compose without any
chosen query or extra transition. -/
def emptyDouble : DynComputation (0 : PFunctor.{0, 0}) Nat Nat := ofFn (· * 2)

example : (emptyOfFn.{0, 0}.seqComp emptyDouble).denote 4 = Resumption.pure 10 := by
  simp [emptyOfFn, emptyDouble]

/-!
## Variance and observational equivalence

`mapResult` and `dimap` evaluate by `simp` on a concrete machine, and `dimap id id` simplifies
away. These checks fail if `mapResult_view`, `dimap_denote` or `dimap_id` leave the simp set.
-/

-- Lean 4.33: the example unfolds these constants at implicit transparency
-- (`mapResult` carries the attribute at its definition site).
attribute [local implicit_reducible] emptyOfFn ofFn in
example : (emptyOfFn.mapResult (· % 2)).view (emptyOfFn.init 4) = Sum.inl 1 := by
  simp [emptyOfFn]

example : (emptyOfFn.dimap (· + 1) (· * 2)).denote 3 = Resumption.pure 10 := by
  simp [emptyOfFn]

example : emptyOfFn.dimap id id = emptyOfFn := by simp

/-! Lossy maps preserve equivalence but do not reflect it. These countermodels
pin the intended one-way API. -/

def boolResult (value : Bool) : DynComputation 0 Unit Bool :=
  ofFn fun _ => value

example : ¬ ObsEq (boolResult false) (boolResult true) := by
  intro h
  have hdenote := h ()
  have hdest := congrArg Resumption.dest hdenote
  simp [boolResult] at hdest

example : ObsEq
    ((boolResult false).mapResult (fun _ => ()))
    ((boolResult true).mapResult (fun _ => ())) := by
  intro input
  simp [boolResult]

/-- The outer interface can observe only the `false` source answer. -/
def lossySource : PFunctor.{0, 0} := Unit y^ Bool

def lossyLens : Lens lossySource y where
  toFunA _ := PUnit.unit
  toFunB _ _ := false

def sourceTree (trueResult : Nat) : Resumption lossySource Nat :=
  Resumption.query () fun answer => by
    change Bool at answer
    exact Resumption.pure (if answer then trueResult else 0)

def sourceMachine (trueResult : Nat) : DynComputation lossySource Unit Nat :=
  ofResumption fun _ => sourceTree trueResult

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the observation examples below unfold these constants there. -/
attribute [local implicit_reducible] lossySource lossyLens sourceTree sourceMachine

def observeTrueResult (tree : Resumption lossySource Nat) : Option Nat :=
  match Resumption.dest tree with
  | Sum.inl _ => none
  | Sum.inr ⟨_, next⟩ =>
      match Resumption.dest (next true) with
      | Sum.inl value => some value
      | Sum.inr _ => none

example : ¬ ObsEq (sourceMachine 1) (sourceMachine 2) := by
  intro h
  have hdenote := h ()
  have hobserved := congrArg observeTrueResult hdenote
  norm_num [sourceMachine, sourceTree, observeTrueResult, lossySource] at hobserved

example : ObsEq
    ((sourceMachine 1).wrap lossyLens)
    ((sourceMachine 2).wrap lossyLens) := by
  intro input
  cases input
  -- Lean 4.33: `DynComputation.wrap` is only `implicit_reducible`, so
  -- `wrap_denote` is passed to `simp` explicitly.
  simp [sourceMachine, sourceTree, lossyLens, lossySource,
    DynComputation.wrap_denote]

end PFunctor.DynSystem.DynComputation
