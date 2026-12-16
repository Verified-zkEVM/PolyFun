/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Cursor

/-!
# Typed contexts and occurrence splitting for free polynomial programs

An occurrence context `PFunctor.FreeM.Cursor.Occurrence target program n` is a prefix of a run
of `program` that stops immediately before occurrence `n` of the operation `target`, its `n`-th
call counting from `0`. It keeps the answers of the prefix and the continuation at the call, so
it can complete the call with any answer. Occurrence contexts are the basis of forking: running
the program to the call once and completing it twice gives two runs that share the prefix.

`PFunctor.FreeM.Cursor.splitAt` runs a program until immediately before the selected occurrence
and returns its context, or the complete path when the run makes at most `n` calls to `target`.
It does not interpret the operations.

`PFunctor.FreeM.Cursor.Occurrence.complete` issues the call and runs the rest of the program.
`PFunctor.FreeM.Cursor.Occurrence.completeWith` runs the rest at a supplied answer without
issuing the call (`PFunctor.FreeM.Cursor.Occurrence.complete_eq_liftBind`).
`PFunctor.FreeM.Cursor.forkAtWith` runs the prefix once and completes the occurrence at two
supplied answers. The two suffixes still perform their own effects: neither is rolled back or
isolated.

## Main definitions

* `PFunctor.FreeM.Cursor.Occurrence`: the context of occurrence `n` of `target`.
* `PFunctor.FreeM.Cursor.Occurrence.Completion`: an answer at the call and a path through the
  rest of the program, with `PFunctor.FreeM.Cursor.Occurrence.Completion.path` the full path.
* `PFunctor.FreeM.Cursor.Occurrence.complete`,
  `PFunctor.FreeM.Cursor.Occurrence.completeWith`: complete the occurrence by a call, or at a
  supplied answer.
* `PFunctor.FreeM.Cursor.ForkView`: one occurrence context with two completions.
* `PFunctor.FreeM.Cursor.Split`: the result of running to an occurrence, either the context
  (`found`) or a complete path without it (`missing`).
* `PFunctor.FreeM.Cursor.splitAt`, `PFunctor.FreeM.Cursor.splitAtValid`: run to an occurrence,
  without and with a proof that a `missing` result is correct.
* `PFunctor.FreeM.Cursor.forkAt`: run to an occurrence and complete it twice.
* `PFunctor.FreeM.Cursor.forkAtWith`: run to an occurrence and complete it at two supplied
  answers.

## Main statements

* `PFunctor.FreeM.Cursor.splitAt_bind_complete`: splitting at an occurrence and completing the
  result is the same program as `PFunctor.FreeM.withPath program`, which runs `program` and
  returns its path.
* `PFunctor.FreeM.Cursor.Split.completeFork_found`: forking a found occurrence is two separate
  runs of its completion.
* `PFunctor.FreeM.Cursor.Occurrence.getAt?_trace_completion_path`: the trace of a completed path
  records the completion's answer at the occurrence.
-/

@[expose] public section

open scoped PFunctor

universe uA uB v

namespace PFunctor.FreeM.Cursor

open PFunctor.TraceList

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-! ## Occurrence contexts and completions -/

/-- A typed prefix ending immediately before occurrence `n` of `target`. -/
inductive Occurrence (target : P.A) : (program : FreeM P α) → Nat → Type (max uA uB v)
  | here (resume : P.B target → FreeM P α) :
      Occurrence target (FreeM.liftBind target resume) 0
  | stepSame {next : P.B target → FreeM P α} {n : Nat}
      (answer : P.B target) (tail : Occurrence target (next answer) n) :
      Occurrence target (FreeM.liftBind target next) (n + 1)
  | stepOther {a : P.A} {next : P.B a → FreeM P α} {n : Nat}
      (hne : a ≠ target) (answer : P.B a) (tail : Occurrence target (next answer) n) :
      Occurrence target (FreeM.liftBind a next) n

namespace Occurrence

variable {target : P.A} {program : FreeM P α} {n : Nat}

/-- Continuation family exposed at the focused occurrence. -/
def resume : {program : FreeM P α} → {n : Nat} →
    Occurrence target program n → P.B target → FreeM P α
  | _, _, .here next => next
  | _, _, .stepSame _ tail => tail.resume
  | _, _, .stepOther _ _ tail => tail.resume

/-- The generic cursor underlying an occurrence context. Its residual is the
selected target node, before any answer at that node has been chosen. -/
def toSpine : {program : FreeM P α} → {n : Nat} → (occ : Occurrence target program n) →
    Cursor.Spine program (FreeM.liftBind target occ.resume)
  | _, _, .here next => .root (FreeM.liftBind target next)
  | _, _, .stepSame answer tail => .down answer tail.toSpine
  | _, _, .stepOther _ answer tail => .down answer tail.toSpine

/-- Forget occurrence counting while retaining its typed structural prefix. -/
@[implicit_reducible]
def toCursor (occ : Occurrence target program n) : Cursor program :=
  ⟨FreeM.liftBind target occ.resume, occ.toSpine⟩

@[simp] theorem residual_toCursor (occ : Occurrence target program n) :
    occ.toCursor.residual = FreeM.liftBind target occ.resume := rfl

/-- Erased events strictly before the focused occurrence. -/
def before (occ : Occurrence target program n) : PFunctor.TraceList P :=
  occ.toCursor.trace

/-- Plug an answer and residual suffix through an occurrence context. -/
def plug (occ : Occurrence target program n) (answer : P.B target)
    (suffix : Path (occ.resume answer)) : Path program :=
  occ.toCursor.plug
    (⟨answer, suffix⟩ : Path (FreeM.liftBind target occ.resume))

@[simp] theorem plug_here (next : P.B target → FreeM P α)
    (answer : P.B target) (suffix : Path (next answer)) :
    (Occurrence.here next).plug answer suffix = ⟨answer, suffix⟩ := rfl

@[simp] theorem plug_stepSame {next : P.B target → FreeM P α}
    (prefixAnswer : P.B target) (tail : Occurrence target (next prefixAnswer) n)
    (answer : P.B target) (suffix : Path (tail.resume answer)) :
    (Occurrence.stepSame prefixAnswer tail).plug answer suffix =
      ⟨prefixAnswer, tail.plug answer suffix⟩ := rfl

@[simp] theorem plug_stepOther {a : P.A} {next : P.B a → FreeM P α}
    (hne : a ≠ target) (prefixAnswer : P.B a)
    (tail : Occurrence target (next prefixAnswer) n)
    (answer : P.B target) (suffix : Path (tail.resume answer)) :
    (Occurrence.stepOther hne prefixAnswer tail).plug answer suffix =
      ⟨prefixAnswer, tail.plug answer suffix⟩ := rfl

@[simp] theorem occurrences_before [DecidableEq P.A] (occ : Occurrence target program n) :
    occurrences target occ.before = n := by
  induction occ with
  | here => rfl
  | stepSame answer tail ih =>
      change occurrences target
        (FreeMonoid.of (α := P.Idx) ⟨target, answer⟩ * tail.before) = _
      rw [occurrences_cons_self, ih]
  | stepOther hne answer tail ih =>
      change occurrences target
        (FreeMonoid.of (α := P.Idx) ⟨_, answer⟩ * tail.before) = _
      rwa [occurrences_cons_of_ne hne]

@[simp] theorem trace_plug (occ : Occurrence target program n)
    (answer : P.B target) (suffix : Path (occ.resume answer)) :
    Path.trace program (occ.plug answer suffix) = occ.before *
      (FreeMonoid.of (α := P.Idx) ⟨target, answer⟩ * Path.trace (occ.resume answer) suffix) := by
  change Path.trace program
      (occ.toCursor.plug
        (⟨answer, suffix⟩ : Path (FreeM.liftBind target occ.resume))) = _
  rw [Cursor.trace_plug]
  rfl

@[simp] theorem output_plug (occ : Occurrence target program n)
    (answer : P.B target) (suffix : Path (occ.resume answer)) :
    output program (occ.plug answer suffix) = output (occ.resume answer) suffix := by
  change output program
      (occ.toCursor.plug
        (⟨answer, suffix⟩ : Path (FreeM.liftBind target occ.resume))) = _
  rw [Cursor.output_plug]
  rfl

/-- An answer at the focused event and a path through the resulting residual. -/
structure Completion (occ : Occurrence target program n) where
  /-- Answer supplied at the focused occurrence. -/
  answer : P.B target
  /-- Path through the residual program selected by `answer`. -/
  suffix : Path (occ.resume answer)

/-- Full program path represented by an occurrence completion. -/
def Completion.path {occ : Occurrence target program n} (completion : Completion occ) :
    Path program := occ.plug completion.answer completion.suffix

@[simp] theorem Completion.path_mk (occ : Occurrence target program n)
    (answer : P.B target) (suffix : Path (occ.resume answer)) :
    Completion.path (occ := occ) ⟨answer, suffix⟩ = occ.plug answer suffix := rfl

/-- Looking up the focused occurrence on a completion's erased trace returns
the answer stored by that completion. -/
@[simp] theorem getAt?_trace_completion_path [DecidableEq P.A]
    (occ : Occurrence target program n) (completion : Completion occ) :
    PFunctor.TraceList.getAt? (Path.trace program completion.path) target n =
      some completion.answer := by
  rw [Completion.path, trace_plug]
  simpa only [occurrences_before] using
    (PFunctor.TraceList.getAt?_mul_self_occurrences
      occ.before (Path.trace (occ.resume completion.answer) completion.suffix)
        target completion.answer)

/-- Supply an explicit answer without issuing the focused query, then execute its residual.
Only the suffix performs effects; supplying an answer does not roll any effects back. -/
def completeWith (occ : Occurrence target program n) (answer : P.B target) :
    FreeM P (Completion occ) :=
  FreeM.map (fun suffix => Completion.mk answer suffix) (withPath (occ.resume answer))

/-- At the head occurrence, supplying an answer executes exactly the chosen suffix. -/
theorem completeWith_here (next : P.B target → FreeM P α) (answer : P.B target) :
    (Occurrence.here next).completeWith answer =
      FreeM.map (fun suffix => Completion.mk answer suffix) (withPath (next answer)) := rfl

/-- Execute the focused query and its residual, retaining the typed completion. -/
def complete (occ : Occurrence target program n) : FreeM P (Completion occ) :=
  FreeM.liftBind target fun answer =>
    FreeM.map (fun suffix => Completion.mk answer suffix) (withPath (occ.resume answer))

/-- Ordinary completion requests its answer before completing the selected suffix. -/
theorem complete_eq_liftBind (occ : Occurrence target program n) :
    occ.complete = FreeM.liftBind target occ.completeWith := rfl

/-- Execute an occurrence completion and plug it back into the original program. -/
def completePath (occ : Occurrence target program n) : FreeM P (Path program) :=
  FreeM.map Completion.path occ.complete

end Occurrence

/-- Two independent completions of one occurrence context. Retaining the
context makes the shared prefix intrinsic rather than a property reconstructed
from the two full paths. -/
structure ForkView (target : P.A) (program : FreeM P α) (n : Nat) where
  /-- Shared typed prefix ending at the selected occurrence. -/
  occurrence : Occurrence target program n
  /-- First completion of the occurrence. -/
  first : occurrence.Completion
  /-- Second completion of the same occurrence. -/
  second : occurrence.Completion

namespace ForkView

variable {target : P.A} {program : FreeM P α} {n : Nat}

/-- Full path selected by the first completion. -/
def firstPath (view : ForkView target program n) : Path program :=
  view.first.path

/-- Full path selected by the second completion. -/
def secondPath (view : ForkView target program n) : Path program :=
  view.second.path

/-- Answer at the focused occurrence in the first completion. -/
def firstAnswer (view : ForkView target program n) : P.B target :=
  view.first.answer

/-- Answer at the focused occurrence in the second completion. -/
def secondAnswer (view : ForkView target program n) : P.B target :=
  view.second.answer

@[simp] theorem firstPath_mk (occurrence : Occurrence target program n)
    (first second : occurrence.Completion) :
    firstPath ({ occurrence, first, second } : ForkView target program n) = first.path := rfl

@[simp] theorem secondPath_mk (occurrence : Occurrence target program n)
    (first second : occurrence.Completion) :
    secondPath ({ occurrence, first, second } : ForkView target program n) = second.path := rfl

@[simp] theorem firstAnswer_mk (occurrence : Occurrence target program n)
    (first second : occurrence.Completion) :
    firstAnswer ({ occurrence, first, second } : ForkView target program n) = first.answer := rfl

@[simp] theorem secondAnswer_mk (occurrence : Occurrence target program n)
    (first second : occurrence.Completion) :
    secondAnswer ({ occurrence, first, second } : ForkView target program n) = second.answer := rfl

/-- Extend both completions by one earlier occurrence of the target. -/
def prependSame {next : P.B target → FreeM P α} (answer : P.B target) {n : Nat}
    (view : ForkView target (next answer) n) :
    ForkView target (FreeM.liftBind target next) (n + 1) where
  occurrence := .stepSame answer view.occurrence
  first := ⟨view.first.answer, view.first.suffix⟩
  second := ⟨view.second.answer, view.second.suffix⟩

/-- Extend both completions by one earlier non-target event. -/
def prependOther {a : P.A} {next : P.B a → FreeM P α} (_hne : a ≠ target)
    (answer : P.B a) {n : Nat} (view : ForkView target (next answer) n) :
    ForkView target (FreeM.liftBind a next) n where
  occurrence := .stepOther _hne answer view.occurrence
  first := ⟨view.first.answer, view.first.suffix⟩
  second := ⟨view.second.answer, view.second.suffix⟩

end ForkView

/-! ## Splitting execution at an occurrence -/

/-- Result of stopping an execution immediately before a selected occurrence. -/
inductive Split (target : P.A) (program : FreeM P α) (n : Nat) : Type (max uA uB v)
  | missing (path : Path program)
  | found (occurrence : Occurrence target program n)

namespace Split

variable {target : P.A} {program : FreeM P α} {n : Nat}

/-- Structural invariant of a split result. A missing occurrence can only be
returned after executing a path containing at most `n` target events. -/
def Valid [DecidableEq P.A] (result : Split target program n) : Prop :=
  match result with
  | .missing path => occurrences target (Path.trace program path) ≤ n
  | .found _ => True

/-- Resume a split result to a complete path. -/
def complete : Split target program n → FreeM P (Path program)
  | .missing path => pure path
  | .found occurrence => occurrence.completePath

@[simp] theorem complete_missing (path : Path program) :
    complete (.missing path : Split target program n) = pure path := rfl

@[simp] theorem complete_found (occurrence : Occurrence target program n) :
    complete (.found occurrence) = occurrence.completePath := rfl

/-- Complete a found occurrence twice in sequence and return both completions.
A `missing` split returns `pure none`. -/
def completeFork : Split target program n →
    FreeM P (Option (ForkView target program n))
  | .missing _ => pure none
  | .found occurrence =>
      FreeM.liftBind target fun firstAnswer =>
        FreeM.bind (withPath (occurrence.resume firstAnswer)) fun firstSuffix =>
          FreeM.liftBind target fun secondAnswer =>
            FreeM.map (fun secondSuffix => some {
              occurrence := occurrence
              first := ⟨firstAnswer, firstSuffix⟩
              second := ⟨secondAnswer, secondSuffix⟩ })
              (withPath (occurrence.resume secondAnswer))

@[simp] theorem completeFork_missing (path : Path program) :
    completeFork (.missing path : Split target program n) = pure none := rfl

/-- On a found occurrence, `completeFork` is two independent executions of
the occurrence completion program. -/
theorem completeFork_found (occurrence : Occurrence target program n) :
    completeFork (.found occurrence) =
      FreeM.bind occurrence.complete fun first : occurrence.Completion =>
        FreeM.map (fun second : occurrence.Completion => some {
          occurrence := occurrence
          first := first
          second := second }) occurrence.complete := by
  unfold completeFork Occurrence.complete
  simp only [FreeM.bind, FreeM.map]
  apply congrArg (FreeM.liftBind target)
  funext firstAnswer
  conv_rhs => rw [← FreeM.bind_pure_comp, FreeM.bind_assoc]
  apply congrArg (FreeM.bind (withPath (occurrence.resume firstAnswer)))
  funext firstSuffix
  apply congrArg (FreeM.liftBind target)
  funext secondAnswer
  rw [← FreeM.comp_map]
  rfl

/-- Observing a found fork is the corresponding observation of its two
independent occurrence completions. -/
theorem map_completeFork_found (occurrence : Occurrence target program n)
    {β : Type*} (observe : ForkView target program n → β) :
    FreeM.map (Option.map observe) (completeFork (.found occurrence)) =
      FreeM.bind occurrence.complete fun first : occurrence.Completion =>
        FreeM.map (fun second : occurrence.Completion => some (observe {
          occurrence := occurrence
          first := first
          second := second })) occurrence.complete := by
  rw [completeFork_found]
  rw [map_bind]
  apply congrArg (FreeM.bind occurrence.complete)
  funext first
  rw [← FreeM.comp_map]
  rfl

/-- Extend a split result by one earlier occurrence of the target. -/
def prependSame {next : P.B target → FreeM P α} (answer : P.B target) {n : Nat} :
    Split target (next answer) n → Split target (FreeM.liftBind target next) (n + 1)
  | .missing path => .missing ⟨answer, path⟩
  | .found occurrence => .found (.stepSame answer occurrence)

/-- Extend a split result by one earlier non-target event. -/
def prependOther {a : P.A} {next : P.B a → FreeM P α} (hne : a ≠ target)
    (answer : P.B a) {n : Nat} :
    Split target (next answer) n → Split target (FreeM.liftBind a next) n
  | .missing path => .missing ⟨answer, path⟩
  | .found occurrence => .found (.stepOther hne answer occurrence)

theorem valid_prependSame [DecidableEq P.A] {next : P.B target → FreeM P α}
    (answer : P.B target) {n : Nat} (result : Split target (next answer) n)
    (hresult : result.Valid) : (prependSame answer result).Valid := by
  cases result with
  | missing path =>
      change occurrences target
        (FreeMonoid.of (α := P.Idx) ⟨target, answer⟩ * Path.trace (next answer) path) ≤ n + 1
      rw [occurrences_cons_self]
      exact Nat.succ_le_succ hresult
  | found occurrence => trivial

theorem valid_prependOther [DecidableEq P.A] {a : P.A} {next : P.B a → FreeM P α}
    (hne : a ≠ target) (answer : P.B a) {n : Nat}
    (result : Split target (next answer) n) (hresult : result.Valid) :
    (prependOther hne answer result).Valid := by
  cases result with
  | missing path =>
      change occurrences target (Path.trace (next answer) path) ≤ n at hresult
      change occurrences target
        (FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * Path.trace (next answer) path) ≤ n
      rwa [occurrences_cons_of_ne hne]
  | found occurrence => trivial

theorem completeFork_prependSame {next : P.B target → FreeM P α} (answer : P.B target) {n : Nat}
    (result : Split target (next answer) n) :
    completeFork (prependSame answer result) =
      FreeM.map (Option.map (ForkView.prependSame answer)) (completeFork result) := by
  cases result with
  | missing => rfl
  | found occurrence =>
      simp only [prependSame, completeFork]
      simp only [Occurrence.resume, FreeM.map]
      apply congrArg (FreeM.liftBind target)
      funext firstAnswer
      rw [map_bind]
      apply congrArg (FreeM.bind (withPath (occurrence.resume firstAnswer)))
      funext firstSuffix
      apply congrArg (FreeM.liftBind target)
      funext secondAnswer
      rw [← FreeM.comp_map]
      apply congrArg (fun f => FreeM.map f (withPath (occurrence.resume secondAnswer)))
      funext secondSuffix
      rfl

theorem completeFork_prependOther {a : P.A} {next : P.B a → FreeM P α} (hne : a ≠ target)
    (answer : P.B a) {n : Nat} (result : Split target (next answer) n) :
    completeFork (prependOther hne answer result) =
      FreeM.map (Option.map (ForkView.prependOther hne answer)) (completeFork result) := by
  cases result with
  | missing => rfl
  | found occurrence =>
      simp only [prependOther, completeFork]
      simp only [Occurrence.resume, FreeM.map]
      apply congrArg (FreeM.liftBind target)
      funext firstAnswer
      rw [map_bind]
      apply congrArg (FreeM.bind (withPath (occurrence.resume firstAnswer)))
      funext firstSuffix
      apply congrArg (FreeM.liftBind target)
      funext secondAnswer
      rw [← FreeM.comp_map]
      apply congrArg (fun f => FreeM.map f (withPath (occurrence.resume secondAnswer)))
      funext secondSuffix
      rfl

theorem complete_prependSame {next : P.B target → FreeM P α} (answer : P.B target)
    {n : Nat} (result : Split target (next answer) n) :
    complete (prependSame answer result) =
      FreeM.map (fun path => (⟨answer, path⟩ : Path (FreeM.liftBind target next)))
        (complete result) := by
  cases result with
  | missing => rfl
  | found occurrence =>
      unfold complete Occurrence.completePath Occurrence.complete
      simp only [FreeM.map]
      apply congrArg (FreeM.liftBind target)
      funext focusedAnswer
      simp only [Occurrence.resume]
      rw [← FreeM.comp_map]
      conv_rhs => rw [← FreeM.comp_map, ← FreeM.comp_map]
      apply congrArg (fun f => FreeM.map f (withPath (occurrence.resume focusedAnswer)))
      funext suffix
      rfl

theorem complete_prependOther {a : P.A} {next : P.B a → FreeM P α}
    (hne : a ≠ target) (answer : P.B a) {n : Nat}
    (result : Split target (next answer) n) :
    complete (prependOther hne answer result) =
      FreeM.map (fun path => (⟨answer, path⟩ : Path (FreeM.liftBind a next)))
        (complete result) := by
  cases result with
  | missing => rfl
  | found occurrence =>
      unfold complete Occurrence.completePath Occurrence.complete
      simp only [FreeM.map]
      apply congrArg (FreeM.liftBind target)
      funext focusedAnswer
      simp only [Occurrence.resume]
      rw [← FreeM.comp_map]
      conv_rhs => rw [← FreeM.comp_map, ← FreeM.comp_map]
      apply congrArg (fun f => FreeM.map f (withPath (occurrence.resume focusedAnswer)))
      funext suffix
      rfl

end Split

/-! ## Executable splitting and prefix-first forking -/

/-- Execute a program only until immediately before occurrence `n` of `target`. -/
def splitAt [DecidableEq P.A] (target : P.A) :
    (program : FreeM P α) → (n : Nat) → FreeM P (Split target program n)
  | .pure value, _ => pure (.missing ⟨⟩)
  | .liftBind a next, n =>
      if h : a = target then
        match n with
        | 0 => by
            subst target
            exact pure (.found (.here next))
        | n + 1 => by
            subst target
            exact FreeM.liftBind a fun answer =>
              FreeM.map (Split.prependSame answer)
                (splitAt a (next answer) n)
      else
        FreeM.liftBind a fun answer =>
          FreeM.map (Split.prependOther h answer)
            (splitAt target (next answer) n)

/-- `splitAt` with a proof of `Split.Valid` attached to each result: a `missing` result comes
from a path with at most `n` calls to `target`. Proofs that need this fact use `splitAtValid`,
and `splitAt` returns the bare `Split` (`map_val_splitAtValid`). -/
def splitAtValid [DecidableEq P.A] (target : P.A) :
    (program : FreeM P α) → (n : Nat) →
      FreeM P {result : Split target program n // result.Valid}
  | .pure value, n => pure ⟨.missing ⟨⟩, Nat.zero_le n⟩
  | .liftBind a next, n =>
      if h : a = target then
        match n with
        | 0 => by
            subst target
            exact pure ⟨.found (.here next), trivial⟩
        | n + 1 => by
            subst target
            exact FreeM.liftBind a fun answer =>
              FreeM.map (fun result =>
                ⟨Split.prependSame answer result.val,
                  Split.valid_prependSame answer result.val result.property⟩)
                (splitAtValid a (next answer) n)
      else
        FreeM.liftBind a fun answer =>
          FreeM.map (fun result =>
            ⟨Split.prependOther h answer result.val,
              Split.valid_prependOther h answer result.val result.property⟩)
            (splitAtValid target (next answer) n)

@[simp] theorem splitAtValid_pure [DecidableEq P.A] (target : P.A) (value : α) (n : Nat) :
    splitAtValid target (pure value : FreeM P α) n =
      pure ⟨.missing ⟨⟩, Nat.zero_le n⟩ := rfl

theorem splitAtValid_liftBind_same_zero [DecidableEq P.A] (target : P.A)
    (next : P.B target → FreeM P α) :
    splitAtValid target (FreeM.liftBind target next) 0 =
      pure ⟨.found (.here next), trivial⟩ := by
  simp [splitAtValid]

theorem splitAtValid_liftBind_same_succ [DecidableEq P.A] (target : P.A)
    (next : P.B target → FreeM P α) (n : Nat) :
    splitAtValid target (FreeM.liftBind target next) (n + 1) =
      FreeM.liftBind target fun answer =>
        FreeM.map (fun result =>
          ⟨Split.prependSame answer result.val,
            Split.valid_prependSame answer result.val result.property⟩)
          (splitAtValid target (next answer) n) := by
  simp [splitAtValid]

theorem splitAtValid_liftBind_other [DecidableEq P.A] {target a : P.A}
    (hne : a ≠ target) (next : P.B a → FreeM P α) (n : Nat) :
    splitAtValid target (FreeM.liftBind a next) n =
      FreeM.liftBind a fun answer =>
        FreeM.map (fun result =>
          ⟨Split.prependOther hne answer result.val,
            Split.valid_prependOther hne answer result.val result.property⟩)
          (splitAtValid target (next answer) n) := by
  rw (occs := .pos [1]) [splitAtValid.eq_def]
  simp only [dite_eq_right hne]

@[simp] theorem splitAt_pure [DecidableEq P.A] (target : P.A) (value : α) (n : Nat) :
    splitAt target (pure value : FreeM P α) n = pure (.missing ⟨⟩) := rfl

/-- Splitting at an occurrence and completing the result recovers the original
path-producing execution exactly. -/
theorem splitAt_bind_complete [DecidableEq P.A] (target : P.A) : (program : FreeM P α) → (n : Nat) →
    FreeM.bind (splitAt target program n) Split.complete = withPath program := by
  intro program
  -- The structural recursor presents the constructor `liftBind`, which is what `splitAt`
  -- and `withPath` unfold on.
  induction program using FreeM.rec with
  | pure value =>
      intro n
      rfl
  | liftBind a next ih =>
      intro n
      by_cases h : a = target
      · subst target
        cases n with
        | zero =>
            simp only [splitAt, withPath]
            apply congrArg (FreeM.liftBind a)
            funext answer
            rw [← FreeM.comp_map]
            rfl
        | succ n =>
            simp only [splitAt, withPath]
            apply congrArg (FreeM.liftBind a)
            funext answer
            rw [show FreeM.bind (FreeM.map (Split.prependSame answer)
                (splitAt a (next answer) n)) Split.complete =
              FreeM.bind (splitAt a (next answer) n)
                (fun result => Split.complete (Split.prependSame answer result)) by
              rw [← FreeM.bind_pure_comp, FreeM.bind_assoc]
              rfl]
            simp_rw [Split.complete_prependSame]
            let addPrefix : Path (next answer) → Path (FreeM.liftBind a next) :=
              fun path => ⟨answer, path⟩
            change FreeM.bind (splitAt a (next answer) n)
                (fun result => FreeM.map addPrefix (Split.complete result)) =
              FreeM.map addPrefix (withPath (next answer))
            rw [← map_bind, ih answer n]
      · simp only [splitAt, dite_eq_right h, withPath]
        apply congrArg (FreeM.liftBind a)
        funext answer
        rw [show FreeM.bind (FreeM.map (Split.prependOther h answer)
              (splitAt target (next answer) n)) Split.complete =
            FreeM.bind (splitAt target (next answer) n)
              (fun result => Split.complete (Split.prependOther h answer result)) by
            rw [← FreeM.bind_pure_comp, FreeM.bind_assoc]
            rfl]
        simp_rw [Split.complete_prependOther]
        let addPrefix : Path (next answer) → Path (FreeM.liftBind a next) :=
          fun path => ⟨answer, path⟩
        change FreeM.bind (splitAt target (next answer) n)
            (fun result => FreeM.map addPrefix (Split.complete result)) =
          FreeM.map addPrefix (withPath (next answer))
        rw [← map_bind, ih answer n]

/-- Erasing validity certificates from `splitAtValid` recovers `splitAt`. -/
theorem map_val_splitAtValid [DecidableEq P.A] (target : P.A) : (program : FreeM P α) → (n : Nat) →
    FreeM.map Subtype.val (splitAtValid target program n) = splitAt target program n := by
  intro program
  induction program using FreeM.rec with
  | pure value =>
      intro n
      rfl
  | liftBind a next ih =>
      intro n
      by_cases h : a = target
      · subst target
        cases n with
        | zero =>
            rw [splitAtValid_liftBind_same_zero]
            simp [splitAt]
        | succ n =>
            rw [splitAtValid_liftBind_same_succ]
            simp only [splitAt, FreeM.map]
            apply congrArg (FreeM.liftBind a)
            funext answer
            rw [← FreeM.comp_map]
            change FreeM.map (Split.prependSame answer ∘ Subtype.val)
                (splitAtValid a (next answer) n) =
              FreeM.map (Split.prependSame answer) (splitAt a (next answer) n)
            rw [FreeM.comp_map, ih answer n]
      · rw [splitAtValid_liftBind_other h]
        simp only [splitAt, dite_eq_right h, FreeM.map]
        apply congrArg (FreeM.liftBind a)
        funext answer
        rw [← FreeM.comp_map]
        change FreeM.map (Split.prependOther h answer ∘ Subtype.val)
            (splitAtValid target (next answer) n) =
          FreeM.map (Split.prependOther h answer)
            (splitAt target (next answer) n)
        rw [FreeM.comp_map, ih answer n]

/-- Completing a certified split recovers the original path-producing
execution. This is the certified analogue of `splitAt_bind_complete`. -/
theorem splitAtValid_bind_complete [DecidableEq P.A] (target : P.A)
    (program : FreeM P α) (n : Nat) :
    FreeM.bind (splitAtValid target program n)
        (fun result => Split.complete result.val) = withPath program := by
  rw [← splitAt_bind_complete target program n,
    ← map_val_splitAtValid target program n]
  rw [← FreeM.bind_pure_comp, FreeM.bind_assoc]
  rfl

/-- Execute to occurrence `n`, retain its typed prefix, and complete the call twice in sequence.
Return `none` if the run reaches a leaf before the call. -/
def forkAt [DecidableEq P.A] (target : P.A) (program : FreeM P α) (n : Nat) :
    FreeM P (Option (ForkView target program n)) :=
  FreeM.bind (splitAt target program n) Split.completeFork

/-- Execute the prefix once, supply two explicit answers, and execute the two suffixes in
sequence. The program skips the selected call and returns `none` if it reaches a leaf before
the call. Suffix effects are neither isolated nor rolled back. Use a read-only interface if
speculative suffix effects must be avoided. -/
def forkAtWith [DecidableEq P.A] (target : P.A) (program : FreeM P α) (n : Nat)
    (firstAnswer secondAnswer : P.B target) : FreeM P (Option (ForkView target program n)) :=
  FreeM.bind (splitAt target program n) fun result => match result with
  | .missing _ => pure none
  | .found occurrence =>
    FreeM.bind (occurrence.completeWith firstAnswer) fun first =>
      FreeM.map (fun second => some ⟨occurrence, first, second⟩)
        (occurrence.completeWith secondAnswer)

@[simp] theorem forkAtWith_pure [DecidableEq P.A] (target : P.A) (value : α) (n : Nat)
    (first second : P.B target) :
    forkAtWith target (pure value : FreeM P α) n first second = pure none := rfl

/-- At the first matching query, explicit forking performs only the two selected suffixes. -/
theorem forkAtWith_liftBind_same_zero [DecidableEq P.A] (target : P.A)
    (next : P.B target → FreeM P α) (first second : P.B target) :
    forkAtWith target (FreeM.liftBind target next) 0 first second =
      FreeM.bind ((Occurrence.here next).completeWith first) (fun firstCompletion =>
        FreeM.map (fun secondCompletion => some
          (ForkView.mk (.here next) firstCompletion secondCompletion))
          ((Occurrence.here next).completeWith second)) := by
  simp [forkAtWith, splitAt]

/-- Certified splitting followed by two focused completions is exactly the
ordinary `forkAt` computation after forgetting the validity certificate. -/
theorem splitAtValid_bind_completeFork [DecidableEq P.A] (target : P.A)
    (program : FreeM P α) (n : Nat) :
    FreeM.bind (splitAtValid target program n)
        (fun result => Split.completeFork result.val) = forkAt target program n := by
  unfold forkAt
  rw [← map_val_splitAtValid target program n]
  rw [← FreeM.bind_pure_comp, FreeM.bind_assoc]
  rfl

@[simp] theorem forkAt_pure [DecidableEq P.A] (target : P.A) (value : α) (n : Nat) :
    forkAt target (pure value : FreeM P α) n = pure none := rfl

theorem forkAt_liftBind_same_zero [DecidableEq P.A] (target : P.A) (next : P.B target → FreeM P α) :
    forkAt target (FreeM.liftBind target next) 0 =
      Split.completeFork (.found (.here next)) := by
  simp [forkAt, splitAt]

theorem forkAt_liftBind_same_succ [DecidableEq P.A] (target : P.A)
    (next : P.B target → FreeM P α) (n : Nat) :
    forkAt target (FreeM.liftBind target next) (n + 1) =
      FreeM.liftBind target fun answer =>
        FreeM.map (Option.map (ForkView.prependSame answer))
          (forkAt target (next answer) n) := by
  unfold forkAt
  simp only [splitAt]
  apply congrArg (FreeM.liftBind target)
  funext answer
  rw [show FreeM.bind (FreeM.map (Split.prependSame answer)
        (splitAt target (next answer) n)) Split.completeFork =
      FreeM.bind (splitAt target (next answer) n)
        (fun result => Split.completeFork (Split.prependSame answer result)) by
      rw [← FreeM.bind_pure_comp, FreeM.bind_assoc]
      rfl]
  simp_rw [Split.completeFork_prependSame]
  rw [← map_bind]

theorem forkAt_liftBind_other [DecidableEq P.A] {target a : P.A}
    (hne : a ≠ target) (next : P.B a → FreeM P α) (n : Nat) :
    forkAt target (FreeM.liftBind a next) n =
      FreeM.liftBind a fun answer =>
        FreeM.map (Option.map (ForkView.prependOther hne answer))
          (forkAt target (next answer) n) := by
  unfold forkAt
  simp only [splitAt, dite_eq_right hne]
  apply congrArg (FreeM.liftBind a)
  funext answer
  rw [show FreeM.bind (FreeM.map (Split.prependOther hne answer)
        (splitAt target (next answer) n)) Split.completeFork =
      FreeM.bind (splitAt target (next answer) n)
        (fun result => Split.completeFork (Split.prependOther hne answer result)) by
      rw [← FreeM.bind_pure_comp, FreeM.bind_assoc]
      rfl]
  simp_rw [Split.completeFork_prependOther]
  rw [← map_bind]


end PFunctor.FreeM.Cursor
