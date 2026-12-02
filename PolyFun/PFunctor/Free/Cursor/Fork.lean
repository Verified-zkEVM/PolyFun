/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Cursor.Occurrence

/-!
# Forking free polynomial programs at typed occurrences

Forking a program at an occurrence runs the program once, stops at occurrence `n` of a
target operation `target` (its `n`-th call, counting from `0`), and completes that occurrence
twice: the two completions share the prefix before the call and may differ from the call on.
The result is a `PFunctor.FreeM.Cursor.ForkView`, defined with the occurrence contexts
`PFunctor.FreeM.Cursor.Occurrence` in `PolyFun/PFunctor/Free/Cursor/Occurrence.lean`. A proof
uses forking to compare two runs that agree up to one call, as in a rewinding argument.

This file forks after the run. It locates the occurrence on the path of a completed run and
completes the occurrence context a second time. The occurrence may be fixed in advance or
chosen from the output of the first run. Both kinds of selection use the same `Occurrence`
context, which does not depend on the path.

## Main definitions

* `PFunctor.FreeM.Cursor.Located`: a path split into the context of one occurrence and the
  completion that the path takes from it.
* `PFunctor.FreeM.Cursor.locateAt?`: locate occurrence `n` of `target` on a path, if the path has
  one.
* `PFunctor.FreeM.Cursor.Located.fork`: complete a located occurrence a second time.
* `PFunctor.FreeM.Cursor.locateAndForkAt`: run the program, locate a fixed occurrence on its path,
  and fork there.
* `PFunctor.FreeM.Cursor.locateAndForkBy`: the same with an occurrence selected from the output of
  the first run, and an observer that maps each fork to a fixed result type.
* `PFunctor.FreeM.Cursor.SelectedForkView`: a fork together with the label that selected it.

## Main statements

* `PFunctor.FreeM.Cursor.locateAt?_isSome_iff_lt_occurrences`: occurrence `n` can be located
  exactly when the path calls `target` more than `n` times.
* `PFunctor.FreeM.Cursor.forkAt_eq_locateAndForkAt`: forking before the run
  (`PFunctor.FreeM.Cursor.forkAt`) and after it give the same program.
* `PFunctor.FreeM.Cursor.map_locateAndForkAt`,
  `PFunctor.FreeM.Cursor.filterMapLocateAndForkAt_eq_bind_complete`,
  `PFunctor.FreeM.Cursor.filterMapLocateAndForkBy_eq_bind_complete`: unfold an observed fork into
  the first run followed by a second run of the occurrence completion.
-/

@[expose] public section

open scoped PFunctor

universe uA uB v

namespace PFunctor.FreeM.Cursor

open PFunctor.TraceList

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-! ## Locating an occurrence on an existing path -/

/-- A concrete path decomposed into a path-independent occurrence context and
the answer/suffix completing that context. -/
structure Located (target : P.A) (program : FreeM P α)
    (path : Path program) (n : Nat) where
  /-- Path-independent context of the selected occurrence. -/
  occurrence : Occurrence target program n
  /-- Answer and suffix by which the original path completes the occurrence. -/
  completion : occurrence.Completion
  /-- The stored completion reconstructs the original path. -/
  path_eq : completion.path = path

namespace Located

/-- Regard an occurrence completion as the corresponding located occurrence
on its full path. -/
def ofCompletion {target : P.A} {program : FreeM P α} {n : Nat}
    {occ : Occurrence target program n} (completion : occ.Completion) :
    Located target program completion.path n where
  occurrence := occ
  completion := completion
  path_eq := rfl

@[simp] theorem ofCompletion_occurrence {target : P.A} {program : FreeM P α} {n : Nat}
    {occ : Occurrence target program n} (completion : occ.Completion) :
    (ofCompletion completion).occurrence = occ := rfl

@[simp] theorem ofCompletion_completion {target : P.A} {program : FreeM P α} {n : Nat}
    {occ : Occurrence target program n} (completion : occ.Completion) :
    (ofCompletion completion).completion = completion := rfl

/-- Locate the root occurrence of a path. -/
def here {target : P.A}
    (next : P.B target → FreeM P α) (answer : P.B target)
    (suffix : Path (next answer)) :
    Located target (FreeM.liftBind target next) ⟨answer, suffix⟩ 0 where
  occurrence := .here next
  completion := ⟨answer, suffix⟩
  path_eq := rfl

/-- Extend a located path by one earlier occurrence of the target. -/
def prependSame {target : P.A}
    {next : P.B target → FreeM P α} (answer : P.B target)
    {suffix : Path (next answer)} {n : Nat}
    (located : Located target (next answer) suffix n) :
    Located target (FreeM.liftBind target next) ⟨answer, suffix⟩ (n + 1) where
  occurrence := .stepSame answer located.occurrence
  completion := ⟨located.completion.answer, located.completion.suffix⟩
  path_eq := by
    change (⟨answer, located.completion.path⟩ :
      Path (FreeM.liftBind target next)) = ⟨answer, suffix⟩
    rw [located.path_eq]

/-- Extend a located path by one earlier non-target event. -/
def prependOther {target a : P.A}
    {next : P.B a → FreeM P α} (hne : a ≠ target) (answer : P.B a)
    {suffix : Path (next answer)} {n : Nat}
    (located : Located target (next answer) suffix n) :
    Located target (FreeM.liftBind a next) ⟨answer, suffix⟩ n where
  occurrence := .stepOther hne answer located.occurrence
  completion := ⟨located.completion.answer, located.completion.suffix⟩
  path_eq := by
    change (⟨answer, located.completion.path⟩ :
      Path (FreeM.liftBind a next)) = ⟨answer, suffix⟩
    rw [located.path_eq]

end Located

/-! ## Path-first and dynamically selected forking -/

/-- Locate occurrence `n` on an existing path and return its typed context
decomposition. -/
def locateAt? [DecidableEq P.A] (target : P.A) :
    (program : FreeM P α) → (path : Path program) → (n : Nat) →
      Option (Located target program path n)
  | .pure _, _, _ => none
  | .liftBind a next, ⟨answer, suffix⟩, n =>
      if h : a = target then
        match n with
        | 0 => by
            subst target
            exact some (Located.here next answer suffix)
        | n + 1 => by
            subst target
            exact (locateAt? a (next answer) suffix n).map
              (Located.prependSame answer)
      else
        (locateAt? target (next answer) suffix n).map
          (Located.prependOther h answer)

@[simp] theorem locateAt?_pure [DecidableEq P.A] (target : P.A) (value : α)
    (path : Path (pure value : FreeM P α)) (n : Nat) :
    locateAt? target (pure value) path n = none := rfl

theorem locateAt?_liftBind_same_zero [DecidableEq P.A] (target : P.A)
    (next : P.B target → FreeM P α) (answer : P.B target)
    (suffix : Path (next answer)) :
    locateAt? target (FreeM.liftBind target next) ⟨answer, suffix⟩ 0 =
      some (Located.here next answer suffix) := by
  simp [locateAt?]

theorem locateAt?_liftBind_same_succ [DecidableEq P.A] (target : P.A)
    (next : P.B target → FreeM P α) (answer : P.B target)
    (suffix : Path (next answer)) (n : Nat) :
    locateAt? target (FreeM.liftBind target next) ⟨answer, suffix⟩ (n + 1) =
      (locateAt? target (next answer) suffix n).map
        (Located.prependSame answer) := by
  simp [locateAt?]

theorem locateAt?_liftBind_other [DecidableEq P.A] {target a : P.A}
    (hne : a ≠ target) (next : P.B a → FreeM P α) (answer : P.B a)
    (suffix : Path (next answer)) (n : Nat) :
    locateAt? target (FreeM.liftBind a next) ⟨answer, suffix⟩ n =
      (locateAt? target (next answer) suffix n).map
        (Located.prependOther hne answer) := by
  simp [locateAt?, hne]

/-- Locating the selected ordinal on a completed occurrence recovers that
occurrence and completion. -/
theorem locateAt?_completion_path [DecidableEq P.A]
    {target : P.A} {program : FreeM P α} {n : Nat}
    (occ : Occurrence target program n) (completion : occ.Completion) :
    locateAt? target program completion.path n =
      some (Located.ofCompletion completion) := by
  induction occ with
  | here next =>
      rcases completion with ⟨answer, suffix⟩
      change Path (next answer) at suffix
      change locateAt? target (FreeM.liftBind target next)
          ⟨answer, suffix⟩ 0 = _
      rw [locateAt?_liftBind_same_zero]
      rfl
  | stepSame prefixAnswer tail ih =>
      rcases completion with ⟨answer, suffix⟩
      change Path (tail.resume answer) at suffix
      simp only [Occurrence.Completion.path, Occurrence.plug_stepSame]
      rw [locateAt?_liftBind_same_succ]
      have htail := ih (⟨answer, suffix⟩ : tail.Completion)
      simp only [Occurrence.Completion.path] at htail
      rw [htail]
      rfl
  | stepOther hne prefixAnswer tail ih =>
      rcases completion with ⟨answer, suffix⟩
      change Path (tail.resume answer) at suffix
      simp only [Occurrence.Completion.path, Occurrence.plug_stepOther]
      rw [locateAt?_liftBind_other hne]
      have htail := ih (⟨answer, suffix⟩ : tail.Completion)
      simp only [Occurrence.Completion.path] at htail
      rw [htail]
      rfl

/-- A context can be located exactly when the path contains the requested
target occurrence. -/
theorem locateAt?_isSome_iff_lt_occurrences [DecidableEq P.A] (target : P.A)
    (program : FreeM P α) (path : Path program) (n : Nat) :
    (locateAt? target program path n).isSome ↔
      n < occurrences target (Path.trace program path) := by
  -- The structural recursor presents the constructor `liftBind`, matching the
  -- constructor equations of `locateAt?` and `Path.trace`.
  induction program using FreeM.rec generalizing n with
  | pure value => simp
  | liftBind a next ih =>
      rcases path with ⟨answer, suffix⟩
      rw [Path.trace_liftBind]
      by_cases h : a = target
      · subst a
        rw [occurrences_cons_self]
        cases n with
        | zero =>
            rw [locateAt?_liftBind_same_zero]
            change (true = true) ↔ _
            simp
        | succ n =>
            rw [locateAt?_liftBind_same_succ, Option.isSome_map]
            simpa using ih answer suffix n
      · rw [locateAt?_liftBind_other h, Option.isSome_map, occurrences_cons_of_ne h]
        exact ih answer suffix n

namespace Located

/-- Independently complete the occurrence carried by a located first path. -/
def fork {target : P.A} {program : FreeM P α}
    {path : Path program} {n : Nat} (located : Located target program path n) :
    FreeM P (ForkView target program n) :=
  FreeM.liftBind target fun secondAnswer =>
    FreeM.map (fun secondSuffix => {
      occurrence := located.occurrence
      first := located.completion
      second := ⟨secondAnswer, secondSuffix⟩ })
      (withPath (located.occurrence.resume secondAnswer))

/-- A located fork is a generic completion of its occurrence, decorated
with the already observed first completion. -/
theorem fork_eq_map_complete {target : P.A}
    {program : FreeM P α} {path : Path program} {n : Nat}
    (located : Located target program path n) :
    located.fork =
      FreeM.map (fun second : located.occurrence.Completion => ({
        occurrence := located.occurrence
        first := located.completion
        second := second } : ForkView target program n))
        located.occurrence.complete := by
  unfold fork Occurrence.complete
  simp only [FreeM.map]
  apply congrArg (FreeM.bind (FreeM.lift target))
  funext secondAnswer
  rw [← FreeM.comp_map]
  rfl

/-- Forking commutes with an earlier target occurrence. -/
theorem fork_prependSame {target : P.A}
    {next : P.B target → FreeM P α} (answer : P.B target)
    {suffix : Path (next answer)} {n : Nat}
    (located : Located target (next answer) suffix n) :
    (prependSame answer located).fork =
      FreeM.map (ForkView.prependSame answer) located.fork := by
  unfold fork prependSame ForkView.prependSame
  simp only [Occurrence.resume, FreeM.map]
  apply congrArg (FreeM.liftBind target)
  funext secondAnswer
  rw [← FreeM.comp_map]
  apply congrArg (fun f => FreeM.map f
    (withPath (located.occurrence.resume secondAnswer)))
  funext secondSuffix
  rfl

/-- Forking commutes with an earlier non-target event. -/
theorem fork_prependOther {target a : P.A}
    {next : P.B a → FreeM P α} (hne : a ≠ target) (answer : P.B a)
    {suffix : Path (next answer)} {n : Nat}
    (located : Located target (next answer) suffix n) :
    (prependOther hne answer located).fork =
      FreeM.map (ForkView.prependOther hne answer) located.fork := by
  unfold fork prependOther ForkView.prependOther
  simp only [Occurrence.resume, FreeM.map]
  apply congrArg (FreeM.liftBind target)
  funext secondAnswer
  rw [← FreeM.comp_map]
  apply congrArg (fun f => FreeM.map f
    (withPath (located.occurrence.resume secondAnswer)))
  funext secondSuffix
  rfl

end Located

/-- Path-first presentation of `forkAt`: execute one complete path, recover
its occurrence context, and independently complete that context once more. -/
def locateAndForkAt [DecidableEq P.A]
    (target : P.A) (program : FreeM P α) (n : Nat) :
    FreeM P (Option (ForkView target program n)) :=
  FreeM.bind (withPath program) fun (path : Path program) =>
    match locateAt? target program path n with
    | none => pure none
    | some located => FreeM.map some located.fork

/-- A dynamically selected fork together with the label that chose its
dependent occurrence index. -/
structure SelectedForkView (target : P.A) (program : FreeM P α)
    (κ : Type*) (index : κ → Nat) where
  /-- Selector label that determines the forked occurrence. -/
  label : κ
  /-- Two completions of the occurrence selected by `label`. -/
  view : ForkView target program (index label)

namespace SelectedForkView

variable {κ : Type*} {index : κ → Nat} {target : P.A}
  {program : FreeM P α}

/-- Output of the first completion in a selected fork. -/
def firstOutput (selected : SelectedForkView target program κ index) : α :=
  output program selected.view.firstPath

/-- Output of the second completion in a selected fork. -/
def secondOutput (selected : SelectedForkView target program κ index) : α :=
  output program selected.view.secondPath

/-- Observable output pair of a selected fork. -/
def outputs (selected : SelectedForkView target program κ index) : α × α :=
  (selected.firstOutput, selected.secondOutput)

@[simp] theorem firstOutput_mk (label : κ)
    (view : ForkView target program (index label)) :
    firstOutput (⟨label, view⟩ : SelectedForkView target program κ index) =
      output program view.firstPath := rfl

@[simp] theorem secondOutput_mk (label : κ)
    (view : ForkView target program (index label)) :
    secondOutput (⟨label, view⟩ : SelectedForkView target program κ index) =
      output program view.secondPath := rfl

@[simp] theorem outputs_mk (label : κ)
    (view : ForkView target program (index label)) :
    outputs (⟨label, view⟩ : SelectedForkView target program κ index) =
      (output program view.firstPath, output program view.secondPath) := rfl

/-- Retain a selected fork only when it belongs to a fixed selector fiber,
transporting its dependent view to that fiber. -/
def forLabel [DecidableEq κ] (label : κ)
    (selected : SelectedForkView target program κ index) :
    Option (ForkView target program (index label)) :=
  if h : selected.label = label then some (h ▸ selected.view) else none

@[simp] theorem forLabel_mk_self [DecidableEq κ] (label : κ)
    (view : ForkView target program (index label)) :
    forLabel label (⟨label, view⟩ : SelectedForkView target program κ index) = some view := by
  simp [forLabel]

@[simp] theorem forLabel_mk_of_ne [DecidableEq κ] {label other : κ}
    (hne : other ≠ label) (view : ForkView target program (index other)) :
    forLabel label (⟨other, view⟩ : SelectedForkView target program κ index) = none := by
  simp [forLabel, hne]

end SelectedForkView

/-- Run `program`, select a label `k` from its output with `select`, locate occurrence `index k`
of `target` on the path, and fork there. The observer `observe` maps each fork view to the fixed
type `β`, which hides the occurrence index that depends on the run. The result is `none` when
`select` rejects the output or the path has no such occurrence. -/
def locateAndForkBy [DecidableEq P.A] {κ β : Type*}
    (target : P.A) (program : FreeM P α)
    (select : α → Option κ) (index : κ → Nat)
    (observe : (k : κ) → ForkView target program (index k) → β) :
    FreeM P (Option β) :=
  FreeM.bind (withPath program) fun path =>
    match select (output program path) with
    | none => pure none
    | some k =>
        match locateAt? target program path (index k) with
        | none => pure none
        | some located => FreeM.map (some ∘ observe k) located.fork

/-- Dynamically select an occurrence and retain its typed fork view together
with the selecting label. -/
def locateAndForkSelected [DecidableEq P.A] {κ : Type*}
    (target : P.A) (program : FreeM P α)
    (select : α → Option κ) (index : κ → Nat) :
    FreeM P (Option (SelectedForkView target program κ index)) :=
  locateAndForkBy target program select index fun label view => ⟨label, view⟩

/-- Dynamically select and fork an occurrence, discarding observations
that do not satisfy a pure optional classifier. -/
def filterMapLocateAndForkBy [DecidableEq P.A] {κ β : Type*}
    (target : P.A) (program : FreeM P α)
    (select : α → Option κ) (index : κ → Nat)
    (observe : (k : κ) → ForkView target program (index k) → Option β) :
    FreeM P (Option β) :=
  FreeM.map Option.join (locateAndForkBy target program select index observe)

/-- Locate and fork one fixed occurrence, discarding views rejected by a pure
optional classifier. -/
def filterMapLocateAndForkAt [DecidableEq P.A] {β : Type*}
    (target : P.A) (program : FreeM P α) (n : Nat)
    (observe : ForkView target program n → Option β) :
    FreeM P (Option β) :=
  FreeM.map (fun view? => view?.bind observe)
    (locateAndForkAt target program n)

/-- Dynamically select an occurrence and retain its label and typed fork view,
discarding selected views rejected by a pure optional classifier. -/
def filterMapLocateAndForkSelected [DecidableEq P.A] {κ β : Type*}
    (target : P.A) (program : FreeM P α)
    (select : α → Option κ) (index : κ → Nat)
    (observe : SelectedForkView target program κ index → Option β) :
    FreeM P (Option β) :=
  FreeM.map (fun selected? => selected?.bind observe)
    (locateAndForkSelected target program select index)

/-- Mapping an observation after dynamic fork selection fuses into the
path-dependent observer. -/
theorem map_locateAndForkBy [DecidableEq P.A] {κ β γ : Type*}
    (target : P.A) (program : FreeM P α)
    (select : α → Option κ) (index : κ → Nat)
    (observe : (k : κ) → ForkView target program (index k) → β)
    (f : Option β → γ) :
    FreeM.map f (locateAndForkBy target program select index observe) =
      FreeM.bind (withPath program) fun path =>
        match select (output program path) with
        | none => pure (f none)
        | some k =>
            match locateAt? target program path (index k) with
            | none => pure (f none)
            | some located =>
                FreeM.map (f ∘ some ∘ observe k) located.fork := by
  unfold locateAndForkBy
  rw [← FreeM.bind_pure_comp, FreeM.bind_assoc]
  apply congrArg (FreeM.bind (withPath program))
  funext path
  rcases hselect : select (output program path) with _ | k
  · rfl
  · rcases hlocate : locateAt? target program path (index k) with _ | located
    · simp_all
    · simp only [hlocate]
      rw [FreeM.bind_pure_comp, ← FreeM.comp_map]

/-- The selected-filter presentation is the dynamic observer presentation
with the selector label and typed view packaged before classification. -/
theorem filterMapLocateAndForkSelected_eq_filterMapLocateAndForkBy
    [DecidableEq P.A] {κ β : Type*}
    (target : P.A) (program : FreeM P α)
    (select : α → Option κ) (index : κ → Nat)
    (observe : SelectedForkView target program κ index → Option β) :
    filterMapLocateAndForkSelected target program select index observe =
      filterMapLocateAndForkBy target program select index
        (fun label view => observe ⟨label, view⟩) := by
  unfold filterMapLocateAndForkSelected locateAndForkSelected
  rw [map_locateAndForkBy]
  unfold filterMapLocateAndForkBy
  rw [map_locateAndForkBy]
  apply congrArg (FreeM.bind (withPath program))
  funext path
  rcases select (output program path) with _ | label
  · simp
  · rcases hlocate : locateAt? target program path (index label) with _ | located
    · simp_all
    · simp only [hlocate]
      apply congrArg (fun f => FreeM.map f located.fork)
      funext view
      rfl

/-- Unfold a dynamically selected fork into the first run and a second run of the completion
of the located occurrence. -/
theorem filterMapLocateAndForkBy_eq_bind_complete [DecidableEq P.A]
    {κ β : Type*} (target : P.A) (program : FreeM P α)
    (select : α → Option κ) (index : κ → Nat)
    (observe : (k : κ) → ForkView target program (index k) → Option β) :
    filterMapLocateAndForkBy target program select index observe =
      FreeM.bind (withPath program) fun path =>
        match select (output program path) with
        | none => pure none
        | some k =>
            match locateAt? target program path (index k) with
            | none => pure none
            | some located =>
                FreeM.map (fun second => observe k {
                  occurrence := located.occurrence
                  first := located.completion
                  second := second }) located.occurrence.complete := by
  unfold filterMapLocateAndForkBy
  rw [map_locateAndForkBy]
  apply congrArg (FreeM.bind (withPath program))
  funext path
  rcases hselect : select (output program path) with _ | k
  · rfl
  · rcases hlocate : locateAt? target program path (index k) with _ | located
    · simp [hlocate]
    · simp only [hlocate]
      rw [Located.fork_eq_map_complete, ← FreeM.comp_map]
      rfl

/-- Mapping an observation over a path-first fork can be pushed into each
located continuation. A proof uses it to reason about an observation of a `ForkView` without
otherwise changing the forking program. -/
theorem map_locateAndForkAt [DecidableEq P.A] {β : Type*} (target : P.A)
    (program : FreeM P α) (n : Nat)
    (observe : Option (ForkView target program n) → β) :
    FreeM.map observe (locateAndForkAt target program n) =
      FreeM.bind (withPath program) fun path =>
        match locateAt? target program path n with
        | none => pure (observe none)
        | some located => FreeM.map (observe ∘ some) located.fork := by
  unfold locateAndForkAt
  rw [← FreeM.bind_pure_comp, FreeM.bind_assoc]
  apply congrArg (FreeM.bind (withPath program))
  funext path
  rcases locateAt? target program path n with _ | located
  · rfl
  · rw [FreeM.bind_pure_comp, ← FreeM.comp_map]

/-- Unfold a fork at a fixed occurrence into the first run and a second run of the completion of
the located occurrence. -/
theorem filterMapLocateAndForkAt_eq_bind_complete [DecidableEq P.A]
    {β : Type*} (target : P.A) (program : FreeM P α) (n : Nat)
    (observe : ForkView target program n → Option β) :
    filterMapLocateAndForkAt target program n observe =
      FreeM.bind (withPath program) fun path =>
        match locateAt? target program path n with
        | none => pure none
        | some located =>
            FreeM.map (fun second => observe {
              occurrence := located.occurrence
              first := located.completion
              second := second }) located.occurrence.complete := by
  unfold filterMapLocateAndForkAt locateAndForkAt
  rw [map_bind]
  apply congrArg (FreeM.bind (withPath program))
  funext path
  rcases hlocate : locateAt? target program path n with _ | located
  · rfl
  · rw [← FreeM.comp_map, Located.fork_eq_map_complete, ← FreeM.comp_map]
    rfl

@[simp] theorem locateAndForkAt_pure [DecidableEq P.A] (target : P.A)
    (value : α) (n : Nat) :
    locateAndForkAt target (pure value : FreeM P α) n = pure none := rfl

theorem locateAndForkAt_liftBind_same_zero [DecidableEq P.A] (target : P.A)
    (next : P.B target → FreeM P α) :
    locateAndForkAt target (FreeM.liftBind target next) 0 =
      Split.completeFork (.found (.here next)) := by
  unfold locateAndForkAt
  rw [withPath_liftBind_bind]
  apply congrArg (FreeM.liftBind target)
  funext firstAnswer
  apply congrArg (FreeM.bind (withPath (next firstAnswer)))
  funext firstSuffix
  rw [locateAt?_liftBind_same_zero]
  simp only [Located.fork, Occurrence.resume, FreeM.map]
  apply congrArg (FreeM.liftBind target)
  funext secondAnswer
  rw [← FreeM.comp_map]
  rfl

theorem locateAndForkAt_liftBind_same_succ [DecidableEq P.A] (target : P.A)
    (next : P.B target → FreeM P α) (n : Nat) :
    locateAndForkAt target (FreeM.liftBind target next) (n + 1) =
      FreeM.liftBind target fun answer =>
        FreeM.map (Option.map (ForkView.prependSame answer))
          (locateAndForkAt target (next answer) n) := by
  unfold locateAndForkAt
  rw [withPath_liftBind_bind]
  apply congrArg (FreeM.liftBind target)
  funext answer
  rw [map_bind]
  apply congrArg (FreeM.bind (withPath (next answer)))
  funext suffix
  rw [locateAt?_liftBind_same_succ]
  rcases hlocated : locateAt? target (next answer) suffix n with _ | located
  · rfl
  · simp only [Option.map_some]
    rw [Located.fork_prependSame, ← FreeM.comp_map, ← FreeM.comp_map]
    rfl

theorem locateAndForkAt_liftBind_other [DecidableEq P.A] {target a : P.A}
    (hne : a ≠ target) (next : P.B a → FreeM P α) (n : Nat) :
    locateAndForkAt target (FreeM.liftBind a next) n =
      FreeM.liftBind a fun answer =>
        FreeM.map (Option.map (ForkView.prependOther hne answer))
          (locateAndForkAt target (next answer) n) := by
  unfold locateAndForkAt
  rw [withPath_liftBind_bind]
  apply congrArg (FreeM.liftBind a)
  funext answer
  rw [map_bind]
  apply congrArg (FreeM.bind (withPath (next answer)))
  funext suffix
  rw [locateAt?_liftBind_other hne]
  rcases hlocated : locateAt? target (next answer) suffix n with _ | located
  · rfl
  · simp only [Option.map_some]
    rw [Located.fork_prependOther, ← FreeM.comp_map, ← FreeM.comp_map]
    rfl

/-- Splitting before execution and locating the same occurrence after one
execution define the same resampling program. -/
theorem forkAt_eq_locateAndForkAt [DecidableEq P.A] (target : P.A) :
    (program : FreeM P α) → (n : Nat) →
      forkAt target program n = locateAndForkAt target program n := by
  intro program
  induction program using FreeM.rec with
  | pure value => simp_all
  | liftBind a next ih =>
      intro n
      by_cases h : a = target
      · subst a
        cases n with
        | zero =>
            rw [forkAt_liftBind_same_zero, locateAndForkAt_liftBind_same_zero]
        | succ n =>
            rw [forkAt_liftBind_same_succ,
              locateAndForkAt_liftBind_same_succ]
            grind
      · rw [forkAt_liftBind_other h, locateAndForkAt_liftBind_other h]
        grind

end PFunctor.FreeM.Cursor
