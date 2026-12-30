/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Cursor.Fork
public import PolyFun.PFunctor.Free.Cursor.Stopping

/-!
# Occurrence splitting and forks as a stopping rule

`PolyFun/PFunctor/Free/Cursor/Occurrence.lean` and `PolyFun/PFunctor/Free/Cursor/Fork.lean` stop a
run before call `n` of one operation. These regressions state that their operations are the
general ones of `PolyFun/PFunctor/Free/Cursor/Stopping.lean` at the rule
`PFunctor.FreeM.Cursor.atCall`:

* `map_splitCursor_splitAtValid`: `Cursor.splitAtValid` is `takeUntil` at that rule.
* `cut_path_completion` and `cut_of_located`: the path of a completion, and a located path, are
  the path cut at that rule.
* `map_ofForkView_fork`: forking a located path is rerunning what is left after the cut.
-/

@[expose] public section

universe uA uB v

open PFunctor PFunctor.FreeM

namespace PolyFunTest.FreeCursorStoppingOccurrence

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-! ## Splitting is running to the rule -/

/-- The cursor at which a split stopped. -/
def splitCursor {target : P.A} {program : FreeM P α} {n : ℕ} :
    Cursor.Split target program n → Cursor program
  | .missing path => Cursor.ofPath program path
  | .found occurrence => occurrence.toCursor

theorem splitCursor_prependSame {target : P.A} {next : P.B target → FreeM P α} {n : ℕ}
    (answer : P.B target) (split : Cursor.Split target (next answer) n) :
    splitCursor (Cursor.Split.prependSame answer split) =
      Cursor.down answer (splitCursor split) := by
  cases split <;> rfl

theorem splitCursor_prependOther {a target : P.A} (h : a ≠ target) {next : P.B a → FreeM P α}
    {n : ℕ} (answer : P.B a) (split : Cursor.Split target (next answer) n) :
    splitCursor (Cursor.Split.prependOther h answer split) =
      Cursor.down answer (splitCursor split) := by
  cases split <;> rfl

/-- An occurrence satisfies the rule of its own index. -/
theorem atCall_toCursor [DecidableEq P.A] {target : P.A} {program : FreeM P α} {n : ℕ}
    (occurrence : Cursor.Occurrence target program n) :
    Cursor.atCall target n occurrence.toCursor = true :=
  decide_eq_true ⟨rfl, occurrence.occurrences_before⟩

/-- `Cursor.splitAtValid` is `takeUntil` at the rule `Cursor.atCall`. -/
theorem map_splitCursor_splitAtValid [DecidableEq P.A] (target : P.A) :
    (program : FreeM P α) → (n : ℕ) →
      FreeM.map (fun split => splitCursor split.val) (Cursor.splitAtValid target program n) =
        takeUntil program (Cursor.atCall target n) := by
  intro program
  induction program using FreeM.rec with
  | pure x => intro n; rfl
  | liftBind a next ih =>
    intro n
    by_cases h : a = target
    · subst h
      cases n with
      | zero =>
        rw [Cursor.splitAtValid_liftBind_same_zero,
          takeUntil_liftBind_of_stop (Cursor.atCall_root_self a next)]
        rfl
      | succ n =>
        rw [Cursor.splitAtValid_liftBind_same_succ,
          takeUntil_liftBind_of_not_stop (Cursor.atCall_root_self_succ a next n)]
        refine congrArg (FreeM.liftBind a) (funext fun answer => ?_)
        rw [show (fun c : Cursor (next answer) => Cursor.atCall a (n + 1) (Cursor.down answer c)) =
            Cursor.atCall a n from funext fun c => Cursor.atCall_down_self a n answer c,
          ← ih answer n, FreeM.map_map, FreeM.map_map]
        exact congrArg (fun f => FreeM.map f (Cursor.splitAtValid a (next answer) n))
          (funext fun split => splitCursor_prependSame answer split.val)
    · rw [Cursor.splitAtValid_liftBind_other h,
        takeUntil_liftBind_of_not_stop (Cursor.atCall_root_of_ne h next n)]
      refine congrArg (FreeM.liftBind a) (funext fun answer => ?_)
      rw [show (fun c : Cursor (next answer) => Cursor.atCall target n (Cursor.down answer c)) =
          Cursor.atCall target n from funext fun c => Cursor.atCall_down_of_ne h n answer c,
        ← ih answer n, FreeM.map_map, FreeM.map_map]
      exact congrArg (fun f => FreeM.map f (Cursor.splitAtValid target (next answer) n))
        (funext fun split => splitCursor_prependOther h answer split.val)

/-! ## Completions and located paths are cut paths -/

/-- A completion of an occurrence, as a path of what is left at its cursor. -/
def ofCompletion {target : P.A} {program : FreeM P α} {n : ℕ}
    {occurrence : Cursor.Occurrence target program n} (completion : occurrence.Completion) :
    Path.Pointed program :=
  ⟨occurrence.toCursor,
    (⟨completion.answer, completion.suffix⟩ : Path (FreeM.liftBind target occurrence.resume))⟩

theorem toPath_ofCompletion {target : P.A} {program : FreeM P α} {n : ℕ}
    {occurrence : Cursor.Occurrence target program n} (completion : occurrence.Completion) :
    (ofCompletion completion).toPath = completion.path :=
  rfl

/-- The path of a completion, cut at the rule of its occurrence, is the completion. -/
theorem cut_path_completion [DecidableEq P.A] {target : P.A} {program : FreeM P α} {n : ℕ}
    (occurrence : Cursor.Occurrence target program n) (completion : occurrence.Completion) :
    Path.cut program (Cursor.atCall target n) completion.path = ofCompletion completion := by
  induction occurrence with
  | here next =>
    exact Path.cut_of_stop (Cursor.atCall_root_self target next) _
  | @stepSame next n answer tail ih =>
    obtain ⟨last, suffix⟩ := completion
    refine (Path.cut_of_not_stop (Cursor.atCall_root_self_succ target next n) answer
      (tail.plug last suffix)).trans ?_
    rw [show (fun c : Cursor (next answer) =>
        Cursor.atCall target (n + 1) (Cursor.down answer c)) = Cursor.atCall target n from
      funext fun c => Cursor.atCall_down_self target n answer c]
    exact congrArg (Path.Pointed.down answer) (ih ⟨last, suffix⟩)
  | @stepOther a next n hne answer tail ih =>
    obtain ⟨last, suffix⟩ := completion
    refine (Path.cut_of_not_stop (Cursor.atCall_root_of_ne hne next n) answer
      (tail.plug last suffix)).trans ?_
    rw [show (fun c : Cursor (next answer) =>
        Cursor.atCall target n (Cursor.down answer c)) = Cursor.atCall target n from
      funext fun c => Cursor.atCall_down_of_ne hne n answer c]
    exact congrArg (Path.Pointed.down answer) (ih ⟨last, suffix⟩)

/-- A located path is the path cut at the rule of its index. -/
theorem cut_of_located [DecidableEq P.A] {target : P.A} {program : FreeM P α}
    {path : Path program} {n : ℕ} (located : Cursor.Located target program path n) :
    Path.cut program (Cursor.atCall target n) path = ofCompletion located.completion := by
  obtain ⟨occurrence, completion, rfl⟩ := located
  exact cut_path_completion occurrence completion

/-! ## A fork is a rerun of what is left -/

/-- A fork view, as two paths that share a prefix. -/
def ofForkView {target : P.A} {program : FreeM P α} {n : ℕ}
    (view : Cursor.ForkView target program n) : Path.Forked program :=
  ⟨view.occurrence.toCursor,
    (⟨view.first.answer, view.first.suffix⟩ :
      Path (FreeM.liftBind target view.occurrence.resume)),
    (⟨view.second.answer, view.second.suffix⟩ :
      Path (FreeM.liftBind target view.occurrence.resume))⟩

theorem fst_ofForkView {target : P.A} {program : FreeM P α} {n : ℕ}
    (view : Cursor.ForkView target program n) : (ofForkView view).fst = view.firstPath :=
  rfl

theorem snd_ofForkView {target : P.A} {program : FreeM P α} {n : ℕ}
    (view : Cursor.ForkView target program n) : (ofForkView view).snd = view.secondPath :=
  rfl

/-- Forking a located path is rerunning the pointed path it stands for. -/
theorem map_ofForkView_fork {target : P.A} {program : FreeM P α} {path : Path program} {n : ℕ}
    (located : Cursor.Located target program path n) :
    FreeM.map ofForkView located.fork = (ofCompletion located.completion).rerun := by
  rw [Cursor.Located.fork_eq_map_complete, FreeM.map_map]
  unfold Path.Pointed.rerun Cursor.Occurrence.complete
  rw [FreeM.map_liftBind]
  change _ = FreeM.map _ (withPath (FreeM.liftBind target located.occurrence.resume))
  refine congrArg (FreeM.liftBind target) (funext fun answer => ?_)
  refine (FreeM.map_map _ _ _).trans (Eq.trans ?_ (FreeM.map_map _ _ _).symm)
  rfl

end PolyFunTest.FreeCursorStoppingOccurrence
