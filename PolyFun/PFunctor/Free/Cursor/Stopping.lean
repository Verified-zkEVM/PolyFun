/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Cursor
public import ToCslib.Data.PFunctor.Free.Basic

/-!
# Stopping rules on free polynomial programs

A stopping rule on a program is a function `Cursor program → Bool`. It says, at each prefix of a
run, whether the run stops there. This file runs a program to the first prefix at which a rule
holds, and cuts a complete path at that prefix. The two agree: running to the end and cutting the
path is running to the stopping point and then running what is left.

The constructions are structural. They interpret no operation, and they hold for every rule. A
rule may inspect the whole prefix and the residual program, so "before call `n` of one operation"
(`PFunctor.FreeM.Cursor.atCall`), "at depth `n`" and "at the first call of a set of operations"
are rules.

The definitions `PFunctor.FreeM.takeUntil` and `PFunctor.FreeM.Path.cut` recurse on the program,
and their values appear in the types of later statements (`cursor.residual` for a cursor that
`takeUntil` returns). Their bodies are public, so they compute on closed programs.

A rule decides from the prefix alone and the program keeps its interface. For a run through a
handler that may decline a call, with its own state and target interface, see
`PFunctor.FreeM.runUntil` in `PolyFun/PFunctor/Handler/Charge.lean`.

## Main definitions

* `PFunctor.FreeM.Path.Pointed`: a path with a point on it, as a cursor and a path of what is
  left.
* `PFunctor.FreeM.Path.Forked`: two paths that share a prefix.
* `PFunctor.FreeM.takeUntil`: the prefix of a program up to the first cursor at which a rule
  holds, or to its end.
* `PFunctor.FreeM.Path.cut`: where a complete path stops under a rule, with the rest of the path.
* `PFunctor.FreeM.Path.Pointed.rerun`: run what is left after a pointed path once more.
* `PFunctor.FreeM.forkUntil`: run to the stopping point, then run what is left twice.
* `PFunctor.FreeM.forkBy`: run to the end, choose a rule from the output, and run what is left
  after its stopping point once more.
* `PFunctor.FreeM.Path.Forked.Diverges`: the two paths of a fork take different answers where
  they part.
* `PFunctor.FreeM.head?`: the first operation of a program.
* `PFunctor.FreeM.Cursor.atCall`: the rule that stops before call `n` of one operation.

## Main statements

* `PFunctor.FreeM.takeUntil_bind_residual`: the prefix up to the stopping point, followed by what
  is left, is the program.
* `PFunctor.FreeM.withPath_bind_cut`: running to the end and then cutting the path is running to
  the stopping point and then running what is left.
* `PFunctor.FreeM.withPath_eq_takeUntil_bind`: a complete run is a run to the stopping point, a run
  of what is left, and the plug.
* `PFunctor.FreeM.withPath_bind_rerun_cut`: running, cutting the path and running the rest again
  is `forkUntil`: the prefix is run once and what is left twice.
* `PFunctor.FreeM.Path.stop_cut_or_head?_residual_cut`: a path is cut where the rule holds, or it
  runs to its end.
* `PFunctor.FreeM.Path.Forked.exists_trace_eq_of_diverges`: the traces of a diverging fork share
  the trace of the prefix and continue with two different answers to one request.
* `PFunctor.FreeM.Path.head?_residual_cut_atCall_ne_none_iff`: a path stops before call `n` of an
  operation exactly when it holds more than `n` calls of it.
-/

@[expose] public section

universe uA uB v w

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-! ## Pointed and forked paths -/

namespace Path

/-- A path with a point on it: a cursor and a path of what is left after it. -/
abbrev Pointed (program : FreeM P α) : Type (max uA uB v) :=
  Σ cursor : Cursor program, Path cursor.residual

/-- Two paths that share a prefix: a cursor and two paths of what is left after it. -/
abbrev Forked (program : FreeM P α) : Type (max uA uB v) :=
  Σ cursor : Cursor program, Path cursor.residual × Path cursor.residual

namespace Pointed

/-- The complete path that a pointed path stands for. -/
def toPath {program : FreeM P α} (pointed : Pointed program) : Path program :=
  pointed.1.plug pointed.2

/-- A pointed path below one answer, as a pointed path of the node. -/
def down {a : P.A} {next : P.B a → FreeM P α} (answer : P.B a) (pointed : Pointed (next answer)) :
    Pointed (FreeM.liftBind a next) :=
  ⟨Cursor.down answer pointed.1, pointed.2⟩

@[simp]
theorem toPath_down {a : P.A} {next : P.B a → FreeM P α} (answer : P.B a)
    (pointed : Pointed (next answer)) :
    (pointed.down answer).toPath = (⟨answer, pointed.toPath⟩ : Path (FreeM.liftBind a next)) :=
  rfl

end Pointed

namespace Forked

/-- The first of the two paths. -/
def fst {program : FreeM P α} (forked : Forked program) : Path program :=
  forked.1.plug forked.2.1

/-- The second of the two paths. -/
def snd {program : FreeM P α} (forked : Forked program) : Path program :=
  forked.1.plug forked.2.2

end Forked

/-- Two paths of one program take different first answers. Two paths of a finished program do
not. -/
def HeadNe : (program : FreeM P α) → Path program → Path program → Prop
  | .pure _, _, _ => False
  | .liftBind _ _, ⟨first, _⟩, ⟨second, _⟩ => first ≠ second

@[simp]
theorem headNe_pure (x : α) (first second : Path (pure x : FreeM P α)) :
    HeadNe (pure x) first second ↔ False :=
  Iff.rfl

theorem headNe_liftBind (a : P.A) (next : P.B a → FreeM P α)
    (first second : Path (FreeM.liftBind a next)) :
    HeadNe (FreeM.liftBind a next) first second ↔ first.1 ≠ second.1 :=
  Iff.rfl

instance HeadNe.decidable [∀ a, DecidableEq (P.B a)] :
    (program : FreeM P α) → (first second : Path program) →
      Decidable (HeadNe program first second)
  | .pure _, _, _ => isFalse id
  | .liftBind _ _, ⟨first, _⟩, ⟨second, _⟩ => inferInstanceAs (Decidable (first ≠ second))

/-- The two paths of a fork take different answers where they part. -/
def Forked.Diverges {program : FreeM P α} (forked : Forked program) : Prop :=
  HeadNe forked.1.residual forked.2.1 forked.2.2

instance Forked.decidableDiverges [∀ a, DecidableEq (P.B a)] {program : FreeM P α}
    (forked : Forked program) : Decidable forked.Diverges :=
  HeadNe.decidable _ _ _

end Path

/-! ## Running to a rule -/

/-- Run a program to the first cursor at which `stop` holds, or to its end, and return that
cursor. -/
def takeUntil : (program : FreeM P α) → (Cursor program → Bool) → FreeM P (Cursor program)
  | .pure x, _ => FreeM.pure (Cursor.root (FreeM.pure x))
  | .liftBind a next, stop =>
    if stop (Cursor.root (FreeM.liftBind a next)) then
      FreeM.pure (Cursor.root (FreeM.liftBind a next))
    else
      FreeM.liftBind a fun answer =>
        FreeM.map (Cursor.down answer)
          (takeUntil (next answer) fun c => stop (Cursor.down answer c))

@[simp]
theorem takeUntil_pure (x : α) (stop : Cursor (pure x : FreeM P α) → Bool) :
    takeUntil (pure x) stop = pure (Cursor.root (pure x)) :=
  rfl

/-- A run stops at the root when the rule holds there. -/
theorem takeUntil_liftBind_of_stop {a : P.A} {next : P.B a → FreeM P α}
    {stop : Cursor (FreeM.liftBind a next) → Bool}
    (h : stop (Cursor.root (FreeM.liftBind a next)) = true) :
    takeUntil (FreeM.liftBind a next) stop = FreeM.pure (Cursor.root (FreeM.liftBind a next)) := by
  rw [takeUntil, ite_eq_left h]

/-- A run asks its first operation and goes on below the answer when the rule does not hold at the
root. -/
theorem takeUntil_liftBind_of_not_stop {a : P.A} {next : P.B a → FreeM P α}
    {stop : Cursor (FreeM.liftBind a next) → Bool}
    (h : stop (Cursor.root (FreeM.liftBind a next)) = false) :
    takeUntil (FreeM.liftBind a next) stop =
      FreeM.liftBind a fun answer =>
        FreeM.map (Cursor.down answer)
          (takeUntil (next answer) fun c => stop (Cursor.down answer c)) := by
  rw [takeUntil, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-- The prefix up to the stopping point, followed by what is left, is the program. -/
theorem takeUntil_bind_residual : (program : FreeM P α) → (stop : Cursor program → Bool) →
    (takeUntil program stop).bind (fun cursor => cursor.residual) = program
  | .pure _, _ => rfl
  | .liftBind a next, stop => by
    cases h : stop (Cursor.root (FreeM.liftBind a next))
    · rw [takeUntil_liftBind_of_not_stop h]
      refine congrArg (FreeM.liftBind a) (funext fun answer => ?_)
      rw [FreeM.bind_map]
      exact takeUntil_bind_residual (next answer) _
    · rw [takeUntil_liftBind_of_stop h]
      rfl

namespace Path

/-- Where a complete path stops under `stop`, with the rest of the path. -/
def cut : (program : FreeM P α) → (Cursor program → Bool) → Path program → Pointed program
  | .pure x, _, _ => ⟨Cursor.root (FreeM.pure x), (PUnit.unit : Path (FreeM.pure x : FreeM P α))⟩
  | .liftBind a next, stop, ⟨answer, path⟩ =>
    if stop (Cursor.root (FreeM.liftBind a next)) then
      ⟨Cursor.root (FreeM.liftBind a next), (⟨answer, path⟩ : Path (FreeM.liftBind a next))⟩
    else (cut (next answer) (fun c => stop (Cursor.down answer c)) path).down answer

/-- A path stops at the root when the rule holds there. -/
theorem cut_of_stop {a : P.A} {next : P.B a → FreeM P α}
    {stop : Cursor (FreeM.liftBind a next) → Bool}
    (h : stop (Cursor.root (FreeM.liftBind a next)) = true) :
    (path : Path (FreeM.liftBind a next)) →
      cut (FreeM.liftBind a next) stop path = ⟨Cursor.root (FreeM.liftBind a next), path⟩
  | ⟨_, _⟩ => by rw [cut, ite_eq_left h]

/-- A path goes on below its first answer when the rule does not hold at the root. -/
theorem cut_of_not_stop {a : P.A} {next : P.B a → FreeM P α}
    {stop : Cursor (FreeM.liftBind a next) → Bool}
    (h : stop (Cursor.root (FreeM.liftBind a next)) = false) (answer : P.B a)
    (path : Path (next answer)) :
    cut (FreeM.liftBind a next) stop (⟨answer, path⟩ : Path (FreeM.liftBind a next)) =
      (cut (next answer) (fun c => stop (Cursor.down answer c)) path).down answer := by
  rw [cut, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-- Cutting a path loses nothing: the cut path stands for the path. -/
@[simp]
theorem toPath_cut : (program : FreeM P α) → (stop : Cursor program → Bool) →
    (path : Path program) → (cut program stop path).toPath = path
  | .pure _, _, _ => rfl
  | .liftBind a next, stop, ⟨answer, path⟩ => by
    cases h : stop (Cursor.root (FreeM.liftBind a next))
    · rw [cut_of_not_stop h, Pointed.toPath_down, toPath_cut (next answer) _ path]
    · rw [cut_of_stop h]
      rfl

/-- Run what is left after a pointed path once more, and return both paths. -/
def Pointed.rerun {program : FreeM P α} (pointed : Pointed program) : FreeM P (Forked program) :=
  FreeM.map (fun path => (⟨pointed.1, pointed.2, path⟩ : Forked program))
    (withPath pointed.1.residual)

end Path

/-! ## Running to the end and cutting -/

/-- Running to the end and then cutting the path is running to the stopping point and then
running what is left. -/
theorem withPath_bind_cut {β : Type w} : (program : FreeM P α) → (stop : Cursor program → Bool) →
    (k : Path.Pointed program → FreeM P β) →
    (withPath program).bind (fun path => k (Path.cut program stop path)) =
      (takeUntil program stop).bind fun cursor =>
        (withPath cursor.residual).bind fun rest => k ⟨cursor, rest⟩
  | .pure _, _, _ => rfl
  | .liftBind a next, stop, k => by
    rw [withPath_liftBind_bind]
    cases h : stop (Cursor.root (FreeM.liftBind a next))
    · rw [takeUntil_liftBind_of_not_stop h]
      refine congrArg (FreeM.liftBind a) (funext fun answer => ?_)
      rw [FreeM.bind_map]
      refine Eq.trans ?_ (withPath_bind_cut (next answer) (fun c => stop (Cursor.down answer c))
        fun pointed => k (pointed.down answer))
      refine congrArg (FreeM.bind _) (funext fun path => ?_)
      rw [Path.cut_of_not_stop h]
    · rw [takeUntil_liftBind_of_stop h]
      change _ = (withPath (FreeM.liftBind a next)).bind
        fun rest => k ⟨Cursor.root (FreeM.liftBind a next), rest⟩
      rw [withPath_liftBind_bind]
      refine congrArg (FreeM.liftBind a)
        (funext fun answer => congrArg (FreeM.bind _) (funext fun path => ?_))
      rw [Path.cut_of_stop h]

/-- A complete run is a run to the stopping point, a run of what is left, and the plug. -/
theorem withPath_eq_takeUntil_bind (program : FreeM P α) (stop : Cursor program → Bool) :
    withPath program =
      (takeUntil program stop).bind fun cursor =>
        FreeM.map cursor.plug (withPath cursor.residual) :=
  calc withPath program = FreeM.map id (withPath program) := (FreeM.id_map _).symm
    _ = (withPath program).bind fun path => FreeM.pure (Path.cut program stop path).toPath :=
      (congrArg (fun f => FreeM.map f (withPath program))
        (funext fun path => (Path.toPath_cut program stop path).symm)).trans
        (FreeM.bind_pure_comp _ _).symm
    _ = _ := (withPath_bind_cut program stop fun pointed => FreeM.pure pointed.toPath).trans
      (congrArg (FreeM.bind _) (funext fun cursor => FreeM.bind_pure_comp cursor.plug _))

/-- Run a program to the stopping point, then run what is left twice, each run with its own
answers. -/
def forkUntil (program : FreeM P α) (stop : Cursor program → Bool) :
    FreeM P (Path.Forked program) :=
  (takeUntil program stop).bind fun cursor =>
    (withPath cursor.residual).bind fun first =>
      FreeM.map (fun second => (⟨cursor, first, second⟩ : Path.Forked program))
        (withPath cursor.residual)

/-- Run, cut the path, and run the rest again: the prefix is run once and what is left twice. -/
theorem withPath_bind_rerun_cut (program : FreeM P α) (stop : Cursor program → Bool) :
    (withPath program).bind (fun path => (Path.cut program stop path).rerun) =
      forkUntil program stop :=
  withPath_bind_cut program stop Path.Pointed.rerun

/-- Run a program, choose a rule from its output, cut the path at that rule and run what is left
once more. With no rule chosen there is no second run. -/
def forkBy {ι : Type w} (program : FreeM P α) (choose : α → Option ι)
    (stop : ι → Cursor program → Bool) : FreeM P (Option (ι × Path.Forked program)) :=
  (withPath program).bind fun path =>
    match choose (output program path) with
    | none => FreeM.pure none
    | some i =>
      FreeM.map (fun forked => some (i, forked)) (Path.cut program (stop i) path).rerun

/-! ## The rule that stops before a call of one operation -/

/-- The first operation of a program, if it has one. -/
def head? : FreeM P α → Option P.A
  | .pure _ => none
  | .liftBind a _ => some a

@[simp]
theorem head?_pure (x : α) : head? (pure x : FreeM P α) = none :=
  rfl

theorem head?_liftBind (a : P.A) (next : P.B a → FreeM P α) :
    head? (FreeM.liftBind a next) = some a :=
  rfl

/-- A path is cut where the rule holds, or it runs to its end. -/
theorem Path.stop_cut_or_head?_residual_cut :
    (program : FreeM P α) → (stop : Cursor program → Bool) → (path : Path program) →
      stop (Path.cut program stop path).1 = true ∨
        head? (Path.cut program stop path).1.residual = none
  | .pure _, _, _ => Or.inr rfl
  | .liftBind a next, stop, ⟨answer, path⟩ => by
    cases h : stop (Cursor.root (FreeM.liftBind a next))
    · rw [Path.cut_of_not_stop h]
      exact Path.stop_cut_or_head?_residual_cut (next answer)
        (fun c => stop (Cursor.down answer c)) path
    · rw [Path.cut_of_stop h]
      exact Or.inl h

/-- Two paths whose logs start alike are completions of one cursor.
They may take the same answer there, or even have reached a leaf. -/
theorem Path.exists_forked_of_trace_prefix {program : FreeM P α} (first second : Path program)
    {log : List P.Idx} (h₁ : log <+: (Path.trace program first).toList)
    (h₂ : log <+: (Path.trace program second).toList) :
    ∃ f : Path.Forked program, f.1.trace.toList = log ∧ f.fst = first ∧ f.snd = second := by
  obtain ⟨c, rfl, p, rfl⟩ := Cursor.exists_of_trace_prefix first h₁
  obtain ⟨q, rfl⟩ := (c.exists_plug_iff second).2 h₂
  exact ⟨⟨c, p, q⟩, rfl, rfl, rfl⟩

/-- The event after a cursor's prefix identifies the next request independently of the
rest of the path. -/
theorem Cursor.head?_eq_of_trace_plug {program : FreeM P α} (c : Cursor program)
    (tail : Path c.residual) {e : P.Idx} {rest : List P.Idx}
    (h : (Path.trace program (c.plug tail)).toList = c.trace.toList ++ e :: rest) :
    head? c.residual = some e.1 := by
  rw [Cursor.trace_plug] at h
  have htail : (Path.trace c.residual tail).toList = e :: rest :=
    List.append_cancel_left h
  generalize c.residual = t at tail htail ⊢
  cases t using FreeM.rec with
  | pure => cases htail
  | liftBind a next =>
      obtain ⟨b, _⟩ := tail
      have he : (⟨a, b⟩ : P.Idx) = e := (List.cons.inj htail).1
      subst e
      rfl

/-- The traces of the two paths of a diverging fork: the trace of the shared prefix, then two
different answers to one request. -/
theorem Path.Forked.exists_trace_eq_of_diverges {program : FreeM P α}
    (forked : Path.Forked program) (h : forked.Diverges) :
    ∃ (a : P.A) (first second : P.B a) (rest₁ rest₂ : TraceList P),
      head? forked.1.residual = some a ∧ first ≠ second ∧
      Path.trace program forked.fst =
        forked.1.trace * (FreeMonoid.of (α := P.Idx) ⟨a, first⟩ * rest₁) ∧
      Path.trace program forked.snd =
        forked.1.trace * (FreeMonoid.of (α := P.Idx) ⟨a, second⟩ * rest₂) := by
  obtain ⟨⟨residual, spine⟩, first, second⟩ := forked
  match residual, spine, first, second, h with
  | .pure _, _, _, _, h => exact h.elim
  | .liftBind a next, spine, ⟨v₁, q₁⟩, ⟨v₂, q₂⟩, h =>
    exact ⟨a, v₁, v₂, Path.trace (next v₁) q₁, Path.trace (next v₂) q₂, rfl, h,
      Cursor.trace_plug ⟨FreeM.liftBind a next, spine⟩
        (⟨v₁, q₁⟩ : Path (FreeM.liftBind a next)),
      Cursor.trace_plug ⟨FreeM.liftBind a next, spine⟩
        (⟨v₂, q₂⟩ : Path (FreeM.liftBind a next))⟩

namespace Cursor

variable [DecidableEq P.A]

/-- The rule that stops before call `n` of the operation `target`: the residual program starts
with `target`, and the prefix holds `n` calls of it. -/
def atCall (target : P.A) (n : ℕ) {program : FreeM P α} (cursor : Cursor program) : Bool :=
  decide (head? cursor.residual = some target ∧ TraceList.occurrences target cursor.trace = n)

@[simp]
theorem atCall_root_pure (target : P.A) (n : ℕ) (x : α) :
    atCall target n (Cursor.root (pure x : FreeM P α)) = false :=
  decide_eq_false fun h => Option.some_ne_none target h.1.symm

theorem atCall_root_self (target : P.A) (next : P.B target → FreeM P α) :
    atCall target 0 (Cursor.root (FreeM.liftBind target next)) = true :=
  decide_eq_true ⟨rfl, rfl⟩

theorem atCall_root_self_succ (target : P.A) (next : P.B target → FreeM P α) (n : ℕ) :
    atCall target (n + 1) (Cursor.root (FreeM.liftBind target next)) = false :=
  decide_eq_false fun h => Nat.succ_ne_zero n h.2.symm

theorem atCall_root_of_ne {a target : P.A} (h : a ≠ target) (next : P.B a → FreeM P α) (n : ℕ) :
    atCall target n (Cursor.root (FreeM.liftBind a next)) = false :=
  decide_eq_false fun hh => h (Option.some.inj hh.1)

/-- Below an answer to `target`, call `n + 1` of the node is call `n` of the subtree. -/
@[simp]
theorem atCall_down_self (target : P.A) {next : P.B target → FreeM P α} (n : ℕ)
    (answer : P.B target) (cursor : Cursor (next answer)) :
    atCall target (n + 1) (Cursor.down answer cursor) = atCall target n cursor := by
  change decide (head? cursor.residual = some target ∧
      TraceList.occurrences target
        (FreeMonoid.of (α := P.Idx) ⟨target, answer⟩ * cursor.trace) = n + 1) =
    decide (head? cursor.residual = some target ∧ TraceList.occurrences target cursor.trace = n)
  rw [TraceList.occurrences_cons_self]
  exact decide_eq_decide.2 (and_congr_right fun _ => Nat.succ_inj)

/-- Below an answer to another operation, the calls of `target` keep their indices. -/
theorem atCall_down_of_ne {a target : P.A} (h : a ≠ target) {next : P.B a → FreeM P α} (n : ℕ)
    (answer : P.B a) (cursor : Cursor (next answer)) :
    atCall target n (Cursor.down answer cursor) = atCall target n cursor := by
  change decide (head? cursor.residual = some target ∧
      TraceList.occurrences target (FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * cursor.trace) = n) =
    decide (head? cursor.residual = some target ∧ TraceList.occurrences target cursor.trace = n)
  rw [TraceList.occurrences_cons_of_ne h]

/-- At a cursor where `atCall target n` holds, the residual program starts with `target`. -/
theorem head?_residual_of_atCall {target : P.A} {n : ℕ} {program : FreeM P α}
    {cursor : Cursor program} (h : atCall target n cursor = true) :
    head? cursor.residual = some target :=
  (of_decide_eq_true h).1

/-- A cursor at which `atCall target n` holds has `n` calls of `target` before it. -/
theorem occurrences_trace_of_atCall {target : P.A} {n : ℕ} {program : FreeM P α}
    {cursor : Cursor program} (h : atCall target n cursor = true) :
    TraceList.occurrences target cursor.trace = n :=
  (of_decide_eq_true h).2

end Cursor

/-- A path stops before call `n` of `target` exactly when it holds more than `n` calls of
`target`. A path with fewer calls runs to its end. -/
theorem Path.head?_residual_cut_atCall_ne_none_iff [DecidableEq P.A] (target : P.A) :
    (n : ℕ) → (program : FreeM P α) → (path : Path program) →
      (head? (Path.cut program (Cursor.atCall target n) path).1.residual ≠ none ↔
        n < TraceList.occurrences target (Path.trace program path))
  | n, .pure x, _ => by
    simp [Path.cut, TraceList.occurrences_one]
  | n, .liftBind a next, ⟨answer, path⟩ => by
    by_cases h : a = target
    · subst h
      rw [Path.trace_liftBind, TraceList.occurrences_cons_self]
      cases n with
      | zero =>
        rw [Path.cut_of_stop (Cursor.atCall_root_self a next)]
        exact ⟨fun _ => Nat.succ_pos _, fun _ => Option.some_ne_none a⟩
      | succ n =>
        rw [Path.cut_of_not_stop (Cursor.atCall_root_self_succ a next n),
          show (fun c => Cursor.atCall a (n + 1) (Cursor.down answer c)) = Cursor.atCall a n from
            funext fun c => Cursor.atCall_down_self a n answer c, Nat.succ_lt_succ_iff]
        exact Path.head?_residual_cut_atCall_ne_none_iff a n (next answer) path
    · rw [Path.trace_liftBind, TraceList.occurrences_cons_of_ne h,
        Path.cut_of_not_stop (Cursor.atCall_root_of_ne h next n),
        show (fun c => Cursor.atCall target n (Cursor.down answer c)) = Cursor.atCall target n from
          funext fun c => Cursor.atCall_down_of_ne h n answer c]
      exact Path.head?_residual_cut_atCall_ne_none_iff target n (next answer) path

variable {program : FreeM P α}

/-- Once the path ends, a test requiring different answers always rejects the rerun. -/
theorem Path.Pointed.map_rerun_of_terminal {β : Type*} (p : Path.Pointed program)
    (h : head? p.1.residual = none) (f : Path.Forked program → β) (b : β)
    (hf : ∀ r, ¬ r.Diverges → f r = b) :
    FreeM.map f p.rerun = FreeM.pure b := by
  rcases p with ⟨⟨r, spine⟩, path⟩
  cases r using FreeM.rec with
  | pure x =>
    exact congrArg FreeM.pure (hf ⟨⟨.pure x, spine⟩, path, path⟩ id)
  | liftBind a next => contradiction

/-- Relabelling outputs leaves every cursor's trace and next request unchanged. Both
completions of a fork pull back to the same cursor in the original program. -/
theorem Path.Forked.exists_of_map {β : Type*} (f : α → β) (x : FreeM P α)
    (r : Path.Forked (x.map f)) :
    ∃ s : Path.Forked x, s.1.trace = r.1.trace ∧ head? s.1.residual = head? r.1.residual ∧
      f (output x s.fst) = output (x.map f) r.fst ∧
      f (output x s.snd) = output (x.map f) r.snd := by
  have ho : ∀ (t : FreeM P α) (p : Path (t.map f)),
      f (output t (Path.pullMap f t p)) = output (t.map f) p := by
    intro t
    induction t using FreeM.rec with
    | pure => exact fun _ => rfl
    | liftBind a next ih => exact fun ⟨b, p⟩ => ih b p
  induction x using FreeM.rec with
  | pure a => exact ⟨⟨Cursor.root _, PUnit.unit, PUnit.unit⟩, by
      rcases r with ⟨c, p, q⟩
      revert c p q
      refine Cursor.forall_pure_iff.mpr ?_
      exact fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  | liftBind a next ih =>
    rcases r with ⟨c, p, q⟩
    revert c p q
    refine Cursor.forall_liftBind_iff.mpr ⟨?_, ?_⟩
    · intro p q
      exact ⟨⟨Cursor.root _, Path.pullMap f _ p, Path.pullMap f _ q⟩, rfl, rfl,
        ho (.liftBind a next) p, ho (.liftBind a next) q⟩
    · intro b d p q
      obtain ⟨⟨c, i, j⟩, ht, hh, hi, hj⟩ := ih b ⟨d, p, q⟩
      exact ⟨⟨Cursor.down b c, i, j⟩, congrArg (FreeMonoid.of (α := P.Idx) ⟨a, b⟩ * ·) ht,
        hh, hi, hj⟩

end PFunctor.FreeM
