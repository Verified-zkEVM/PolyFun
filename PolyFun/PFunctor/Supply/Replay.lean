/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Supply.Sample
public import PolyFun.PFunctor.Free.Cursor.Stopping

/-!
# Replay from a trace prefix

A cursor stores a subtree together with evidence of how to reach it. Its trace suffices
to reach the same subtree again. `Supply.runOr_withPath_cursor` proves this as an
equality of programs, including the completed path and the remaining answer supply.
-/

public section

universe uA uB v w

namespace PFunctor

open FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v} {β : Type w}

section Prefix

variable [DecidableEq P.A]

namespace TraceList

/-- Collect the replies at each position in order, including repeated calls. -/
@[expose] def toSupply (log : TraceList P) : Supply P :=
  log.toList.foldr (fun e s => s.cons e.1 e.2) ∅

@[simp] theorem toSupply_one : toSupply (1 : TraceList P) = ∅ := rfl

theorem toSupply_cons (a : P.A) (b : P.B a) (log : TraceList P) :
    toSupply (FreeMonoid.of (α := P.Idx) ⟨a, b⟩ * log) = log.toSupply.cons a b := rfl

/-- The entire chronological prefix before occurrence `n` of `a`, or the whole
trace when the occurrence is absent. Occurrences start at zero. -/
@[expose] def beforeAt (log : TraceList P) (a : P.A) : ℕ → TraceList P :=
  go log.toList
where
  /-- Pass every event up to the selected one. -/
  go : List P.Idx → ℕ → TraceList P
    | [], _ => 1
    | e :: es, n =>
      if e.1 = a then
        match n with
        | 0 => 1
        | k + 1 => FreeMonoid.of e * go es k
      else FreeMonoid.of e * go es n

theorem beforeAt_cons (t : P.A) (b : P.B t) (log : TraceList P) (a : P.A) (n : ℕ) :
    beforeAt (FreeMonoid.of (α := P.Idx) ⟨t, b⟩ * log) a n =
      if t = a then
        match n with
        | 0 => 1
        | k + 1 => FreeMonoid.of (α := P.Idx) ⟨t, b⟩ * log.beforeAt a k
      else FreeMonoid.of (α := P.Idx) ⟨t, b⟩ * log.beforeAt a n := by
  change beforeAt.go a (⟨t, b⟩ :: log.toList) n = _
  cases n <;> rfl

/-- The prefix and the focused answer, when the selected occurrence exists. -/
@[expose] def beforeAt? (log : TraceList P) (a : P.A) (n : ℕ) :
    Option (TraceList P × P.B a) :=
  (log.getAt? a n).map (log.beforeAt a n, ·)

end TraceList

namespace Supply

/-- Changing the output leaves the unused answers intact. -/
theorem runOr_map (f : α → β) (x : FreeM P α) (s : Supply P) :
    runOr (FreeM.map f x) s = FreeM.map (Prod.map f id) (runOr x s) := by
  induction x using FreeM.rec generalizing s with
  | pure => rfl
  | liftBind a next ih =>
    cases h : s a with
    | nil =>
      rw [FreeM.map_liftBind, runOr_liftBind_of_nil _ h, runOr_liftBind_of_nil _ h,
        FreeM.map_liftBind]
      exact congrArg (FreeM.liftBind a) (funext fun b => ih b s)
    | cons b bs =>
      rw [FreeM.map_liftBind, runOr_liftBind_of_cons _ h, runOr_liftBind_of_cons _ h]
      exact ih b _

/-- Every call is live when the initial supply is empty. -/
@[simp] theorem map_fst_runOr_empty (x : FreeM P α) :
    FreeM.map Prod.fst (runOr x ∅) = x := by
  induction x using FreeM.rec with
  | pure => rfl
  | liftBind a next ih =>
    rw [runOr_liftBind_of_nil _ rfl, FreeM.map_liftBind]
    exact congrArg (FreeM.liftBind a) (funext ih)

/-- Replaying a cursor's prefix consumes exactly its recorded replies. The
subtree starts with the remaining supply, and its path plugs into the cursor. -/
theorem runOr_withPath_cursor {x : FreeM P α} (c : Cursor x) (s : Supply P) :
    runOr (withPath x) (c.trace.toSupply ++ s) =
      FreeM.map (Prod.map c.plug id) (runOr (withPath c.residual) s) := by
  rcases c with ⟨r, spine⟩
  induction spine with
  | root =>
    change runOr _ s = FreeM.map id _
    rw [FreeM.id_map]
  | @down a next r b tail ih =>
    let c : Cursor (next b) := ⟨r, tail⟩
    change runOr _ ((Cursor.down b c).trace.toSupply ++ s) = _
    rw [Cursor.trace_down, TraceList.toSupply_cons, ← cons_append, withPath_liftBind,
      runOr_liftBind_cons, runOr_map]
    rw [show c.trace = (⟨r, tail⟩ : Cursor (next b)).trace from rfl, ih, ← FreeM.comp_map]
    rfl

end Supply

end Prefix

namespace FreeM

variable [DecidableEq P.A] in
/-- Cutting a path at a numbered call and scanning its log pick the same prefix. -/
theorem Path.trace_cut_atCall (a : P.A) (n : ℕ) (x : FreeM P α) (p : Path x) :
    (Path.cut x (Cursor.atCall a n) p).1.trace = (Path.trace x p).beforeAt a n := by
  induction x using FreeM.rec generalizing n with
  | pure => rfl
  | liftBind t next ih =>
    rcases p with ⟨b, p⟩
    rw [Path.trace_liftBind]
    by_cases h : t = a
    · subst t
      cases n with
      | zero =>
        rw [Path.cut_of_stop (Cursor.atCall_root_self a next)]
        rw [TraceList.beforeAt_cons, ite_eq_left rfl]
        rfl
      | succ n =>
        rw [Path.cut_of_not_stop (Cursor.atCall_root_self_succ a next n),
          show (fun c => Cursor.atCall a (n + 1) (Cursor.down b c)) = Cursor.atCall a n from
            funext fun c => Cursor.atCall_down_self a n b c]
        simp only [Path.Pointed.down, Cursor.trace_down, ih b n p]
        rw [TraceList.beforeAt_cons, ite_eq_left rfl]
    · rw [Path.cut_of_not_stop (Cursor.atCall_root_of_ne h next n),
        show (fun c => Cursor.atCall a n (Cursor.down b c)) = Cursor.atCall a n from
          funext fun c => Cursor.atCall_down_of_ne h n b c]
      simp only [Path.Pointed.down, Cursor.trace_down, ih b n p]
      rw [TraceList.beforeAt_cons, ite_eq_right h]

/-- Erase a complete path to the output and the chronological record of replies. -/
@[expose] def pathRecord (x : FreeM P α) (p : Path x) : α × TraceList P :=
  (output x p, Path.trace x p)

/-- Record replies as they arrive, including every repeated request. -/
@[expose] def recordRun : FreeM P α → FreeM P (α × TraceList P)
  | .pure y => .pure (y, 1)
  | .liftBind a next => .liftBind a fun b =>
      FreeM.map (fun z => (z.1, FreeMonoid.of (α := P.Idx) ⟨a, b⟩ * z.2)) (recordRun (next b))

/-- Path erasure commutes with recording. -/
theorem map_pathRecord_withPath (x : FreeM P α) :
    FreeM.map (pathRecord x) (withPath x) = recordRun x := by
  induction x using FreeM.rec with
  | pure => rfl
  | liftBind a next ih =>
    rw [recordRun, withPath_liftBind, FreeM.map_liftBind]
    refine congrArg (FreeM.liftBind a) (funext fun b => ?_)
    rw [← ih b, ← FreeM.comp_map, ← FreeM.comp_map]
    rfl

/-- Projecting a result leaves the record untouched. -/
theorem recordRun_map (f : α → β) (x : FreeM P α) :
    recordRun (FreeM.map f x) = FreeM.map (Prod.map f id) (recordRun x) := by
  induction x using FreeM.rec with
  | pure => rfl
  | liftBind a next ih =>
    rw [FreeM.map_liftBind, recordRun, recordRun, FreeM.map_liftBind]
    refine congrArg (FreeM.liftBind a) (funext fun b => ?_)
    rw [ih, ← FreeM.comp_map, ← FreeM.comp_map]
    rfl

variable [DecidableEq P.A]

/-- Run from the root, using the recorded replies first and live calls afterwards. -/
@[expose] def replayFrom (x : FreeM P α) (log : TraceList P) : FreeM P (α × TraceList P) :=
  FreeM.map Prod.fst (Supply.runOr (recordRun x) log.toSupply)

/-- Replaying the recorded prefix yields exactly the cursor's completions. -/
theorem replayFrom_cursor {x : FreeM P α} (c : Cursor x) :
    replayFrom x c.trace = FreeM.map (fun p => pathRecord x (c.plug p)) (withPath c.residual) := by
  have h := Supply.runOr_withPath_cursor c ∅
  rw [show c.trace.toSupply ++ ∅ = c.trace.toSupply by ext; simp] at h
  rw [replayFrom, ← map_pathRecord_withPath, Supply.runOr_map, h,
    ← FreeM.comp_map, ← FreeM.comp_map]
  conv => rhs; rw [← Supply.map_fst_runOr_empty (withPath c.residual), ← FreeM.comp_map]
  rfl

theorem replayFrom_map (f : α → β) (x : FreeM P α) (log : TraceList P) :
    replayFrom (FreeM.map f x) log = FreeM.map (Prod.map f id) (replayFrom x log) := by
  rw [replayFrom, replayFrom, recordRun_map, Supply.runOr_map,
    ← FreeM.comp_map, ← FreeM.comp_map]
  rfl

/-- At a cut, the two answers can be compared in the erased traces. A cut
at a leaf gives identical traces. -/
theorem Cursor.diverges_iff_getAt?_ne {x : FreeM P α} (c : Cursor x)
    (a : P.A) (n : ℕ) (h : Cursor.atCall a n c = true ∨ head? c.residual = none)
    (p q : Path c.residual) :
    Path.Forked.Diverges (program := x) ⟨c, p, q⟩ ↔
      (Path.trace x (c.plug p)).getAt? a n ≠ (Path.trace x (c.plug q)).getAt? a n := by
  rw [Cursor.trace_plug, Cursor.trace_plug]
  rcases c with ⟨r, spine⟩
  match r, spine with
  | .pure _, _ => simp [Path.Forked.Diverges]
  | .liftBind t next, spine =>
    have hh := h.resolve_right (Option.some_ne_none t)
    have ht : t = a := Option.some.inj (Cursor.head?_residual_of_atCall hh)
    subst t
    rcases p with ⟨b, s⟩
    rcases q with ⟨d, u⟩
    rw [← Cursor.occurrences_trace_of_atCall hh, Path.trace_liftBind, Path.trace_liftBind,
      TraceList.getAt?_mul_self_occurrences, TraceList.getAt?_mul_self_occurrences]
    change b ≠ d ↔ some b ≠ some d
    simp

variable {ι : Type*} [DecidableEq ι] [∀ a, DecidableEq (P.B a)]

/-- Replay the selected numbered call from the first record. Both results must
select the same index, and the two replies there must differ. A missing call
fails without running a second time. -/
@[expose] def forkByTrace (x : FreeM P α) (choose : α → Option ι)
    (a : P.A) (index : ι → ℕ) : FreeM P (Option (α × α)) :=
  (recordRun x).bind fun first =>
    match choose first.1 with
    | none => .pure none
    | some i =>
      match first.2.beforeAt? a (index i) with
      | none => .pure none
      | some (log, b) =>
        FreeM.map (fun second =>
          if some b ≠ second.2.getAt? a (index i) ∧ choose second.1 = some i then
            some (first.1, second.1) else none) (replayFrom x log)

/-- Erase a pair of paths after checking divergence and the second selection.
The first selection is supplied by `forkBy`. -/
@[expose] def selectedPair (x : FreeM P α) (choose : α → Option ι)
    (r : ι × Path.Forked x) : Option (α × α) :=
  if r.2.Diverges ∧ choose (output x r.2.snd) = some r.1 then
    some (output x r.2.fst, output x r.2.snd) else none

/-- Running from the root with the prefix recorded by the first run performs
the same live calls and returns the same pairs as replaying the chosen cursor. -/
theorem forkByTrace_eq_forkBy (x : FreeM P α) (choose : α → Option ι)
    (a : P.A) (index : ι → ℕ) :
    forkByTrace x choose a index =
      FreeM.map (fun r => r.bind (selectedPair x choose))
        (forkBy x choose fun i => Cursor.atCall a (index i)) := by
  rw [forkByTrace, ← map_pathRecord_withPath, FreeM.bind_map, forkBy, FreeM.map_bind]
  refine congrArg (FreeM.bind (withPath x)) (funext fun p => ?_)
  dsimp only [pathRecord, Function.comp_apply]
  cases choose (output x p) with
  | none => rfl
  | some i =>
    dsimp only
    rw [← FreeM.comp_map, TraceList.beforeAt?]
    cases he : (Path.trace x p).getAt? a (index i) with
    | none =>
      have ht : head? (Path.cut x (Cursor.atCall a (index i)) p).1.residual = none := by
        by_contra hn
        have := (TraceList.getAt?_isSome_iff_lt_occurrences _ _ _).2
          ((Path.head?_residual_cut_atCall_ne_none_iff a _ _ _).1 hn)
        simp [he] at this
      symm
      apply Path.Pointed.map_rerun_of_terminal _ ht
      intro r hr
      simp [selectedPair, hr]
    | some b =>
      simp only [Option.map_some, ← Path.trace_cut_atCall, replayFrom_cursor,
        Path.Pointed.rerun, ← FreeM.comp_map]
      congr 1
      funext q
      let cut := Path.cut x (Cursor.atCall a (index i)) p
      have hd := Cursor.diverges_iff_getAt?_ne cut.1 a (index i)
        (Path.stop_cut_or_head?_residual_cut _ _ _) cut.2 q
      have hp : cut.1.plug cut.2 = p := Path.toPath_cut x _ p
      rw [hp, he] at hd
      dsimp only [cut] at hd hp
      simp only [Function.comp_apply, Option.bind_some, selectedPair, pathRecord,
        Path.Forked.fst, Path.Forked.snd, hp, hd]

/-- A projection that retains the selector commutes with the entire fork. -/
theorem forkByTrace_map (f : α → β) (x : FreeM P α) (choose : β → Option ι)
    (a : P.A) (index : ι → ℕ) :
    forkByTrace (FreeM.map f x) choose a index =
      FreeM.map (Option.map (Prod.map f f)) (forkByTrace x (choose ∘ f) a index) := by
  rw [forkByTrace, recordRun_map, FreeM.bind_map, forkByTrace, FreeM.map_bind]
  refine congrArg (FreeM.bind (recordRun x)) (funext fun z => ?_)
  dsimp only [Function.comp_apply, Prod.map, id]
  cases choose (f z.1) with
  | none => rfl
  | some i =>
    dsimp only
    cases z.2.beforeAt? a (index i) with
    | none => rfl
    | some pair =>
      dsimp only
      rw [replayFrom_map, ← FreeM.comp_map, ← FreeM.comp_map]
      congr 1
      funext q
      simp [apply_ite]

end FreeM

end PFunctor
