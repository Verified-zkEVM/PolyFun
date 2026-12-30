/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Supply
public import PolyFun.PFunctor.Free.Path.Execution
public import PolyFun.PFunctor.Trace

/-!
# What a run against a supply reads

`PFunctor.Supply.run` executes a program against a positional answer supply.
`PFunctor.Supply.runPath` performs the same execution and returns the typed `FreeM.Path` it
selected in place of the result. This lets a run be compared with structures indexed by paths, such
as cursors, occurrence contexts and `PFunctor.FreeM.Cursor.ForkView`.

The key fact is that a supply determines the trace positionally: the answer a successful run
takes at the `n`-th occurrence of a position is the supply's `n`-th answer there. Substituting an
answer in the supply therefore substitutes an answer at one occurrence of the executed trace. This
makes
`Supply.setAt` a way to rewind a run rather than an arbitrary edit. The answers at other
occurrences stay the same. This is the shared-prefix property that `FreeM.Cursor.ForkView` gets
by construction from keeping its occurrence context.

## Main definitions

* `PFunctor.Supply.runPath`: run a program against a supply and keep the selected path.

## Main statements

* `PFunctor.Supply.run_eq_map_runPath`: `run` maps a successful path to its leaf result and
  keeps the remaining supply.
* `PFunctor.Supply.apply_eq_drop_occurrences`: after a successful run, the remaining supply
  at each position is its list with one answer dropped per trace event there.
* `PFunctor.Supply.getAt?_trace_runPath`: each reached occurrence in a successful run reads
  the answer at the corresponding index in the supply.
* `PFunctor.Supply.getAt?_trace_runPath_setAt`: a successful run after substitution reads the
  replacement if it visits the edited occurrence.
* `PFunctor.Supply.getAt?_trace_runPath_setAt_of_ne`: the edited run reads the original answer
  at other indices it reaches at the edited position, provided the run succeeds.
* `PFunctor.Supply.getAt?_trace_runPath_setAt_of_pos_ne`: a successful edited run reads the
  original answer at every occurrence it reaches at other positions.
-/

@[expose] public section

universe uA uB v

namespace PFunctor

namespace Supply

/- The generator equations in `apply_eq_drop_occurrences` and `getAt?_trace_runPath`
reconstruct dependent position/answer pairs. Keep `Idx` visible for those fibers
until an upstream constructor API avoids mixing its name with the Sigma carrier. -/
attribute [local implicit_reducible] PFunctor.Idx

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-! ### Running for a path -/

variable [DecidableEq P.A]

/-- Run a program against a supply, retaining the typed path the answers selected. -/
def runPath : (program : FreeM P α) → Supply P → Option (FreeM.Path program × Supply P)
  | .pure _, s => some (⟨⟩, s)
  | .liftBind a next, s =>
      match s a with
      | [] => none
      | u :: us =>
          (runPath (next u) (Function.update s a us)).map fun r => (⟨u, r.1⟩, r.2)

@[simp] lemma runPath_pure (x : α) (s : Supply P) :
    runPath (pure x : FreeM P α) s = some (⟨⟩, s) := rfl

lemma runPath_liftBind_of_nil {a : P.A} (next : P.B a → FreeM P α) {s : Supply P} (hs : s a = []) :
    runPath (FreeM.liftBind a next) s = none := by
  rw [runPath, hs]

lemma runPath_liftBind_of_cons {a : P.A} (next : P.B a → FreeM P α) {s : Supply P} {u : P.B a}
    {us : List (P.B a)} (hs : s a = u :: us) :
    runPath (FreeM.liftBind a next) s
      = (runPath (next u) (s.update a us)).map fun r => (⟨u, r.1⟩, r.2) := by
  rw [runPath, hs, update]

/-- **`run` is `runPath` with the path forgotten.** Reading the leaf off the selected path recovers
exactly the value the plain run returns, so every statement about `runPath` is a statement about
`run`. -/
theorem run_eq_map_runPath : ∀ (program : FreeM P α) (s : Supply P),
    run program s = (runPath program s).map fun r => (FreeM.output program r.1, r.2)
  | .pure _, _ => rfl
  | .liftBind a next, s => by
      cases hs : s a with
      | nil => rw [run_liftBind_of_nil next hs, runPath_liftBind_of_nil next hs]; rfl
      | cons u us =>
          rw [run_liftBind_of_cons next hs, runPath_liftBind_of_cons next hs,
            run_eq_map_runPath (next u) (s.update a us), Option.map_map]
          rfl

/-! ### What the run consumed -/

/-- **A run leaves behind exactly what it did not read.** At every position, the remaining supply
is that position's list with one answer dropped per event the executed trace has there. -/
theorem apply_eq_drop_occurrences : ∀ (program : FreeM P α) {s s' : Supply P}
    {path : FreeM.Path program}, runPath program s = some (path, s') → ∀ b : P.A,
      s' b = (s b).drop (TraceList.occurrences b (FreeM.Path.trace program path))
  | .pure _, _, _, _, rfl, _ => rfl
  | .liftBind a next, s, s', path, h, b => by
      cases hs : s a with
      | nil => rw [runPath_liftBind_of_nil next hs] at h; simp at h
      | cons u us =>
          rw [runPath_liftBind_of_cons next hs, Option.map_eq_some_iff] at h
          obtain ⟨⟨tail, s''⟩, hrec, ⟨⟩⟩ := h
          refine (apply_eq_drop_occurrences (next u) hrec b).trans ?_
          rw [FreeM.Path.trace_liftBind, TraceList.occurrences_of_mul]
          by_cases hb : b = a
          · subst hb; simp [hs]
          · simp [hb, Ne.symm hb]

/-- At every occurrence reached by a successful run, looking up the answer in the trace gives
the answer from the same position and index in the supply. -/
theorem getAt?_trace_runPath (program : FreeM P α) : ∀ (b : P.A) (n : Nat) (s s' : Supply P)
    (path : FreeM.Path program), runPath program s = some (path, s') →
      n < TraceList.occurrences b (FreeM.Path.trace program path) →
        TraceList.getAt? (FreeM.Path.trace program path) b n = (s b)[n]? := by
  intro b n s s' path h hn
  match program with
  | .pure _ => exact absurd hn (Nat.not_lt_zero n)
  | .liftBind a next =>
      cases hs : s a with
      | nil => rw [runPath_liftBind_of_nil next hs] at h; simp at h
      | cons u us =>
          rw [runPath_liftBind_of_cons next hs, Option.map_eq_some_iff] at h
          obtain ⟨⟨tail, s''⟩, hrec, ⟨⟩⟩ := h
          rw [FreeM.Path.trace_liftBind, TraceList.occurrences_of_mul] at hn
          rw [FreeM.Path.trace_liftBind, TraceList.getAt?_of_mul]
          by_cases hb : a = b
          · subst hb
            cases n with
            | zero => simp [hs]
            | succ n =>
                have hih := getAt?_trace_runPath (next u) a n _ s'' tail hrec (by simpa using hn)
                simp [hih, hs]
          · have hih := getAt?_trace_runPath (next u) b n _ s'' tail hrec (by simpa [hb] using hn)
            simp [hih, hb, Ne.symm hb]

/-- A run never reads more answers at a position than the supply offers there. -/
theorem occurrences_le_length {program : FreeM P α} {s s' : Supply P} {path : FreeM.Path program}
    (h : runPath program s = some (path, s')) (b : P.A) :
    TraceList.occurrences b (FreeM.Path.trace program path) ≤ (s b).length := by
  by_contra! hlt
  have hsome := (TraceList.getAt?_isSome_iff_lt_occurrences _ b _).mpr hlt
  simp [getAt?_trace_runPath program b _ s s' path h hlt] at hsome

/-- The run's consumption, as a length. -/
theorem length_add_occurrences {program : FreeM P α} {s s' : Supply P} {path : FreeM.Path program}
    (h : runPath program s = some (path, s')) (b : P.A) :
    (s' b).length + TraceList.occurrences b (FreeM.Path.trace program path) = (s b).length := by
  rw [apply_eq_drop_occurrences program h b, List.length_drop,
    Nat.sub_add_cancel (occurrences_le_length h b)]

/-! ### Substitution is substitution at an occurrence -/

variable {program : FreeM P α} {s s' : Supply P} {a : P.A} {n : Nat} {u : P.B a}

/-- If the run succeeds on the edited supply and reaches index `n` at position `a`, its trace
records the substituted answer there. -/
theorem getAt?_trace_runPath_setAt {path : FreeM.Path program}
    (h : runPath program (s.setAt a n u) = some (path, s'))
    (hocc : n < TraceList.occurrences a (FreeM.Path.trace program path)) :
    TraceList.getAt? (FreeM.Path.trace program path) a n = some u := by
  have hn : n < (s a).length := by simpa using hocc.trans_le (occurrences_le_length h a)
  rw [getAt?_trace_runPath program a n _ s' path h hocc, getElem?_setAt_self s a u hn]

/-- At each other index reached at the edited position, a successful run on the edited supply
reads the corresponding answer from the original supply. -/
theorem getAt?_trace_runPath_setAt_of_ne {m : Nat} (hm : m ≠ n) {path : FreeM.Path program}
    (h : runPath program (s.setAt a n u) = some (path, s'))
    (hocc : m < TraceList.occurrences a (FreeM.Path.trace program path)) :
    TraceList.getAt? (FreeM.Path.trace program path) a m = (s a)[m]? := by
  rw [getAt?_trace_runPath program a m _ s' path h hocc, setAt_apply_self,
    List.getElem?_set_ne (Ne.symm hm)]

/-- At each occurrence reached at a different position, a successful run on the edited supply
reads the corresponding answer from the original supply. -/
theorem getAt?_trace_runPath_setAt_of_pos_ne {b : P.A} (hb : b ≠ a) {m : Nat}
    {path : FreeM.Path program} (h : runPath program (s.setAt a n u) = some (path, s'))
    (hocc : m < TraceList.occurrences b (FreeM.Path.trace program path)) :
    TraceList.getAt? (FreeM.Path.trace program path) b m = (s b)[m]? := by
  rw [getAt?_trace_runPath program b m _ s' path h hocc, setAt_apply_of_ne _ _ _ _ hb]

end Supply

end PFunctor
