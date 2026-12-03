/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Loop
public import PolyFun.Realizability.PolyRunClosure

/-!
# Loops over lists

This file gives polynomial runs of a monadic fold, `List.foldlM`, and of a monadic search that
stops at the first success, `List.findSomeM?`, over a list computed from the input. Each step is
a polynomial run that may make calls. Both are `PolyRun.loop`, in
`PolyFun/Realizability/Loop.lean`, on a body built from `PolyRun.branch`, `PolyRun.ofFn`,
`PolyRun.precomp`, `PolyRun.withInput` and `PolyRun.mapResult`, defined in
`PolyFun/Realizability/PolyRunClosure.lean`.

A step class need not represent lists. `StepClass.IsListRep elemRep listRep` states what the loops
need of a list representation: an admissible case analysis into the empty list or a head and a
tail, and a size that grows with each element. The second makes every suffix of a list no larger
than the list, and the length of a list at most its size.

The loop makes the call `tick` after each iteration that continues, so the programs that the runs
implement make that call after each step of the fold and after each failed step of the search.

## Main definitions

* `PFunctor.StepClass.IsListRep`: a list representation with an admissible case analysis and sizes
  that grow with each element.
* `PFunctor.DynSystem.DynComputation.PolyRun.foldlM`: the polynomial run of a monadic left fold.
* `PFunctor.DynSystem.DynComputation.PolyRun.findSomeM?`: the polynomial run of a monadic search
  for the first step that returns a value.

## Main statements

* `PFunctor.DynSystem.DynComputation.PolyRun.implements_foldlM`: the fold's run implements
  `List.foldlM` with a call to `tick` after each step.
* `PFunctor.DynSystem.DynComputation.PolyRun.implements_findSomeM?`: the search's run implements
  `List.findSomeM?` with a call to `tick` after each failed step.
-/

@[expose] public section

universe u v

namespace PFunctor

namespace StepClass

variable {C : StepClass.{u, v}} [P : C.HasProd] [S : C.HasSum] [C.HasSize] {ε : Type u}

/-- `listRep` represents lists of values represented by `elemRep`, for loops over lists. The case
analysis that returns an empty list on the left, and the head and the tail of a nonempty list on
the right, is admissible. Each element adds to the size of a list. -/
structure IsListRep (elemRep : C.Str ε) (listRep : C.Str (List ε)) : Prop where
  /-- The case analysis into the empty list or a head and a tail is admissible. -/
  cases_mem : C.Hom listRep (S.sum listRep (P.prod elemRep listRep))
    fun list ↦ list.head?.elim (Sum.inl list) fun head ↦ Sum.inr (head, list.tail)
  /-- A list is larger than its tail. -/
  size_lt_size_cons : ∀ head tail, HasSize.size listRep tail < HasSize.size listRep (head :: tail)

namespace IsListRep

variable {elemRep : C.Str ε} {listRep : C.Str (List ε)}

/-- A suffix of a list is no larger than the list. -/
theorem size_le_of_isSuffix (h : IsListRep elemRep listRep) {list suffix : List ε}
    (hsuffix : suffix <:+ list) : HasSize.size listRep suffix ≤ HasSize.size listRep list := by
  obtain ⟨front, rfl⟩ := hsuffix
  induction front with
  | nil => exact le_rfl
  | cons head front ih => exact ih.trans (h.size_lt_size_cons head (front ++ suffix)).le

/-- The length of a list is at most its size. -/
theorem length_le_size (h : IsListRep elemRep listRep) (list : List ε) :
    list.length ≤ HasSize.size listRep list := by
  induction list with
  | nil => exact Nat.zero_le _
  | cons head tail ih => exact Nat.succ_le_of_lt (ih.trans_lt (h.size_lt_size_cons head tail))

end IsListRep

end StepClass

namespace DynSystem.DynComputation

open StepClass

variable {p : PFunctor.{u, u}} {α β : Type u} {C : StepClass.{u, v}} [P : C.HasProd]
  [S : C.HasSum] [C.HasSize] {bd : Boundary C p α β} {allows : ∀ position, p.B position → Prop}
  {tick : p.A} {ε : Type u} {elemRep : C.Str ε} {listRep : C.Str (List ε)}

namespace PolyRun

/-! ## Returns of the loop bodies -/

/-- Every allowed return of a program satisfies the trivial postcondition. -/
private theorem wpFold_demonicUnder_true {γ : Type u} (x : FreeM p γ) :
    FreeM.wpFold (OpSpec.demonicUnder allows) x fun _ ↦ True := by
  induction x with
  | pure _ => trivial
  | lift_bind _ _ ih => exact fun direction _ ↦ ih direction

/-- Each iteration of a fold keeps the tail a suffix of the input list and the accumulator in the
invariant at the tail, and shortens the rest of the list. -/
theorem wpFold_foldlMBody {list : α → List ε} {invariant : α → β → List ε → Prop}
    {step : β × ε → FreeM p β}
    (invariant_step : ∀ input acc head tail, head :: tail <:+ list input →
      invariant input acc (head :: tail) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step (acc, head))
          fun acc' ↦ invariant input acc' tail)
    (input : α) (state : β × List ε)
    (hstate : state.2 <:+ list input ∧ invariant input state.1 state.2) :
    FreeM.wpFold (OpSpec.demonicUnder allows)
      (state.2.head?.elim (FreeM.pure (Sum.inr state.1)) fun head ↦
        FreeM.map (fun acc ↦ Sum.inl (acc, state.2.tail)) (step (state.1, head)))
      (Sum.elim (fun next ↦ (next.2 <:+ list input ∧ invariant input next.1 next.2) ∧
        next.2.length < state.2.length) fun _ ↦ True) := by
  rcases state with ⟨acc, _ | ⟨head, tail⟩⟩
  · trivial
  · refine (FreeM.wpFold_map _ _ _ _).mpr (FreeM.wpFold_mono (OpSpec.demonicUnder_mono allows) _
      (fun acc' hacc' ↦ ⟨⟨(List.suffix_cons head tail).trans hstate.1, hacc'⟩,
        Nat.lt_succ_self _⟩)
      (invariant_step input acc head tail hstate.1 hstate.2))

/-- Each iteration of a search that continues hands back a shorter suffix of the input list. -/
theorem wpFold_findSomeMBody {list : α → List ε} {step : ε → FreeM p (Option β)} (input : α)
    (rest : List ε) (hrest : rest <:+ list input) :
    FreeM.wpFold (OpSpec.demonicUnder allows)
      (rest.head?.elim (FreeM.pure (Sum.inr none)) fun head ↦
        FreeM.map (fun found ↦ found.elim (Sum.inl rest.tail) fun value ↦ Sum.inr (some value))
          (step head))
      (Sum.elim (fun next ↦ next <:+ list input ∧ next.length < rest.length) fun _ ↦ True) := by
  rcases rest with _ | ⟨head, tail⟩
  · trivial
  · refine (FreeM.wpFold_map _ _ _ _).mpr (FreeM.wpFold_mono (OpSpec.demonicUnder_mono allows) _
      (fun found _ ↦ ?_) (wpFold_demonicUnder_true (step head)))
    rcases found with _ | _
    · exact ⟨(List.suffix_cons head tail).trans hrest, Nat.lt_succ_self _⟩
    · trivial

/-! ## Case analyses of the loop states -/

omit [C.HasSize] in
/-- The step of a fold hands back the new accumulator with the tail. -/
theorem foldlNext_mem :
    C.Hom (P.prod bd.out (P.prod (P.prod bd.out elemRep) listRep))
      (S.sum (P.prod bd.out listRep) bd.out) fun result ↦ Sum.inl (result.1, result.2.2) :=
  C.comp_mem
    (P.pair_mem (P.fst_mem bd.out (P.prod (P.prod bd.out elemRep) listRep))
      (C.comp_mem (P.snd_mem bd.out (P.prod (P.prod bd.out elemRep) listRep))
        (P.snd_mem (P.prod bd.out elemRep) listRep)))
    (S.inl_mem (P.prod bd.out listRep) bd.out)

variable [C.IsDistributive]

/-- The case analysis of a fold's loop state: the accumulator when the list is empty, and the
accumulator paired with the head, and the tail, otherwise. -/
theorem foldlTest_mem (hrep : IsListRep elemRep listRep) :
    C.Hom (P.prod bd.out listRep) (S.sum bd.out (P.prod (P.prod bd.out elemRep) listRep))
      fun state ↦ state.2.head?.elim (Sum.inl state.1)
        fun head ↦ Sum.inr ((state.1, head), state.2.tail) :=
  (C.comp_mem
    (IsDistributive.withInput_mem (C.comp_mem (P.snd_mem bd.out listRep) hrep.cases_mem))
    (S.elim_mem
      (C.comp_mem
        (C.comp_mem (P.snd_mem listRep (P.prod bd.out listRep)) (P.fst_mem bd.out listRep))
        (S.inl_mem bd.out (P.prod (P.prod bd.out elemRep) listRep)))
      (C.comp_mem
        (P.pair_mem
          (P.pair_mem
            (C.comp_mem (P.snd_mem (P.prod elemRep listRep) (P.prod bd.out listRep))
              (P.fst_mem bd.out listRep))
            (C.comp_mem (P.fst_mem (P.prod elemRep listRep) (P.prod bd.out listRep))
              (P.fst_mem elemRep listRep)))
          (C.comp_mem (P.fst_mem (P.prod elemRep listRep) (P.prod bd.out listRep))
            (P.snd_mem elemRep listRep)))
        (S.inr_mem bd.out (P.prod (P.prod bd.out elemRep) listRep))))).congr
    fun state ↦ by rcases state with ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

variable [O : C.HasOption]

omit [C.HasSize] in
/-- The case analysis of a search's result and the rest of the list: the tail when the step found
nothing, and the found value otherwise. -/
theorem findTest_mem
    (hfound : C.Hom (O.option bd.out) (S.sum (O.option bd.out) bd.out)
      fun found ↦ found.elim (Sum.inl found) Sum.inr) :
    C.Hom (P.prod (O.option bd.out) (P.prod elemRep listRep))
      (S.sum listRep (O.option bd.out))
      fun result ↦ result.1.elim (Sum.inl result.2.2) fun value ↦ Sum.inr (some value) :=
  (C.comp_mem (P.map_mem hfound (C.id_mem (P.prod elemRep listRep)))
    (IsDistributive.elimCtx_mem
      (C.comp_mem
        (C.comp_mem (P.snd_mem (O.option bd.out) (P.prod elemRep listRep))
          (P.snd_mem elemRep listRep))
        (S.inl_mem listRep (O.option bd.out)))
      (C.comp_mem (C.comp_mem (P.fst_mem bd.out (P.prod elemRep listRep)) (O.some_mem bd.out))
        (S.inr_mem listRep (O.option bd.out))))).congr
    fun result ↦ by rcases result with ⟨_ | _, _⟩ <;> rfl

variable [C.IsPolySize]

omit [C.IsDistributive] in
/-- The loop states of a fold have size polynomial in the input. -/
theorem exists_size_foldlM_state_le (hrep : IsListRep elemRep listRep) {list : α → List ε}
    (hlist : C.Hom bd.input listRep list) (invariant : α → β → List ε → Prop)
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input acc rest, invariant input acc rest → HasSize.size bd.out acc ≤ bound input) :
    ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input (state : β × List ε), state.2 <:+ list input ∧ invariant input state.1 state.2 →
        HasSize.size (P.prod bd.out listRep) state ≤ bound input := by
  obtain ⟨accBound, haccPoly, hacc⟩ := invariant_le
  obtain ⟨c, d, hpair⟩ := IsPolySize.size_prod_le bd.out listRep
  refine ⟨fun input ↦ c * (accBound input + HasSize.size listRep (list input) + 1) ^ d,
    (haccPoly.add hlist.isPolyBounded_size).mul_succ_pow c d, fun input state hstate ↦ ?_⟩
  refine (hpair state.1 state.2).trans ?_
  dsimp only
  gcongr
  · exact hacc input state.1 state.2 hstate.2
  · exact hrep.size_le_of_isSuffix hstate.1

variable [DecidableEq p.A]

/-! ## Folds -/

section FoldlM

/-- The body of a fold, on the loop state of an accumulator and the rest of the list. On an empty
list it returns the accumulator. Otherwise it runs the step `R` on the accumulator and the head,
and hands back the new accumulator with the tail. -/
noncomputable def foldlMBody (hrep : IsListRep elemRep listRep)
    (R : PolyRun C (bd.withInput (P.prod bd.out elemRep)) allows) :
    PolyRun C ((bd.withInput (P.prod bd.out listRep)).withOut
      (S.sum (P.prod bd.out listRep) bd.out)) allows :=
  (ofFn (bd := (bd.withInput bd.out).withOut (S.sum (P.prod bd.out listRep) bd.out))
    (S.inr_mem (P.prod bd.out listRep) bd.out)).branch
    (inputRep := P.prod (P.prod bd.out elemRep) listRep)
    ((R.precomp (P.fst_mem (P.prod bd.out elemRep) listRep)).withInput.mapResult foldlNext_mem)
    (foldlTest_mem hrep)

/-- The body of a fold returns the accumulator at an empty list, and otherwise runs the step on the
accumulator and the head and hands back its result with the tail. -/
theorem implements_foldlMBody (hrep : IsListRep elemRep listRep)
    (R : PolyRun C (bd.withInput (P.prod bd.out elemRep)) allows) {step : β × ε → FreeM p β}
    (hstep : R.machine.Implements step) :
    (foldlMBody hrep R).machine.Implements fun state ↦
      state.2.head?.elim (FreeM.pure (Sum.inr state.1)) fun head ↦
        FreeM.map (fun acc ↦ Sum.inl (acc, state.2.tail)) (step (state.1, head)) := by
  have h := implements_branch (allows := allows)
    (ofFn (bd := (bd.withInput bd.out).withOut (S.sum (P.prod bd.out listRep) bd.out))
      (S.inr_mem (P.prod bd.out listRep) bd.out))
    ((R.precomp (P.fst_mem (P.prod bd.out elemRep) listRep)).withInput.mapResult foldlNext_mem)
    (foldlTest_mem hrep) (implements_ofFn _)
    (implements_mapResult _ _ (implements_withInput _ (implements_precomp _ _ hstep)))
  intro state
  refine (h state).trans ?_
  rcases state with ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · exact congrArg FreeM.toResumption (FreeM.map_map _ _ _)

variable (hrep : IsListRep elemRep listRep)
  (R : PolyRun C (bd.withInput (P.prod bd.out elemRep)) allows) {step : β × ε → FreeM p β}
  (hstep : R.machine.Implements step) (htick : C.Hom (P.prod bd.out listRep) bd.pos fun _ ↦ tick)
  (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx) {init : α → β}
  (hinit : C.Hom bd.input bd.out init) {list : α → List ε} (hlist : C.Hom bd.input listRep list)
  (invariant : α → β → List ε → Prop)
  (invariant_init : ∀ input, invariant input (init input) (list input))
  (invariant_step : ∀ input acc head tail, head :: tail <:+ list input →
    invariant input acc (head :: tail) →
      FreeM.wpFold (OpSpec.demonicUnder allows) (step (acc, head))
        fun acc' ↦ invariant input acc' tail)
  (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
    ∀ input acc rest, invariant input acc rest → HasSize.size bd.out acc ≤ bound input)

/-- The polynomial run of a monadic left fold over the list `list input`, from the accumulator
`init input`, with the step run `R`, which implements `step`. The run is `PolyRun.loop` on
`foldlMBody`, whose loop state is the accumulator and the rest of the list, and it makes the call
`tick` after each step.

`invariant input acc rest` relates the accumulator to the rest of the list, and bounds it. It holds
of `init input` and `list input`. A step from an accumulator in it at a suffix `head :: tail` of
the list returns, along allowed answers, only accumulators in it at `tail`. It bounds the size of
an accumulator by a polynomial in the size of the input. Without it the accumulator could grow at
each step, and the space would not be polynomial. -/
noncomputable def foldlM : PolyRun C bd allows :=
  loop (implements_foldlMBody hrep R hstep) htick htag (P.pair_mem hinit hlist)
    (fun input state ↦ state.2 <:+ list input ∧ invariant input state.1 state.2)
    (fun input ↦ ⟨List.suffix_refl _, invariant_init input⟩) (fun state ↦ state.2.length)
    (wpFold_foldlMBody invariant_step)
    (exists_size_foldlM_state_le hrep hlist invariant invariant_le)
    (hlist.isPolyBounded_size.mono fun input ↦ hrep.length_le_size (list input))

/-- The run of a fold implements `List.foldlM` over `list input` from `init input`, with a call to
`tick` after each step. -/
theorem implements_foldlM :
    (foldlM hrep R hstep htick htag hinit hlist invariant invariant_init invariant_step
      invariant_le).machine.Implements fun input ↦
        (list input).foldlM (fun acc head ↦ (step (acc, head)).bind fun acc' ↦
          (FreeM.lift tick).bind fun _ ↦ FreeM.pure acc') (init input) := by
  refine implements_loop (implements_foldlMBody hrep R hstep) htick htag (P.pair_mem hinit hlist)
    _ _ _ (wpFold_foldlMBody invariant_step)
    (exists_size_foldlM_state_le hrep hlist invariant invariant_le) _
    (program := fun state ↦ state.2.foldlM (fun acc head ↦ (step (acc, head)).bind fun acc' ↦
      (FreeM.lift tick).bind fun _ ↦ FreeM.pure acc') state.1) ?_
  rintro ⟨acc, _ | ⟨head, tail⟩⟩
  · rfl
  · change ((step (acc, head)).bind _).bind _ = (FreeM.map _ (step (acc, head))).bind _
    rw [FreeM.bind_map, FreeM.bind_assoc]
    refine congrArg (FreeM.bind (step (acc, head))) (funext fun acc' ↦ ?_)
    exact FreeM.liftBind_bind tick _ _

end FoldlM

/-! ## Searches -/

section FindSomeM

/-- The body of a search, on the rest of the list. On an empty list it returns `none`. Otherwise it
runs the step `R` on the head, returns `some value` when the step returns `some value`, and hands
back the tail when the step returns `none`. -/
noncomputable def findSomeMBody (hrep : IsListRep elemRep listRep)
    (hfound : C.Hom (O.option bd.out) (S.sum (O.option bd.out) bd.out)
      fun found ↦ found.elim (Sum.inl found) Sum.inr)
    (R : PolyRun C ((bd.withInput elemRep).withOut (O.option bd.out)) allows) :
    PolyRun C ((bd.withInput listRep).withOut (S.sum listRep (O.option bd.out))) allows :=
  (ofFn (bd := (bd.withInput listRep).withOut (S.sum listRep (O.option bd.out)))
    (C.comp_mem (O.none_mem listRep bd.out) (S.inr_mem listRep (O.option bd.out)))).branch
    (inputRep := P.prod elemRep listRep)
    ((R.precomp (P.fst_mem elemRep listRep)).withInput.mapResult (findTest_mem hfound))
    hrep.cases_mem

/-- The body of a search returns `none` at an empty list, and otherwise runs the step on the head
and returns its value or hands back the tail. -/
theorem implements_findSomeMBody (hrep : IsListRep elemRep listRep)
    (hfound : C.Hom (O.option bd.out) (S.sum (O.option bd.out) bd.out)
      fun found ↦ found.elim (Sum.inl found) Sum.inr)
    (R : PolyRun C ((bd.withInput elemRep).withOut (O.option bd.out)) allows)
    {step : ε → FreeM p (Option β)} (hstep : R.machine.Implements step) :
    (findSomeMBody hrep hfound R).machine.Implements fun list ↦
      list.head?.elim (FreeM.pure (Sum.inr none)) fun head ↦
        FreeM.map (fun found ↦ found.elim (Sum.inl list.tail) fun value ↦ Sum.inr (some value))
          (step head) := by
  have h := implements_branch (allows := allows)
    (ofFn (bd := (bd.withInput listRep).withOut (S.sum listRep (O.option bd.out)))
      (C.comp_mem (O.none_mem listRep bd.out) (S.inr_mem listRep (O.option bd.out))))
    ((R.precomp (P.fst_mem elemRep listRep)).withInput.mapResult (findTest_mem hfound))
    hrep.cases_mem (implements_ofFn _)
    (implements_mapResult _ _ (implements_withInput _ (implements_precomp _ _ hstep)))
  intro list
  refine (h list).trans ?_
  rcases list with _ | ⟨_, _⟩
  · rfl
  · exact congrArg FreeM.toResumption (FreeM.map_map _ _ _)

variable (hrep : IsListRep elemRep listRep)
  (hfound : C.Hom (O.option bd.out) (S.sum (O.option bd.out) bd.out)
    fun found ↦ found.elim (Sum.inl found) Sum.inr)
  (R : PolyRun C ((bd.withInput elemRep).withOut (O.option bd.out)) allows)
  {step : ε → FreeM p (Option β)} (hstep : R.machine.Implements step)
  (htick : C.Hom listRep bd.pos fun _ ↦ tick)
  (htag : (Lens.id p).IsAdmissible C (bd.withOut (O.option bd.out)) bd.pos bd.idx)
  {list : α → List ε} (hlist : C.Hom bd.input listRep list)

/-- The polynomial run of a monadic search over the list `list input` with the step run `R`, which
implements `step`: the first value that a step returns, or `none`. The run is `PolyRun.loop` on
`findSomeMBody`, whose loop state is the rest of the list, and it makes the call `tick` after each
step that returns `none`. The loop states are suffixes of `list input`, so no invariant is needed.
The hypothesis `hfound`, an admissible case analysis of an optional value, lets the body dispatch on
the result of a step. -/
noncomputable def findSomeM? : PolyRun C (bd.withOut (O.option bd.out)) allows :=
  loop (bd := bd.withOut (O.option bd.out)) (implements_findSomeMBody hrep hfound R hstep) htick
    htag hlist
    (fun input rest ↦ rest <:+ list input) (fun _ ↦ List.suffix_refl _) List.length
    (wpFold_findSomeMBody (step := step)) ⟨fun input ↦ HasSize.size listRep (list input),
      hlist.isPolyBounded_size, fun _ _ h ↦ hrep.size_le_of_isSuffix h⟩
    (hlist.isPolyBounded_size.mono fun input ↦ hrep.length_le_size (list input))

/-- The run of a search implements `List.findSomeM?` over `list input`, with a call to `tick` after
each step that returns `none`. -/
theorem implements_findSomeM? :
    (findSomeM? hrep hfound R hstep htick htag hlist).machine.Implements fun input ↦
      (list input).findSomeM? fun head ↦ (step head).bind fun found ↦
        found.elim ((FreeM.lift tick).bind fun _ ↦ FreeM.pure none) fun value ↦
          FreeM.pure (some value) := by
  refine implements_loop (bd := bd.withOut (O.option bd.out))
    (implements_findSomeMBody hrep hfound R hstep) htick htag hlist _ _ _
    (wpFold_findSomeMBody (step := step)) _ _ (program := fun rest ↦ rest.findSomeM? fun head ↦
      (step head).bind fun found ↦ found.elim ((FreeM.lift tick).bind fun _ ↦ FreeM.pure none)
        fun value ↦ FreeM.pure (some value)) ?_
  rintro (_ | ⟨head, tail⟩)
  · exact List.findSomeM?_nil
  · rw [List.findSomeM?_cons]
    change ((step head).bind _).bind _ = (FreeM.map _ (step head)).bind _
    rw [FreeM.bind_map, FreeM.bind_assoc]
    refine congrArg (FreeM.bind (step head)) (funext fun found ↦ ?_)
    rcases found with _ | _
    · exact FreeM.liftBind_bind tick _ _
    · rfl

end FindSomeM

end PolyRun

end DynSystem.DynComputation

end PFunctor
