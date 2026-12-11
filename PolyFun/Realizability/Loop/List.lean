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
a polynomial run that reads the input and may make calls. Both are `PolyRun.loop`, in
`PolyFun/Realizability/Loop.lean`, on a body built from `PolyRun.branch`, `PolyRun.ofFn`,
`PolyRun.precomp`, `PolyRun.withInput` and `PolyRun.mapResult`, defined in
`PolyFun/Realizability/PolyRunClosure.lean`. The loop state carries the input next to the rest of
the list. The fold's step reads the input, the accumulator and the element, and the search's step
reads the input and the element. A step run that ignores the input is `PolyRun.precomp` of a run on
the accumulator and the element, or on the element, along the second projection. The step's run is
needed only at the inputs and elements, and for the fold the accumulators, from which a step runs.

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
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableOn.foldlM`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableOn.findSomeM?`: the same loops as closure
  rules of `IsPolyRealizableOn`.
-/

public section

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
  [S : C.HasSum] {bd : Boundary C p α β} {allows : ∀ position, p.B position → Prop}
  {tick : p.A} {ε : Type u} {elemRep : C.Str ε} {listRep : C.Str (List ε)} {s : Set α}

namespace PolyRun

/-! ## Returns of the loop bodies -/

/-- Each iteration of a fold keeps the input, keeps the rest of the list a suffix of the input list
with the accumulator in the invariant at it, and shortens the rest of the list. -/
private theorem wpFold_foldlMBody {list : α → List ε} {invariant : α → β → List ε → Prop}
    {step : α × β × ε → FreeM p β}
    (invariant_step : ∀ input ∈ s, ∀ acc head tail, head :: tail <:+ list input →
      invariant input acc (head :: tail) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step (input, acc, head))
          fun acc' ↦ invariant input acc' tail)
    (input : α) (hinput : input ∈ s) (state : α × β × List ε)
    (hstate : state.1 = input ∧ state.2.2 <:+ list input ∧ invariant input state.2.1 state.2.2) :
    FreeM.wpFold (OpSpec.demonicUnder allows)
      (state.2.2.head?.elim (FreeM.pure (Sum.inr state.2.1)) fun head ↦
        FreeM.map (fun acc ↦ Sum.inl (state.1, acc, state.2.2.tail))
          (step (state.1, state.2.1, head)))
      (Sum.elim (fun next ↦ (next.1 = input ∧ next.2.2 <:+ list input ∧
        invariant input next.2.1 next.2.2) ∧ next.2.2.length < state.2.2.length) fun _ ↦ True) := by
  obtain ⟨_, acc, _ | ⟨head, tail⟩⟩ := state
  · trivial
  · obtain ⟨rfl, hsuffix, hacc⟩ := hstate
    exact (FreeM.wpFold_map _ _ _ _).mpr (FreeM.wpFold_mono (OpSpec.demonicUnder_mono allows) _
      (fun acc' hacc' ↦ ⟨⟨rfl, (List.suffix_cons head tail).trans hsuffix, hacc'⟩,
        Nat.lt_succ_self _⟩)
      (invariant_step _ hinput acc head tail hsuffix hacc))

/-- A loop state of a fold's invariant at a nonempty rest of the list puts the input, the
accumulator and the head in the domain of the step's run. -/
private theorem foldlM_state_mem {list : α → List ε} {invariant : α → β → List ε → Prop}
    {t : Set (α × β × ε)}
    (invariant_mem : ∀ input ∈ s, ∀ acc head tail, head :: tail <:+ list input →
      invariant input acc (head :: tail) → (input, acc, head) ∈ t)
    (input : α) (hinput : input ∈ s) (state : α × β × List ε)
    (hstate : state.1 = input ∧ state.2.2 <:+ list input ∧ invariant input state.2.1 state.2.2) :
    ∀ head ∈ state.2.2.head?, (state.1, state.2.1, head) ∈ t := by
  obtain ⟨_, acc, _ | ⟨head, tail⟩⟩ := state
  · exact fun _ h ↦ nomatch h
  · obtain ⟨rfl, hsuffix, hacc⟩ := hstate
    rintro _ ⟨⟩
    exact invariant_mem _ hinput acc head tail hsuffix hacc

/-- Each iteration of a search that continues keeps the input and hands back a shorter suffix of
the input list. -/
private theorem wpFold_findSomeMBody {list : α → List ε} {step : α × ε → FreeM p (Option β)}
    (input : α) (_ : input ∈ s) (state : α × List ε)
    (hstate : state.1 = input ∧ state.2 <:+ list input) :
    FreeM.wpFold (OpSpec.demonicUnder allows)
      (state.2.head?.elim (FreeM.pure (Sum.inr none)) fun head ↦
        FreeM.map (fun found ↦ found.elim (Sum.inl (state.1, state.2.tail))
          fun value ↦ Sum.inr (some value)) (step (state.1, head)))
      (Sum.elim (fun next ↦ (next.1 = input ∧ next.2 <:+ list input) ∧
        next.2.length < state.2.length) fun _ ↦ True) := by
  obtain ⟨_, _ | ⟨head, tail⟩⟩ := state
  · trivial
  · obtain ⟨rfl, hsuffix⟩ := hstate
    refine (FreeM.wpFold_map _ _ _ _).mpr
      (FreeM.wpFold_demonicUnder_of_forall allows (fun found ↦ ?_) _)
    rcases found with _ | _
    · exact ⟨⟨rfl, (List.suffix_cons head tail).trans hsuffix⟩, Nat.lt_succ_self _⟩
    · trivial

/-- A loop state of a search at a nonempty rest of the list puts the input and the head in the
domain of the step's run. -/
private theorem findSomeM?_state_mem {list : α → List ε} {t : Set (α × ε)}
    (hmem : ∀ input ∈ s, ∀ head ∈ list input, (input, head) ∈ t)
    (input : α) (hinput : input ∈ s) (state : α × List ε)
    (hstate : state.1 = input ∧ state.2 <:+ list input) :
    ∀ head ∈ state.2.head?, (state.1, head) ∈ t := by
  obtain ⟨_, _ | ⟨head, tail⟩⟩ := state
  · exact fun _ h ↦ nomatch h
  · obtain ⟨rfl, hsuffix⟩ := hstate
    rintro _ ⟨⟩
    exact hmem _ hinput head (hsuffix.subset List.mem_cons_self)

/-! ## Case analyses of the loop states -/

/-- The step of a fold hands back the input and the new accumulator with the tail. -/
private theorem foldlNext_mem :
    C.Hom (P.prod bd.out (P.prod (P.prod bd.input (P.prod bd.out elemRep)) listRep))
      (S.sum (P.prod bd.input (P.prod bd.out listRep)) bd.out)
      fun result ↦ Sum.inl (result.2.1.1, result.1, result.2.2) :=
  (C.comp_mem
    (P.pair_mem
      (C.comp_mem (P.snd_mem _ _) (C.comp_mem (P.fst_mem _ _) (P.fst_mem _ _)))
      (P.pair_mem (P.fst_mem _ _) (C.comp_mem (P.snd_mem _ _) (P.snd_mem _ _))))
    (S.inl_mem _ _)).congr fun _ ↦ rfl

/-- The case analysis of a fold's loop state: the accumulator when the rest of the list is empty,
and otherwise the input, the accumulator and the head, with the tail. -/
private theorem foldlTest_mem [C.HasSize] [C.IsDistributive] (hrep : IsListRep elemRep listRep) :
    C.Hom (P.prod bd.input (P.prod bd.out listRep))
      (S.sum bd.out (P.prod (P.prod bd.input (P.prod bd.out elemRep)) listRep))
      fun state ↦ state.2.2.head?.elim (Sum.inl state.2.1)
        fun head ↦ Sum.inr ((state.1, state.2.1, head), state.2.2.tail) :=
  (C.comp_mem
    (IsDistributive.withInput_mem
      (C.comp_mem (C.comp_mem (P.snd_mem _ _) (P.snd_mem _ _)) hrep.cases_mem))
    (S.elim_mem
      (C.comp_mem
        (C.comp_mem (P.snd_mem _ _) (C.comp_mem (P.snd_mem _ _) (P.fst_mem _ _)))
        (S.inl_mem _ _))
      (C.comp_mem
        (P.pair_mem
          (P.pair_mem (C.comp_mem (P.snd_mem _ _) (P.fst_mem _ _))
            (P.pair_mem
              (C.comp_mem (P.snd_mem _ _) (C.comp_mem (P.snd_mem _ _) (P.fst_mem _ _)))
              (C.comp_mem (P.fst_mem _ _) (P.fst_mem _ _))))
          (C.comp_mem (P.fst_mem _ _) (P.snd_mem _ _)))
        (S.inr_mem _ _)))).congr
    fun state ↦ by rcases state with ⟨_, _, _ | ⟨_, _⟩⟩ <;> rfl

/-- The case analysis of a search's loop state: the state itself when the rest of the list is
empty, and otherwise the input and the head, with the tail. -/
private theorem findTest_mem [C.HasSize] [C.IsDistributive] (hrep : IsListRep elemRep listRep) :
    C.Hom (P.prod bd.input listRep)
      (S.sum (P.prod bd.input listRep) (P.prod (P.prod bd.input elemRep) listRep))
      fun state ↦ state.2.head?.elim (Sum.inl state)
        fun head ↦ Sum.inr ((state.1, head), state.2.tail) :=
  (C.comp_mem
    (IsDistributive.withInput_mem (C.comp_mem (P.snd_mem _ _) hrep.cases_mem))
    (S.elim_mem (C.comp_mem (P.snd_mem _ _) (S.inl_mem _ _))
      (C.comp_mem
        (P.pair_mem
          (P.pair_mem (C.comp_mem (P.snd_mem _ _) (P.fst_mem _ _))
            (C.comp_mem (P.fst_mem _ _) (P.fst_mem _ _)))
          (C.comp_mem (P.fst_mem _ _) (P.snd_mem _ _)))
        (S.inr_mem _ _)))).congr
    fun state ↦ by rcases state with ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

/-- The case analysis of a search step's result: the input with the tail when the step found
nothing, and the found value otherwise. -/
private theorem findNext_mem [C.IsDistributive] [O : C.HasOption]
    (hfound : C.Hom (O.option bd.out) (S.sum (O.option bd.out) bd.out)
      fun found ↦ found.elim (Sum.inl found) Sum.inr) :
    C.Hom (P.prod (O.option bd.out) (P.prod (P.prod bd.input elemRep) listRep))
      (S.sum (P.prod bd.input listRep) (O.option bd.out))
      fun result ↦ result.1.elim (Sum.inl (result.2.1.1, result.2.2))
        fun value ↦ Sum.inr (some value) :=
  (C.comp_mem (P.map_mem hfound (C.id_mem _))
    (IsDistributive.elimCtx_mem
      (C.comp_mem
        (P.pair_mem (C.comp_mem (P.snd_mem _ _) (C.comp_mem (P.fst_mem _ _) (P.fst_mem _ _)))
          (C.comp_mem (P.snd_mem _ _) (P.snd_mem _ _)))
        (S.inl_mem _ _))
      (C.comp_mem (C.comp_mem (P.fst_mem _ _) (O.some_mem _)) (S.inr_mem _ _)))).congr
    fun result ↦ by rcases result with ⟨_ | _, _⟩ <;> rfl

/-! ## Sizes of the loop states -/

/-- The loop states of a fold have size polynomial in the input. -/
private theorem exists_size_foldlM_state_le [C.HasSize] [C.HasOption] [C.IsPolySize]
    (hrep : IsListRep elemRep listRep) {list : α → List ε}
    (hlist : C.Hom bd.input listRep list) (invariant : α → β → List ε → Prop)
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ acc rest, rest <:+ list input → invariant input acc rest →
        HasSize.size bd.out acc ≤ bound input) :
    ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ state : α × β × List ε,
        state.1 = input ∧ state.2.2 <:+ list input ∧ invariant input state.2.1 state.2.2 →
          HasSize.size (P.prod bd.input (P.prod bd.out listRep)) state ≤ bound input := by
  obtain ⟨accBound, haccPoly, hacc⟩ := invariant_le
  obtain ⟨c, d, hpair⟩ := IsPolySize.size_prod_le bd.out listRep
  obtain ⟨c', d', hpair'⟩ := IsPolySize.size_prod_le bd.input (P.prod bd.out listRep)
  refine ⟨fun input ↦ c' * (HasSize.size bd.input input +
      c * (accBound input + HasSize.size listRep (list input) + 1) ^ d + 1) ^ d',
    ((isPolyBounded_size bd.input).add
      ((haccPoly.add hlist.isPolyBounded_size).mul_succ_pow c d)).mul_succ_pow c' d', ?_⟩
  rintro input hinput ⟨_, acc, rest⟩ ⟨rfl, hsuffix, hinvariant⟩
  dsimp only at hsuffix hinvariant ⊢
  refine (hpair' _ _).trans ?_
  gcongr
  refine (hpair acc rest).trans ?_
  gcongr
  · exact hacc _ hinput acc rest hsuffix hinvariant
  · exact hrep.size_le_of_isSuffix hsuffix

/-- The loop states of a search have size polynomial in the input. -/
private theorem exists_size_findSomeM?_state_le [C.HasSize] [C.HasOption] [C.IsPolySize]
    (hrep : IsListRep elemRep listRep) {list : α → List ε}
    (hlist : C.Hom bd.input listRep list) :
    ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ state : α × List ε, state.1 = input ∧ state.2 <:+ list input →
        HasSize.size (P.prod bd.input listRep) state ≤ bound input := by
  obtain ⟨c, d, hpair⟩ := IsPolySize.size_prod_le bd.input listRep
  refine ⟨fun input ↦ c * (HasSize.size bd.input input + HasSize.size listRep (list input) + 1) ^ d,
    ((isPolyBounded_size bd.input).add hlist.isPolyBounded_size).mul_succ_pow c d, ?_⟩
  rintro input - ⟨_, rest⟩ ⟨rfl, hsuffix⟩
  dsimp only at hsuffix ⊢
  refine (hpair _ rest).trans ?_
  gcongr
  exact hrep.size_le_of_isSuffix hsuffix

variable [C.HasSize] [C.IsDistributive] [O : C.HasOption] [C.IsPolySize] [DecidableEq p.A]

/-! ## Folds -/

section FoldlM

/-- The body of a fold, on the loop state of the input, an accumulator and the rest of the list.
On an empty list it returns the accumulator. Otherwise it runs the step `R` on the input, the
accumulator and the head, and hands back the input and the new accumulator with the tail. Its
domain holds the loop states with an empty rest of the list, and those whose input, accumulator and
head lie in the domain `t` of `R`. -/
noncomputable def foldlMBody (hrep : IsListRep elemRep listRep) {t : Set (α × β × ε)}
    (R : PolyRun C (bd.withInput (P.prod bd.input (P.prod bd.out elemRep))) allows t) :
    PolyRun C ((bd.withInput (P.prod bd.input (P.prod bd.out listRep))).withOut
      (S.sum (P.prod bd.input (P.prod bd.out listRep)) bd.out)) allows
      {state | ∀ head ∈ state.2.2.head?, (state.1, state.2.1, head) ∈ t} :=
  ((ofFn (bd := (bd.withInput bd.out).withOut
      (S.sum (P.prod bd.input (P.prod bd.out listRep)) bd.out)) (s := Set.univ)
    (S.inr_mem (P.prod bd.input (P.prod bd.out listRep)) bd.out)).branch
    (inputRep := P.prod (P.prod bd.input (P.prod bd.out elemRep)) listRep)
    ((R.precomp (P.fst_mem (P.prod bd.input (P.prod bd.out elemRep)) listRep)).withInput.mapResult
      (foldlNext_mem (bd := bd)))
    (foldlTest_mem hrep)).mono (by
      rintro ⟨_, _, _ | ⟨head, _⟩⟩ hstate
      · trivial
      · exact hstate head rfl)

/-- The body of a fold returns the accumulator at an empty list, and otherwise runs the step on the
input, the accumulator and the head, and hands back its result with the input and the tail. -/
theorem implements_foldlMBody (hrep : IsListRep elemRep listRep) {t : Set (α × β × ε)}
    (R : PolyRun C (bd.withInput (P.prod bd.input (P.prod bd.out elemRep))) allows t)
    {step : α × β × ε → FreeM p β} (hstep : R.machine.Implements step) :
    (foldlMBody hrep R).machine.Implements fun state ↦
      state.2.2.head?.elim (FreeM.pure (Sum.inr state.2.1)) fun head ↦
        FreeM.map (fun acc ↦ Sum.inl (state.1, acc, state.2.2.tail))
          (step (state.1, state.2.1, head)) := by
  have h := implements_branch (allows := allows)
    (ofFn (bd := (bd.withInput bd.out).withOut
        (S.sum (P.prod bd.input (P.prod bd.out listRep)) bd.out)) (s := Set.univ)
      (S.inr_mem (P.prod bd.input (P.prod bd.out listRep)) bd.out))
    ((R.precomp (P.fst_mem (P.prod bd.input (P.prod bd.out elemRep)) listRep)).withInput.mapResult
      (foldlNext_mem (bd := bd)))
    (foldlTest_mem hrep) (implements_ofFn _)
    (implements_mapResult _ _ (implements_withInput _ (implements_precomp _ _ hstep)))
  intro state
  refine (h state).trans ?_
  rcases state with ⟨_, _, _ | ⟨_, _⟩⟩
  · rfl
  · exact congrArg FreeM.toResumption (FreeM.map_map _ _ _)

variable (hrep : IsListRep elemRep listRep) {t : Set (α × β × ε)}
  (R : PolyRun C (bd.withInput (P.prod bd.input (P.prod bd.out elemRep))) allows t)
  {step : α × β × ε → FreeM p β} (hstep : R.machine.Implements step)
  (htick : C.Hom (P.prod bd.input (P.prod bd.out listRep)) bd.pos fun _ ↦ tick)
  (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx) {init : α → β}
  (hinit : C.Hom bd.input bd.out init) {list : α → List ε} (hlist : C.Hom bd.input listRep list)
  (invariant : α → β → List ε → Prop)
  (invariant_init : ∀ input ∈ s, invariant input (init input) (list input))
  (invariant_mem : ∀ input ∈ s, ∀ acc head tail, head :: tail <:+ list input →
    invariant input acc (head :: tail) → (input, acc, head) ∈ t)
  (invariant_step : ∀ input ∈ s, ∀ acc head tail, head :: tail <:+ list input →
    invariant input acc (head :: tail) →
      FreeM.wpFold (OpSpec.demonicUnder allows) (step (input, acc, head))
        fun acc' ↦ invariant input acc' tail)
  (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
    ∀ input ∈ s, ∀ acc rest, rest <:+ list input → invariant input acc rest →
      HasSize.size bd.out acc ≤ bound input)

/-- The polynomial run on the inputs in `s` of a monadic left fold over the list `list input`, from
the accumulator `init input`, with the step run `R`, which implements `step` on the input, the
accumulator and an element. The run is `PolyRun.loop` on `foldlMBody`, whose loop state is the
input, the accumulator and the rest of the list, and it makes the call `tick` after each step.

For an input in `s`, `invariant input acc rest` relates the accumulator to the rest of the list,
and bounds it. It holds of `init input` and `list input`. An accumulator in it at a suffix
`head :: tail` of the list puts the input, the accumulator and `head` in the domain `t` of `R`, and
a step from it returns, along allowed answers, only accumulators in it at `tail`. At every suffix of
the list it bounds the size of an accumulator by a polynomial in the size of the input. Without it
the accumulator could grow at each step, and the space would not be polynomial. -/
noncomputable def foldlM : PolyRun C bd allows s :=
  loop (implements_foldlMBody hrep R hstep) htick htag
    (P.pair_mem (C.id_mem bd.input) (P.pair_mem hinit hlist))
    (fun input state ↦
      state.1 = input ∧ state.2.2 <:+ list input ∧ invariant input state.2.1 state.2.2)
    (fun input hinput ↦ ⟨rfl, List.suffix_refl _, invariant_init input hinput⟩)
    (foldlM_state_mem invariant_mem) (fun state ↦ state.2.2.length)
    (wpFold_foldlMBody invariant_step)
    (exists_size_foldlM_state_le hrep hlist invariant invariant_le)
    ⟨fun input ↦ (list input).length,
      hlist.isPolyBounded_size.mono fun input ↦ hrep.length_le_size (list input),
      fun _ _ ↦ le_rfl⟩

/-- The run of a fold implements `List.foldlM` over `list input` from `init input`, with the step
`step` reading the input and a call to `tick` after each step. -/
theorem implements_foldlM :
    (foldlM hrep R hstep htick htag hinit hlist invariant invariant_init invariant_mem
      invariant_step invariant_le).machine.Implements fun input ↦
        (list input).foldlM (fun acc head ↦ (step (input, acc, head)).bind fun acc' ↦
          (FreeM.lift tick).bind fun _ ↦ FreeM.pure acc') (init input) := by
  refine implements_loop (implements_foldlMBody hrep R hstep) htick htag
    (P.pair_mem (C.id_mem bd.input) (P.pair_mem hinit hlist)) _ _
    (foldlM_state_mem invariant_mem) _ (wpFold_foldlMBody invariant_step)
    (exists_size_foldlM_state_le hrep hlist invariant invariant_le) _
    (program := fun state ↦ state.2.2.foldlM (fun acc head ↦
      (step (state.1, acc, head)).bind fun acc' ↦
        (FreeM.lift tick).bind fun _ ↦ FreeM.pure acc') state.2.1) ?_
  rintro ⟨input, acc, _ | ⟨head, tail⟩⟩
  · rfl
  · change ((step (input, acc, head)).bind _).bind _ =
      (FreeM.map _ (step (input, acc, head))).bind _
    rw [FreeM.bind_map, FreeM.bind_assoc]
    refine congrArg (FreeM.bind (step (input, acc, head))) (funext fun acc' ↦ ?_)
    exact FreeM.liftBind_bind tick _ _

end FoldlM

/-! ## Searches -/

section FindSomeM

/-- The body of a search, on the loop state of the input and the rest of the list. On an empty list
it returns `none`. Otherwise it runs the step `R` on the input and the head, returns `some value`
when the step returns `some value`, and hands back the input with the tail when the step returns
`none`. Its domain holds the loop states with an empty rest of the list, and those whose input and
head lie in the domain `t` of `R`. -/
noncomputable def findSomeMBody (hrep : IsListRep elemRep listRep)
    (hfound : C.Hom (O.option bd.out) (S.sum (O.option bd.out) bd.out)
      fun found ↦ found.elim (Sum.inl found) Sum.inr) {t : Set (α × ε)}
    (R : PolyRun C ((bd.withInput (P.prod bd.input elemRep)).withOut (O.option bd.out)) allows
      t) :
    PolyRun C ((bd.withInput (P.prod bd.input listRep)).withOut
      (S.sum (P.prod bd.input listRep) (O.option bd.out))) allows
      {state | ∀ head ∈ state.2.head?, (state.1, head) ∈ t} :=
  ((ofFn (bd := (bd.withInput (P.prod bd.input listRep)).withOut
      (S.sum (P.prod bd.input listRep) (O.option bd.out))) (s := Set.univ)
    (C.comp_mem (O.none_mem (P.prod bd.input listRep) bd.out)
      (S.inr_mem (P.prod bd.input listRep) (O.option bd.out)))).branch
    (inputRep := P.prod (P.prod bd.input elemRep) listRep)
    ((R.precomp (P.fst_mem (P.prod bd.input elemRep) listRep)).withInput.mapResult
      (findNext_mem (bd := bd) hfound))
    (findTest_mem hrep)).mono (by
      rintro ⟨_, _ | ⟨head, _⟩⟩ hstate
      · trivial
      · exact hstate head rfl)

/-- The body of a search returns `none` at an empty list, and otherwise runs the step on the input
and the head, and returns its value or hands back the input with the tail. -/
theorem implements_findSomeMBody (hrep : IsListRep elemRep listRep)
    (hfound : C.Hom (O.option bd.out) (S.sum (O.option bd.out) bd.out)
      fun found ↦ found.elim (Sum.inl found) Sum.inr) {t : Set (α × ε)}
    (R : PolyRun C ((bd.withInput (P.prod bd.input elemRep)).withOut (O.option bd.out)) allows
      t)
    {step : α × ε → FreeM p (Option β)} (hstep : R.machine.Implements step) :
    (findSomeMBody hrep hfound R).machine.Implements fun state ↦
      state.2.head?.elim (FreeM.pure (Sum.inr none)) fun head ↦
        FreeM.map (fun found ↦ found.elim (Sum.inl (state.1, state.2.tail))
          fun value ↦ Sum.inr (some value)) (step (state.1, head)) := by
  have h := implements_branch (allows := allows)
    (ofFn (bd := (bd.withInput (P.prod bd.input listRep)).withOut
        (S.sum (P.prod bd.input listRep) (O.option bd.out))) (s := Set.univ)
      (C.comp_mem (O.none_mem (P.prod bd.input listRep) bd.out)
        (S.inr_mem (P.prod bd.input listRep) (O.option bd.out))))
    ((R.precomp (P.fst_mem (P.prod bd.input elemRep) listRep)).withInput.mapResult
      (findNext_mem (bd := bd) hfound))
    (findTest_mem hrep) (implements_ofFn _)
    (implements_mapResult _ _ (implements_withInput _ (implements_precomp _ _ hstep)))
  intro state
  refine (h state).trans ?_
  rcases state with ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · exact congrArg FreeM.toResumption (FreeM.map_map _ _ _)

variable (hrep : IsListRep elemRep listRep)
  (hfound : C.Hom (O.option bd.out) (S.sum (O.option bd.out) bd.out)
    fun found ↦ found.elim (Sum.inl found) Sum.inr) {t : Set (α × ε)}
  (R : PolyRun C ((bd.withInput (P.prod bd.input elemRep)).withOut (O.option bd.out)) allows t)
  {step : α × ε → FreeM p (Option β)} (hstep : R.machine.Implements step)
  (htick : C.Hom (P.prod bd.input listRep) bd.pos fun _ ↦ tick)
  (htag : (Lens.id p).IsAdmissible C (bd.withOut (O.option bd.out)) bd.pos bd.idx)
  {list : α → List ε} (hlist : C.Hom bd.input listRep list)
  (hmem : ∀ input ∈ s, ∀ head ∈ list input, (input, head) ∈ t)

/-- The polynomial run on the inputs in `s` of a monadic search over the list `list input` with the
step run `R`, which implements `step` on the input and an element: the first value that a step
returns, or `none`. The run is `PolyRun.loop` on `findSomeMBody`, whose loop state is the input and
the rest of the list, and it makes the call `tick` after each step that returns `none`. The rest of
the list is a suffix of `list input`, so no invariant is needed, and `hmem` puts the input with
each element of the list in the domain `t` of `R`. The hypothesis `hfound`, an admissible case
analysis of an optional value, lets the body dispatch on the result of a step. -/
noncomputable def findSomeM? : PolyRun C (bd.withOut (O.option bd.out)) allows s :=
  loop (bd := bd.withOut (O.option bd.out)) (implements_findSomeMBody hrep hfound R hstep) htick
    htag (P.pair_mem (C.id_mem bd.input) hlist)
    (fun input state ↦ state.1 = input ∧ state.2 <:+ list input)
    (fun _ _ ↦ ⟨rfl, List.suffix_refl _⟩) (findSomeM?_state_mem hmem) (fun state ↦ state.2.length)
    (wpFold_findSomeMBody (step := step)) (exists_size_findSomeM?_state_le hrep hlist)
    ⟨fun input ↦ (list input).length,
      hlist.isPolyBounded_size.mono fun input ↦ hrep.length_le_size (list input),
      fun _ _ ↦ le_rfl⟩

/-- The run of a search implements `List.findSomeM?` over `list input`, with the step `step`
reading the input and a call to `tick` after each step that returns `none`. -/
theorem implements_findSomeM? :
    (findSomeM? hrep hfound R hstep htick htag hlist hmem).machine.Implements fun input ↦
      (list input).findSomeM? fun head ↦ (step (input, head)).bind fun found ↦
        found.elim ((FreeM.lift tick).bind fun _ ↦ FreeM.pure none) fun value ↦
          FreeM.pure (some value) := by
  refine implements_loop (bd := bd.withOut (O.option bd.out))
    (implements_findSomeMBody hrep hfound R hstep) htick htag
    (P.pair_mem (C.id_mem bd.input) hlist) _ _ (findSomeM?_state_mem hmem) _
    (wpFold_findSomeMBody (step := step)) (exists_size_findSomeM?_state_le hrep hlist) _
    (program := fun state ↦ state.2.findSomeM? fun head ↦
      (step (state.1, head)).bind fun found ↦
        found.elim ((FreeM.lift tick).bind fun _ ↦ FreeM.pure none) fun value ↦
          FreeM.pure (some value)) ?_
  rintro ⟨input, _ | ⟨head, tail⟩⟩
  · exact List.findSomeM?_nil
  · rw [List.findSomeM?_cons]
    change ((step (input, head)).bind _).bind _ = (FreeM.map _ (step (input, head))).bind _
    rw [FreeM.bind_map, FreeM.bind_assoc]
    refine congrArg (FreeM.bind (step (input, head))) (funext fun found ↦ ?_)
    rcases found with _ | _
    · exact FreeM.liftBind_bind tick _ _
    · rfl

end FindSomeM

end PolyRun

/-! ## Polynomial realizability of the loops -/

section IsPolyRealizableOn

variable [C.HasSize] [C.IsDistributive] [O : C.HasOption] [C.IsPolySize] [DecidableEq p.A]

/-- A monadic left fold over `list input` from `init input`, whose step has a polynomial run on
`t`, has a polynomial run on `s`, `PolyRun.foldlM`. The program makes the call `tick` after each
step. The invariant is that of `PolyRun.foldlM`. -/
theorem IsPolyRealizableOn.foldlM (hrep : IsListRep elemRep listRep) {step : α × β × ε → FreeM p β}
    {t : Set (α × β × ε)}
    (hstep : IsPolyRealizableOn C (bd.withInput (P.prod bd.input (P.prod bd.out elemRep))) allows t
      step)
    (htick : C.Hom (P.prod bd.input (P.prod bd.out listRep)) bd.pos fun _ ↦ tick)
    (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx) {init : α → β}
    (hinit : C.Hom bd.input bd.out init) {list : α → List ε} (hlist : C.Hom bd.input listRep list)
    (invariant : α → β → List ε → Prop)
    (invariant_init : ∀ input ∈ s, invariant input (init input) (list input))
    (invariant_mem : ∀ input ∈ s, ∀ acc head tail, head :: tail <:+ list input →
      invariant input acc (head :: tail) → (input, acc, head) ∈ t)
    (invariant_step : ∀ input ∈ s, ∀ acc head tail, head :: tail <:+ list input →
      invariant input acc (head :: tail) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step (input, acc, head))
          fun acc' ↦ invariant input acc' tail)
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ acc rest, rest <:+ list input → invariant input acc rest →
        HasSize.size bd.out acc ≤ bound input) :
    IsPolyRealizableOn C bd allows s fun input ↦
      (list input).foldlM (fun acc head ↦ (step (input, acc, head)).bind fun acc' ↦
        (FreeM.lift tick).bind fun _ ↦ FreeM.pure acc') (init input) :=
  let ⟨R, hR⟩ := hstep
  ⟨PolyRun.foldlM hrep R hR htick htag hinit hlist invariant invariant_init invariant_mem
    invariant_step invariant_le, PolyRun.implements_foldlM hrep R hR htick htag hinit hlist
    invariant invariant_init invariant_mem invariant_step invariant_le⟩

/-- A monadic search over `list input`, whose step has a polynomial run on `t`, has a polynomial run
on `s`, `PolyRun.findSomeM?`. The domain `t` contains each input in `s` paired with each element of
its list. The program makes the call `tick` after each step that returns `none`. -/
theorem IsPolyRealizableOn.findSomeM? (hrep : IsListRep elemRep listRep)
    (hfound : C.Hom (O.option bd.out) (S.sum (O.option bd.out) bd.out)
      fun found ↦ found.elim (Sum.inl found) Sum.inr)
    {step : α × ε → FreeM p (Option β)} {t : Set (α × ε)}
    (hstep : IsPolyRealizableOn C ((bd.withInput (P.prod bd.input elemRep)).withOut
      (O.option bd.out)) allows t step)
    (htick : C.Hom (P.prod bd.input listRep) bd.pos fun _ ↦ tick)
    (htag : (Lens.id p).IsAdmissible C (bd.withOut (O.option bd.out)) bd.pos bd.idx)
    {list : α → List ε} (hlist : C.Hom bd.input listRep list)
    (hmem : ∀ input ∈ s, ∀ head ∈ list input, (input, head) ∈ t) :
    IsPolyRealizableOn C (bd.withOut (O.option bd.out)) allows s fun input ↦
      (list input).findSomeM? fun head ↦ (step (input, head)).bind fun found ↦
        found.elim ((FreeM.lift tick).bind fun _ ↦ FreeM.pure none) fun value ↦
          FreeM.pure (some value) :=
  let ⟨R, hR⟩ := hstep
  ⟨PolyRun.findSomeM? hrep hfound R hR htick htag hlist hmem,
    PolyRun.implements_findSomeM? hrep hfound R hR htick htag hlist hmem⟩

end IsPolyRealizableOn

end DynSystem.DynComputation

end PFunctor
