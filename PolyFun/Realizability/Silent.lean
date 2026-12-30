/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.WP
public import PolyFun.PFunctor.Handler.Silent
public import PolyFun.Realizability.Loop.Iterate
public import PolyFun.Realizability.Loop.List

/-!
# Polynomial runs with silent calls

The loops of `PolyFun/Realizability/Loop/` make a call after each step, so that each iteration is
a round of the machine. A program that a user writes has no such calls. This file states that a
program over `p` has a polynomial run over `p + y` that makes the extra calls on the silent summand
`PFunctor.y`: `IsPolyRealizableWithSilentOn C bd allows dom program` holds when a program over
`p + y` with a polynomial run on the inputs in `dom` erases to `program` under
`Handler.eraseSilent p`. The calls to `p` are allowed the answers of `allows`, and the silent calls
every answer (`allowsLeft allows`).

The closure rules follow the program: a pure value, a call, a map of the result, a change of
input, a bind, a branch, and the loops `List.foldlM`,
`List.findSomeM?` and `Nat.iterateM` with no calls of their own. A call to `p` is made on the left
summand, and its answer is read with the tag test of `p + y` (`isPolyRealizableWithSilentOn_call`).
A polynomial run over `p` also gives one with silent calls along an admissible `Lens.inl`
(`IsPolyRealizableWithSilentOn.of_isPolyRealizableOn`).
The preconditions of the binds and the invariants of the loops are stated on the programs the user
writes, with the answers that `allows` admits. A fold over `p + y` under `allowsLeft allows` is
the fold over its erasure under `allows` (`FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent`), and
the values it can return are those its erasure can return
(`FreeM.reachableUnder_allowsLeft_eraseSilent`). In particular, a bind needs its continuation only
at the values that the program the user wrote can return along allowed answers
(`IsPolyRealizableWithSilentOn.bindWith`).

For a handler `handler` of `p`, handling the program over `p + y` by `handler.sum Handler.silent`
is handling the erased program by `handler` (`Handler.liftM_sum_silent`). A machine-level adequacy
theorem for the handled program over `p + y` is therefore one for `program`.

## Main definitions

* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn`: some program over `p + y` with a
  polynomial run erases to the program.

## Main statements

* `PFunctor.FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent`,
  `PFunctor.FreeM.reachableUnder_allowsLeft_eraseSilent`: the demonic fold and
  the reachable values under `allowsLeft allows` are those of the erased program under `allows`.
* `PFunctor.FreeM.callsIn_restrict_allowsLeft`: along the answers of `allowsLeft allows`, a program
  over `p + y` calls `p` only at positions where its erasure calls along the answers of `allows`.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.mono`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.mono_allows`: polynomial
  realizability with silent calls survives shrinking the domain and the allowed answers.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.of_isPolyRealizableOn`: a
  polynomial run over `p` along an admissible `Lens.inl`.
* `PFunctor.DynSystem.DynComputation.isPolyRealizableWithSilentOn_ofFn`,
  `PFunctor.DynSystem.DynComputation.isPolyRealizableWithSilentOn_call`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.mapResult`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.precomp`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.bindWith`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.branch`: the closure rules of the
  combinators.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.foldlM`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.findSomeM?`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.iterateM`: loops with no calls of
  their own.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.iterateM_of_le_size`: the loop
  with the steps left as the rank, for counts at most their size.
-/

@[expose] public section

universe u v

namespace PFunctor.DynSystem.DynComputation

open StepClass

variable {p : PFunctor.{u, u}} {α β : Type u}

/-- The demonic fold over a program over `p + y`, under the answers of `allowsLeft allows`, is the
demonic fold over its erasure under `allows`. -/
theorem _root_.PFunctor.FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent
    (allows : ∀ position, p.B position → Prop) {γ : Type u} (x : FreeM (p + y.{u, u}) γ)
    (post : γ → Prop) :
    FreeM.wpFold (OpSpec.demonicUnder (allowsLeft allows)) x post ↔
      FreeM.wpFold (OpSpec.demonicUnder allows) (x.liftM (Handler.eraseSilent p)) post :=
  FreeM.wpFold_demonicUnder_allowsLeft (Handler.eraseSilent p) (fun _ => rfl)
    (fun _ => ⟨PUnit.unit, rfl, fun _ => rfl⟩) allows x post

@[deprecated (since := "2026-12-05")]
alias wpFold_demonicUnder_allowsLeft_eraseSilent :=
  FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent

/-- The values that a program over `p + y` can return along the answers of `allowsLeft allows` are
those that its erasure can return along the answers of `allows`. -/
theorem _root_.PFunctor.FreeM.reachableUnder_allowsLeft_eraseSilent
    (allows : ∀ position, p.B position → Prop) {γ : Type u} (x : FreeM (p + y.{u, u}) γ) :
    x.reachableUnder (allowsLeft allows) =
      (x.liftM (Handler.eraseSilent p)).reachableUnder allows :=
  FreeM.reachableUnder_allowsLeft (Handler.eraseSilent p) (fun _ => rfl)
    (fun _ => ⟨PUnit.unit, rfl, fun _ => rfl⟩) allows x

/-- Along the answers of `allowsLeft allows`, a program over `p + y` calls `p` only in `t` when its
erasure calls only in `t` along the answers of `allows`. -/
theorem _root_.PFunctor.FreeM.callsIn_restrict_allowsLeft
    (allows : ∀ position, p.B position → Prop) {t : Set p.A} {γ : Type u}
    (x : FreeM (p + y.{u, u}) γ)
    (hx : ((x.liftM (Handler.eraseSilent p)).restrict allows).CallsIn t) :
    (x.restrict (allowsLeft allows)).CallsIn
      {position | Sum.elim (· ∈ t) (· ∈ Set.univ) position} := by
  induction x using FreeM.rec with
  | pure value => exact FreeM.callsIn_pure value
  | liftBind position next ih =>
      cases position with
      | inl position => exact ⟨hx.1, fun direction ↦ ih direction.val (hx.2 direction)⟩
      | inr position => exact ⟨trivial, fun direction ↦ ih direction.val hx⟩

variable (C : StepClass.{u, v}) [P : C.HasProd] [S : C.HasSum] [O : C.HasOption] [C.HasSize]
  [DecidableEq p.A]

/-- `program` has a polynomial run with silent calls on `dom`: some program over `p + y` that has a
polynomial run on `dom`, under the answers of `allowsLeft allows`, erases to `program`. The
boundary represents the positions and answer indices of `p + y`. -/
def IsPolyRealizableWithSilentOn (bd : Boundary C (p + y.{u, u}) α β)
    (allows : ∀ position, p.B position → Prop) (dom : Set α) (program : α → FreeM p β) : Prop :=
  ∃ ticked : α → FreeM (p + y.{u, u}) β,
    IsPolyRealizableOn C bd (allowsLeft allows) dom ticked ∧
      ∀ input, (ticked input).liftM (Handler.eraseSilent p) = program input

variable {C} {bd : Boundary C (p + y.{u, u}) α β} {allows : ∀ position, p.B position → Prop}
  {s : Set α} {program program' : α → FreeM p β}

namespace IsPolyRealizableWithSilentOn

/-- Polynomial realizability with silent calls depends on the program family only through its
values. -/
theorem congr (h : IsPolyRealizableWithSilentOn C bd allows s program)
    (hprog : ∀ input, program input = program' input) :
    IsPolyRealizableWithSilentOn C bd allows s program' :=
  let ⟨ticked, hticked, herase⟩ := h
  ⟨ticked, hticked, fun input => (herase input).trans (hprog input)⟩

/-- A polynomial run with silent calls on `s` is one on every smaller set of inputs. -/
theorem mono {t : Set α} (h : IsPolyRealizableWithSilentOn C bd allows s program)
    (hts : t ⊆ s) :
    IsPolyRealizableWithSilentOn C bd allows t program :=
  let ⟨ticked, hticked, herase⟩ := h
  ⟨ticked, hticked.mono hts, herase⟩

/-- A polynomial run with silent calls covers fewer allowed answers:
`IsPolyRealizableOn.mono_allows` at the answers of `allowsLeft`. -/
theorem mono_allows {allows' : ∀ position, p.B position → Prop}
    (h : IsPolyRealizableWithSilentOn C bd allows s program)
    (hallows : ∀ position direction, allows' position direction → allows position direction) :
    IsPolyRealizableWithSilentOn C bd allows' s program :=
  let ⟨ticked, hticked, herase⟩ := h
  ⟨ticked, hticked.mono_allows fun position direction hdirection ↦ by
    cases position with
    | inl position => exact hallows position direction hdirection
    | inr position => trivial, herase⟩

/-- A polynomial run over `p` gives one with silent calls on the same domain, relabelled along
`Lens.inl`. The lens is admissible at the representations of the positions and answer indices of
`p + y`. -/
theorem of_isPolyRealizableOn {bd : Boundary C p α β}
    {posRep : C.Str (p + y.{u, u}).A} {idxRep : C.Str (p + y.{u, u}).Idx}
    (h : IsPolyRealizableOn C bd allows s program)
    (hlens : (Lens.inl (P := p) (Q := y.{u, u})).IsAdmissible C bd posRep idxRep) :
    IsPolyRealizableWithSilentOn C (bd.withInterface posRep idxRep) allows s program :=
  ⟨fun input => (program input).mapLens Lens.inl,
    h.wrap (allowsQ := allowsLeft allows) hlens fun _ _ hdirection => hdirection,
    fun input => Handler.liftM_mapLens_inl_eraseSilent (program input)⟩

end IsPolyRealizableWithSilentOn

/-! ## The combinators -/

section Combinators

/-- A program that returns the value of an admissible map has a polynomial run with silent calls on
every domain. -/
theorem isPolyRealizableWithSilentOn_ofFn [C.IsPolySize] {f : α → β}
    (hf : C.Hom bd.input bd.out f) :
    IsPolyRealizableWithSilentOn C bd allows s fun input => pure (f input) :=
  ⟨fun input => pure (f input), isPolyRealizableOn_ofFn hf, fun _ => rfl⟩

/-- One call to `p` computed from the input, followed by an admissible answer map, has a polynomial
run with silent calls on every domain whose calls have polynomially bounded results. The run makes
the call on the left summand of `p + y`: the position map tags the call with `Sum.inl`, and the
answer map reads an answer index of `p + y`. The run is that of `isPolyRealizableOn_call`. -/
theorem isPolyRealizableWithSilentOn_call [C.IsDistributive] [C.IsPolySize] {query : α → p.A}
    {answer : α × (p + y.{u, u}).Idx → β}
    (hquery : C.Hom bd.input bd.pos fun input => (.inl (query input) : (p + y.{u, u}).A))
    (hanswer : C.Hom (P.prod bd.input bd.idx) bd.out answer)
    (htag : (Lens.id (p + y.{u, u})).IsAdmissible C bd bd.pos bd.idx)
    (out_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ direction, allows (query input) direction →
        HasSize.size bd.out (answer (input, ⟨.inl (query input), direction⟩)) ≤ bound input) :
    IsPolyRealizableWithSilentOn C bd allows s fun input =>
      FreeM.lift (query input) >>= fun direction =>
        pure (answer (input, ⟨.inl (query input), direction⟩)) :=
  ⟨fun input => FreeM.lift (P := p + y.{u, u}) (.inl (query input)) >>= fun direction =>
      pure (answer (input, ⟨.inl (query input), direction⟩)),
    isPolyRealizableOn_call hquery hanswer htag out_le, fun input => by
      simp only [FreeM.liftM_bind, FreeM.liftM_lift, FreeM.liftM_pure]
      rfl⟩

namespace IsPolyRealizableWithSilentOn

/-- Mapping the result of a program by an admissible map keeps a polynomial run with silent calls.
-/
theorem mapResult (h : IsPolyRealizableWithSilentOn C bd allows s program) {γ : Type u}
    {outRep : C.Str γ} {g : β → γ} (hg : C.Hom bd.out outRep g) :
    IsPolyRealizableWithSilentOn C (bd.withOut outRep) allows s fun input => g <$> program input :=
  let ⟨ticked, hticked, herase⟩ := h
  ⟨fun input => g <$> ticked input, hticked.mapResult hg, fun input => by
    simp only [FreeM.liftM_map, herase]⟩

/-- Running a program at an admissible map of the input keeps a polynomial run with silent calls,
on the preimage of its domain. -/
theorem precomp [C.IsPolySize] (h : IsPolyRealizableWithSilentOn C bd allows s program) {γ : Type u}
    {inputRep : C.Str γ} {f : γ → α} (hf : C.Hom inputRep bd.input f) :
    IsPolyRealizableWithSilentOn C (bd.withInput inputRep) allows (f ⁻¹' s) fun input =>
      program (f input) :=
  let ⟨ticked, hticked, herase⟩ := h
  ⟨fun input => ticked (f input), hticked.precomp hf, fun input => herase (f input)⟩

/-- A bind whose continuation reads the input has a polynomial run with silent calls on `s` when the
first part has one on `s`. The continuation needs one only at the pairs `(value, input)` of an input
in `s` and a value that the program the user wrote, `program input`, can return along the answers
that `allows` admits. Those are the values that the program over `p + y` can return along the
answers of `allowsLeft allows` (`FreeM.reachableUnder_allowsLeft_eraseSilent`), at which
`IsPolyRealizableOn.bindWith` asks for the continuation. -/
theorem bindWith [C.IsDistributive] [C.IsPolySize] {γ : Type u} {outRep : C.Str γ}
    {next : α → β → FreeM p γ} (h₁ : IsPolyRealizableWithSilentOn C bd allows s program)
    (h₂ : IsPolyRealizableWithSilentOn C (bd.strongMid outRep) allows
      {pair | pair.2 ∈ s ∧ pair.1 ∈ (program pair.2).reachableUnder allows}
      fun pair => next pair.2 pair.1) :
    IsPolyRealizableWithSilentOn C (bd.withOut outRep) allows s fun input =>
      program input >>= next input :=
  let ⟨ticked₁, hticked₁, herase₁⟩ := h₁
  let ⟨ticked₂, hticked₂, herase₂⟩ := h₂
  ⟨fun input => ticked₁ input >>= fun value => ticked₂ (value, input),
    hticked₁.bindWith (next := fun input value => ticked₂ (value, input))
      (hticked₂.mono fun pair hpair => ⟨hpair.1, by
        rw [← herase₁, ← FreeM.reachableUnder_allowsLeft_eraseSilent]
        exact hpair.2⟩), fun input => by
      simp only [FreeM.liftM_bind, herase₁, herase₂]⟩

/-- Case analysis on an admissible sum-valued test of the input has a polynomial run with silent
calls when both branches have one. Its domain holds the inputs at which the payload of the test
lies in the domain of the branch on its side. -/
theorem branch [C.IsDistributive] [C.IsPolySize] {γ δ : Type u} {inputRep : C.Str γ}
    {testRep : C.Str δ} {test : δ → α ⊕ γ} {program₁ : α → FreeM p β}
    {program₂ : γ → FreeM p β} {t : Set γ}
    (h₁ : IsPolyRealizableWithSilentOn C bd allows s program₁)
    (h₂ : IsPolyRealizableWithSilentOn C (bd.withInput inputRep) allows t program₂)
    (htest : C.Hom testRep (S.sum bd.input inputRep) test) :
    IsPolyRealizableWithSilentOn C (bd.withInput testRep) allows
      {input | Sum.elim (· ∈ s) (· ∈ t) (test input)} fun input =>
        Sum.elim program₁ program₂ (test input) :=
  let ⟨ticked₁, hticked₁, herase₁⟩ := h₁
  let ⟨ticked₂, hticked₂, herase₂⟩ := h₂
  ⟨fun input => Sum.elim ticked₁ ticked₂ (test input), hticked₁.branch hticked₂ htest,
    fun input => by
      dsimp only
      cases test input with
      | inl value => exact herase₁ value
      | inr value => exact herase₂ value⟩

end IsPolyRealizableWithSilentOn

end Combinators

/-! ## Loops over lists -/

section List

variable [C.IsDistributive] [C.IsPolySize] {ε : Type u} {elemRep : C.Str ε}
  {listRep : C.Str (List ε)}

namespace IsPolyRealizableWithSilentOn

/-- A monadic left fold over `list input` from `init input`, whose step has a polynomial run with
silent calls on `t`, has a polynomial run with silent calls on `s`. The run makes the silent call
after each step, which `htick` names at the loop state. The invariant is that of `PolyRun.foldlM`,
stated on the step with the answers that `allows` admits. -/
theorem foldlM (hrep : IsListRep elemRep listRep) {step : α → β → ε → FreeM p β}
    {t : Set (α × β × ε)}
    (hstep : IsPolyRealizableWithSilentOn C (bd.withInput (P.prod bd.input (P.prod bd.out elemRep)))
      allows t fun x ↦ step x.1 x.2.1 x.2.2)
    (htick : C.Hom (P.prod bd.input (P.prod bd.out listRep)) bd.pos
      fun _ ↦ (.inr PUnit.unit : (p + y.{u, u}).A))
    (htag : (Lens.id (p + y.{u, u})).IsAdmissible C bd bd.pos bd.idx) {init : α → β}
    (hinit : C.Hom bd.input bd.out init) {list : α → List ε} (hlist : C.Hom bd.input listRep list)
    (invariant : α → β → List ε → Prop)
    (invariant_init : ∀ input ∈ s, invariant input (init input) (list input))
    (invariant_mem : ∀ input ∈ s, ∀ acc head tail, head :: tail <:+ list input →
      invariant input acc (head :: tail) → (input, acc, head) ∈ t)
    (invariant_step : ∀ input ∈ s, ∀ acc head tail, head :: tail <:+ list input →
      invariant input acc (head :: tail) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step input acc head)
          fun acc' ↦ invariant input acc' tail)
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ acc rest, rest <:+ list input → invariant input acc rest →
        HasSize.size bd.out acc ≤ bound input) :
    IsPolyRealizableWithSilentOn C bd allows s fun input ↦
      (list input).foldlM (step input) (init input) :=
  let ⟨ticked, hticked, herase⟩ := hstep
  ⟨_, hticked.foldlM hrep htick htag hinit hlist invariant invariant_init invariant_mem
    (fun input hinput acc head tail hsuffix hinv =>
      (FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent allows _ _).mpr
        ((herase (input, acc, head)).symm ▸
          invariant_step input hinput acc head tail hsuffix hinv))
    invariant_le, fun input => by
      rw [Handler.liftM_eraseSilent_foldlM]
      exact congrArg (fun f => (list input).foldlM f (init input))
        (funext fun acc => funext fun head => herase (input, acc, head))⟩

/-- A monadic search over `list input`, whose step has a polynomial run with silent calls on `t`,
has a polynomial run with silent calls on `s`. The domain `t` contains each input in `s` paired
with each element of its list. The run makes the silent call after each step that returns `none`,
which `htick` names at the loop state. -/
theorem findSomeM? (hrep : IsListRep elemRep listRep)
    (hfound : C.Hom (O.option bd.out) (S.sum (O.option bd.out) bd.out)
      fun found ↦ found.elim (Sum.inl found) Sum.inr)
    {step : α → ε → FreeM p (Option β)} {t : Set (α × ε)}
    (hstep : IsPolyRealizableWithSilentOn C ((bd.withInput (P.prod bd.input elemRep)).withOut
      (O.option bd.out)) allows t fun x ↦ step x.1 x.2)
    (htick : C.Hom (P.prod bd.input listRep) bd.pos
      fun _ ↦ (.inr PUnit.unit : (p + y.{u, u}).A))
    (htag : (Lens.id (p + y.{u, u})).IsAdmissible C (bd.withOut (O.option bd.out)) bd.pos bd.idx)
    {list : α → List ε} (hlist : C.Hom bd.input listRep list)
    (hmem : ∀ input ∈ s, ∀ head ∈ list input, (input, head) ∈ t) :
    IsPolyRealizableWithSilentOn C (bd.withOut (O.option bd.out)) allows s fun input ↦
      (list input).findSomeM? (step input) :=
  let ⟨ticked, hticked, herase⟩ := hstep
  ⟨_, hticked.findSomeM? hrep hfound htick htag hlist hmem, fun input => by
    rw [Handler.liftM_eraseSilent_findSomeM?]
    exact congrArg (fun f => (list input).findSomeM? f)
      (funext fun head => herase (input, head))⟩

end IsPolyRealizableWithSilentOn

end List

/-! ## Repeated steps -/

section Iterate

variable {p : PFunctor.{0, 0}} {α β : Type} {C : StepClass.{0, v}} [P : C.HasProd] [S : C.HasSum]
  [O : C.HasOption] [C.HasSize] [C.IsDistributive] [C.IsPolySize] [DecidableEq p.A]
  {bd : Boundary C (p + y.{0, 0}) α β} {allows : ∀ position, p.B position → Prop}
  {natRep : C.Str ℕ} {s : Set α}

/-- A step with a polynomial run with silent calls on `t`, repeated `count input` times from
`init input`, has a polynomial run with silent calls on `s`. The run makes the silent call after
each step, which `htick` names at the loop state. The invariant and the rank are those of
`PolyRun.iterateM`, stated on the step with the answers that `allows` admits. -/
theorem IsPolyRealizableWithSilentOn.iterateM (hrep : IsNatRep natRep)
    {step : α → β → FreeM p β}
    {t : Set (α × β)}
    (hstep : IsPolyRealizableWithSilentOn C (bd.withInput (P.prod bd.input bd.out)) allows t
      fun x ↦ step x.1 x.2)
    (htick : C.Hom (P.prod bd.input (P.prod natRep bd.out)) bd.pos
      fun _ ↦ (.inr PUnit.unit : (p + y.{0, 0}).A))
    (htag : (Lens.id (p + y.{0, 0})).IsAdmissible C bd bd.pos bd.idx) {count : α → ℕ}
    (hcount : C.Hom bd.input natRep count) {init : α → β} (hinit : C.Hom bd.input bd.out init)
    (invariant : α → β → ℕ → Prop)
    (invariant_init : ∀ input ∈ s, invariant input (init input) (count input))
    (invariant_mem : ∀ input ∈ s, ∀ value left, left + 1 ≤ count input →
      invariant input value (left + 1) → (input, value) ∈ t)
    (invariant_step : ∀ input ∈ s, ∀ value left, left + 1 ≤ count input →
      invariant input value (left + 1) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step input value) fun value' ↦
          invariant input value' left)
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ value left, left ≤ count input → invariant input value left →
        HasSize.size bd.out value ≤ bound input)
    (rank : α → β → ℕ → ℕ)
    (rank_step : ∀ input ∈ s, ∀ value left, left + 1 ≤ count input →
      invariant input value (left + 1) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step input value) fun value' ↦
          rank input value' left < rank input value (left + 1))
    (rank_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, rank input (init input) (count input) ≤ bound input) :
    IsPolyRealizableWithSilentOn C bd allows s fun input ↦
      Nat.iterateM (count input) (step input) (init input) :=
  let ⟨ticked, hticked, herase⟩ := hstep
  ⟨_, hticked.iterateM hrep htick htag hcount hinit invariant invariant_init invariant_mem
    (fun input hinput value left hleft hinv =>
      (FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent allows _ _).mpr
        ((herase (input, value)).symm ▸ invariant_step input hinput value left hleft hinv))
    invariant_le rank
    (fun input hinput value left hleft hinv =>
      (FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent allows _ _).mpr
        ((herase (input, value)).symm ▸ rank_step input hinput value left hleft hinv))
    rank_le, fun input => by
      rw [Handler.liftM_eraseSilent_iterateM]
      exact congrArg (fun f => Nat.iterateM (count input) f (init input))
        (funext fun value => herase (input, value))⟩

/-- `IsPolyRealizableWithSilentOn.iterateM` when every count is at most its size, as in unary: the
number of steps left is the rank, which the size of the count bounds at the start. -/
theorem IsPolyRealizableWithSilentOn.iterateM_of_le_size (hrep : IsNatRep natRep)
    (hle : ∀ count, count ≤ HasSize.size natRep count) {step : α → β → FreeM p β}
    {t : Set (α × β)}
    (hstep : IsPolyRealizableWithSilentOn C (bd.withInput (P.prod bd.input bd.out)) allows t
      fun x ↦ step x.1 x.2)
    (htick : C.Hom (P.prod bd.input (P.prod natRep bd.out)) bd.pos
      fun _ ↦ (.inr PUnit.unit : (p + y.{0, 0}).A))
    (htag : (Lens.id (p + y.{0, 0})).IsAdmissible C bd bd.pos bd.idx) {count : α → ℕ}
    (hcount : C.Hom bd.input natRep count) {init : α → β} (hinit : C.Hom bd.input bd.out init)
    (invariant : α → β → ℕ → Prop)
    (invariant_init : ∀ input ∈ s, invariant input (init input) (count input))
    (invariant_mem : ∀ input ∈ s, ∀ value left, left + 1 ≤ count input →
      invariant input value (left + 1) → (input, value) ∈ t)
    (invariant_step : ∀ input ∈ s, ∀ value left, left + 1 ≤ count input →
      invariant input value (left + 1) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step input value) fun value' ↦
          invariant input value' left)
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ value left, left ≤ count input → invariant input value left →
        HasSize.size bd.out value ≤ bound input) :
    IsPolyRealizableWithSilentOn C bd allows s fun input ↦
      Nat.iterateM (count input) (step input) (init input) :=
  IsPolyRealizableWithSilentOn.iterateM hrep hstep htick htag hcount hinit invariant invariant_init
    invariant_mem invariant_step invariant_le (fun _ _ left ↦ left)
    (fun _ _ _ _ _ _ ↦ FreeM.wpFold_demonicUnder_of_forall _ (fun _ ↦ Nat.lt_succ_self _) _)
    ⟨fun input ↦ HasSize.size natRep (count input), hcount.isPolyBounded_size,
      fun input _ ↦ hle (count input)⟩

end Iterate

end PFunctor.DynSystem.DynComputation
