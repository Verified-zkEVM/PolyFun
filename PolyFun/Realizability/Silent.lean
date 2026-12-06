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
`PFunctor.y`: `IsPolyRealizableWithSilent C bd allows program` holds when a program over `p + y`
with a polynomial run erases to `program` under `Handler.eraseSilent p`. The calls to `p` are
allowed the answers of `allows`, and the silent calls every answer (`allowsLeft allows`).

The closure rules follow the program: a pure value, a map of the result, a change of input, a bind,
a branch, and the loops `List.foldlM`, `List.findSomeM?` and `Nat.iterateM` with no calls of their
own. A polynomial run over `p` gives one with silent calls along an admissible `Lens.inl`
(`IsPolyRealizableWithSilent.of_isPolyRealizableBy`), which is where the calls to `p` come from.
The invariants of the loops are stated on the programs the user writes, with the answers that
`allows` admits: a fold over `p + y` under `allowsLeft allows` is the fold over its erasure under
`allows` (`FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent`).

For a handler `handler` of `p`, handling the program over `p + y` by `handler.sum Handler.silent`
is handling the erased program by `handler` (`Handler.liftM_sum_silent`). A machine-level adequacy
theorem for the handled program over `p + y` is therefore one for `program`.

## Main definitions

* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent`: some program over `p + y` with a
  polynomial run erases to the program.

## Main statements

* `PFunctor.FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent`: the demonic fold under
  `allowsLeft allows` is the demonic fold of the erased program under `allows`.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.of_isPolyRealizableBy`: a
  polynomial run over `p` along an admissible `Lens.inl`.
* `PFunctor.DynSystem.DynComputation.isPolyRealizableWithSilent_ofFn`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.mapResult`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.precomp`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.bindWith`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.branch`: the closure rules of the
  combinators.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.foldlM`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.findSomeM?`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.iterateM`: loops with no calls of
  their own.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilent.iterateM_of_le_size`: the loop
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

variable (C : StepClass.{u, v}) [P : C.HasProd] [S : C.HasSum] [O : C.HasOption] [C.HasSize]
  [DecidableEq p.A]

/-- `program` has a polynomial run with silent calls: some program over `p + y` that has a
polynomial run, under the answers of `allowsLeft allows`, erases to `program`. The boundary
represents the positions and answer indices of `p + y`. -/
def IsPolyRealizableWithSilent (bd : Boundary C (p + y.{u, u}) α β)
    (allows : ∀ position, p.B position → Prop) (program : α → FreeM p β) : Prop :=
  ∃ ticked : α → FreeM (p + y.{u, u}) β,
    IsPolyRealizableBy C bd (allowsLeft allows) ticked ∧
      ∀ input, (ticked input).liftM (Handler.eraseSilent p) = program input

variable {C} {bd : Boundary C (p + y.{u, u}) α β} {allows : ∀ position, p.B position → Prop}
  {program program' : α → FreeM p β}

namespace IsPolyRealizableWithSilent

/-- Polynomial realizability with silent calls depends on the program family only through its
values. -/
theorem congr (h : IsPolyRealizableWithSilent C bd allows program)
    (hprog : ∀ input, program input = program' input) :
    IsPolyRealizableWithSilent C bd allows program' :=
  let ⟨ticked, hticked, herase⟩ := h
  ⟨ticked, hticked, fun input => (herase input).trans (hprog input)⟩

/-- A polynomial run over `p` gives one with silent calls, relabelled along `Lens.inl`. The lens is
admissible at the representations of the positions and answer indices of `p + y`. -/
theorem of_isPolyRealizableBy {bd : Boundary C p α β}
    {posRep : C.Str (p + y.{u, u}).A} {idxRep : C.Str (p + y.{u, u}).Idx}
    (h : IsPolyRealizableBy C bd allows program)
    (hlens : (Lens.inl (P := p) (Q := y.{u, u})).IsAdmissible C bd posRep idxRep) :
    IsPolyRealizableWithSilent C (bd.withInterface posRep idxRep) allows program :=
  ⟨fun input => (program input).mapLens Lens.inl,
    h.wrap (allowsQ := allowsLeft allows) hlens fun _ _ hdirection => hdirection,
    fun input => Handler.liftM_mapLens_inl_eraseSilent (program input)⟩

end IsPolyRealizableWithSilent

/-! ## The combinators -/

section Combinators

/-- A program that returns the value of an admissible map has a polynomial run with silent calls.
-/
theorem isPolyRealizableWithSilent_ofFn [C.IsPolySize] {f : α → β}
    (hf : C.Hom bd.input bd.out f) :
    IsPolyRealizableWithSilent C bd allows fun input => pure (f input) :=
  ⟨fun input => pure (f input), isPolyRealizableBy_ofFn hf, fun _ => rfl⟩

namespace IsPolyRealizableWithSilent

/-- Mapping the result of a program by an admissible map keeps a polynomial run with silent calls.
-/
theorem mapResult (h : IsPolyRealizableWithSilent C bd allows program) {γ : Type u}
    {outRep : C.Str γ} {g : β → γ} (hg : C.Hom bd.out outRep g) :
    IsPolyRealizableWithSilent C (bd.withOut outRep) allows fun input => g <$> program input :=
  let ⟨ticked, hticked, herase⟩ := h
  ⟨fun input => g <$> ticked input, hticked.mapResult hg, fun input => by
    simp only [FreeM.liftM_map, herase]⟩

/-- Running a program at an admissible map of the input keeps a polynomial run with silent calls.
-/
theorem precomp [C.IsPolySize] (h : IsPolyRealizableWithSilent C bd allows program) {γ : Type u}
    {inputRep : C.Str γ} {f : γ → α} (hf : C.Hom inputRep bd.input f) :
    IsPolyRealizableWithSilent C (bd.withInput inputRep) allows fun input => program (f input) :=
  let ⟨ticked, hticked, herase⟩ := h
  ⟨fun input => ticked (f input), hticked.precomp hf, fun input => herase (f input)⟩

/-- A bind whose continuation reads the input has a polynomial run with silent calls when both
parts have one. The continuation runs on the result paired with the input, `(value, input)`. -/
theorem bindWith [C.IsDistributive] [C.IsPolySize] {γ : Type u} {outRep : C.Str γ}
    {next : α → β → FreeM p γ} (h₁ : IsPolyRealizableWithSilent C bd allows program)
    (h₂ : IsPolyRealizableWithSilent C (bd.strongMid outRep) allows fun pair =>
      next pair.2 pair.1) :
    IsPolyRealizableWithSilent C (bd.withOut outRep) allows fun input =>
      program input >>= next input :=
  let ⟨ticked₁, hticked₁, herase₁⟩ := h₁
  let ⟨ticked₂, hticked₂, herase₂⟩ := h₂
  ⟨fun input => ticked₁ input >>= fun value => ticked₂ (value, input),
    hticked₁.bindWith (next := fun input value => ticked₂ (value, input)) hticked₂, fun input => by
      simp only [FreeM.liftM_bind, herase₁, herase₂]⟩

/-- Case analysis on an admissible sum-valued test of the input has a polynomial run with silent
calls when both branches have one. -/
theorem branch [C.IsDistributive] [C.IsPolySize] {γ δ : Type u} {inputRep : C.Str γ}
    {testRep : C.Str δ} {test : δ → α ⊕ γ} {program₁ : α → FreeM p β}
    {program₂ : γ → FreeM p β} (h₁ : IsPolyRealizableWithSilent C bd allows program₁)
    (h₂ : IsPolyRealizableWithSilent C (bd.withInput inputRep) allows program₂)
    (htest : C.Hom testRep (S.sum bd.input inputRep) test) :
    IsPolyRealizableWithSilent C (bd.withInput testRep) allows fun input =>
      Sum.elim program₁ program₂ (test input) :=
  let ⟨ticked₁, hticked₁, herase₁⟩ := h₁
  let ⟨ticked₂, hticked₂, herase₂⟩ := h₂
  ⟨fun input => Sum.elim ticked₁ ticked₂ (test input), hticked₁.branch hticked₂ htest,
    fun input => by
      dsimp only
      cases test input with
      | inl value => exact herase₁ value
      | inr value => exact herase₂ value⟩

end IsPolyRealizableWithSilent

end Combinators

/-! ## Loops over lists -/

section List

variable [C.IsDistributive] [C.IsPolySize] {ε : Type u} {elemRep : C.Str ε}
  {listRep : C.Str (List ε)}

namespace IsPolyRealizableWithSilent

/-- A monadic left fold over `list input` from `init input`, whose step has a polynomial run with
silent calls, has a polynomial run with silent calls. The run makes the silent call after each step,
which `htick` names at the loop state. The invariant is that of `PolyRun.foldlM`, stated on the
step with the answers that `allows` admits. -/
theorem foldlM (hrep : IsListRep elemRep listRep) {step : α → β → ε → FreeM p β}
    (hstep : IsPolyRealizableWithSilent C (bd.withInput (P.prod bd.input (P.prod bd.out elemRep)))
      allows fun x ↦ step x.1 x.2.1 x.2.2)
    (htick : C.Hom (P.prod bd.input (P.prod bd.out listRep)) bd.pos
      fun _ ↦ (.inr PUnit.unit : (p + y.{u, u}).A))
    (htag : (Lens.id (p + y.{u, u})).IsAdmissible C bd bd.pos bd.idx) {init : α → β}
    (hinit : C.Hom bd.input bd.out init) {list : α → List ε} (hlist : C.Hom bd.input listRep list)
    (invariant : α → β → List ε → Prop)
    (invariant_init : ∀ input, invariant input (init input) (list input))
    (invariant_step : ∀ input acc head tail, head :: tail <:+ list input →
      invariant input acc (head :: tail) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step input acc head)
          fun acc' ↦ invariant input acc' tail)
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input acc rest, rest <:+ list input → invariant input acc rest →
        HasSize.size bd.out acc ≤ bound input) :
    IsPolyRealizableWithSilent C bd allows fun input ↦
      (list input).foldlM (step input) (init input) :=
  let ⟨ticked, hticked, herase⟩ := hstep
  ⟨_, hticked.foldlM hrep htick htag hinit hlist invariant invariant_init
    (fun input acc head tail hsuffix hinv =>
      (FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent allows _ _).mpr
        ((herase (input, acc, head)).symm ▸ invariant_step input acc head tail hsuffix hinv))
    invariant_le, fun input => by
      rw [Handler.liftM_eraseSilent_foldlM]
      exact congrArg (fun f => (list input).foldlM f (init input))
        (funext fun acc => funext fun head => herase (input, acc, head))⟩

/-- A monadic search over `list input`, whose step has a polynomial run with silent calls, has a
polynomial run with silent calls. The run makes the silent call after each step that returns
`none`, which `htick` names at the loop state. -/
theorem findSomeM? (hrep : IsListRep elemRep listRep)
    (hfound : C.Hom (O.option bd.out) (S.sum (O.option bd.out) bd.out)
      fun found ↦ found.elim (Sum.inl found) Sum.inr)
    {step : α → ε → FreeM p (Option β)}
    (hstep : IsPolyRealizableWithSilent C ((bd.withInput (P.prod bd.input elemRep)).withOut
      (O.option bd.out)) allows fun x ↦ step x.1 x.2)
    (htick : C.Hom (P.prod bd.input listRep) bd.pos
      fun _ ↦ (.inr PUnit.unit : (p + y.{u, u}).A))
    (htag : (Lens.id (p + y.{u, u})).IsAdmissible C (bd.withOut (O.option bd.out)) bd.pos bd.idx)
    {list : α → List ε} (hlist : C.Hom bd.input listRep list) :
    IsPolyRealizableWithSilent C (bd.withOut (O.option bd.out)) allows fun input ↦
      (list input).findSomeM? (step input) :=
  let ⟨ticked, hticked, herase⟩ := hstep
  ⟨_, hticked.findSomeM? hrep hfound htick htag hlist, fun input => by
    rw [Handler.liftM_eraseSilent_findSomeM?]
    exact congrArg (fun f => (list input).findSomeM? f)
      (funext fun head => herase (input, head))⟩

end IsPolyRealizableWithSilent

end List

/-! ## Repeated steps -/

section Iterate

variable {p : PFunctor.{0, 0}} {α β : Type} {C : StepClass.{0, v}} [P : C.HasProd] [S : C.HasSum]
  [O : C.HasOption] [C.HasSize] [C.IsDistributive] [C.IsPolySize] [DecidableEq p.A]
  {bd : Boundary C (p + y.{0, 0}) α β} {allows : ∀ position, p.B position → Prop}
  {natRep : C.Str ℕ}

/-- A step with a polynomial run with silent calls, repeated `count input` times from
`init input`, has a polynomial run with silent calls. The run makes the silent call after each
step, which `htick` names at the loop state. The invariant and the rank are those of
`PolyRun.iterateM`, stated on the step with the answers that `allows` admits. -/
theorem IsPolyRealizableWithSilent.iterateM (hrep : IsNatRep natRep)
    {step : α → β → FreeM p β}
    (hstep : IsPolyRealizableWithSilent C (bd.withInput (P.prod bd.input bd.out)) allows
      fun x ↦ step x.1 x.2)
    (htick : C.Hom (P.prod bd.input (P.prod natRep bd.out)) bd.pos
      fun _ ↦ (.inr PUnit.unit : (p + y.{0, 0}).A))
    (htag : (Lens.id (p + y.{0, 0})).IsAdmissible C bd bd.pos bd.idx) {count : α → ℕ}
    (hcount : C.Hom bd.input natRep count) {init : α → β} (hinit : C.Hom bd.input bd.out init)
    (invariant : α → β → ℕ → Prop)
    (invariant_init : ∀ input, invariant input (init input) (count input))
    (invariant_step : ∀ input value left, left + 1 ≤ count input →
      invariant input value (left + 1) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step input value) fun value' ↦
          invariant input value' left)
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input value left, left ≤ count input → invariant input value left →
        HasSize.size bd.out value ≤ bound input)
    (rank : α → β → ℕ → ℕ)
    (rank_step : ∀ input value left, left + 1 ≤ count input →
      invariant input value (left + 1) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step input value) fun value' ↦
          rank input value' left < rank input value (left + 1))
    (rank_le : IsPolyBounded bd.input fun input ↦ rank input (init input) (count input)) :
    IsPolyRealizableWithSilent C bd allows fun input ↦
      Nat.iterateM (count input) (step input) (init input) :=
  let ⟨ticked, hticked, herase⟩ := hstep
  ⟨_, hticked.iterateM hrep htick htag hcount hinit invariant invariant_init
    (fun input value left hleft hinv =>
      (FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent allows _ _).mpr
        ((herase (input, value)).symm ▸ invariant_step input value left hleft hinv))
    invariant_le rank
    (fun input value left hleft hinv =>
      (FreeM.wpFold_demonicUnder_allowsLeft_eraseSilent allows _ _).mpr
        ((herase (input, value)).symm ▸ rank_step input value left hleft hinv))
    rank_le, fun input => by
      rw [Handler.liftM_eraseSilent_iterateM]
      exact congrArg (fun f => Nat.iterateM (count input) f (init input))
        (funext fun value => herase (input, value))⟩

@[deprecated (since := "2026-12-05")]
alias IsPolyRealizableWithSilent.iterate := IsPolyRealizableWithSilent.iterateM

/-- `IsPolyRealizableWithSilent.iterateM` when every count is at most its size, as in unary: the
number of steps left is the rank, which the size of the count bounds at the start. -/
theorem IsPolyRealizableWithSilent.iterateM_of_le_size (hrep : IsNatRep natRep)
    (hle : ∀ count, count ≤ HasSize.size natRep count) {step : α → β → FreeM p β}
    (hstep : IsPolyRealizableWithSilent C (bd.withInput (P.prod bd.input bd.out)) allows
      fun x ↦ step x.1 x.2)
    (htick : C.Hom (P.prod bd.input (P.prod natRep bd.out)) bd.pos
      fun _ ↦ (.inr PUnit.unit : (p + y.{0, 0}).A))
    (htag : (Lens.id (p + y.{0, 0})).IsAdmissible C bd bd.pos bd.idx) {count : α → ℕ}
    (hcount : C.Hom bd.input natRep count) {init : α → β} (hinit : C.Hom bd.input bd.out init)
    (invariant : α → β → ℕ → Prop)
    (invariant_init : ∀ input, invariant input (init input) (count input))
    (invariant_step : ∀ input value left, left + 1 ≤ count input →
      invariant input value (left + 1) →
        FreeM.wpFold (OpSpec.demonicUnder allows) (step input value) fun value' ↦
          invariant input value' left)
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input value left, left ≤ count input → invariant input value left →
        HasSize.size bd.out value ≤ bound input) :
    IsPolyRealizableWithSilent C bd allows fun input ↦
      Nat.iterateM (count input) (step input) (init input) :=
  IsPolyRealizableWithSilent.iterateM hrep hstep htick htag hcount hinit invariant invariant_init
    invariant_step invariant_le (fun _ _ left ↦ left)
    (fun _ _ _ _ _ ↦ FreeM.wpFold_demonicUnder_of_forall _ (fun _ ↦ Nat.lt_succ_self _) _)
    (hcount.isPolyBounded_size.mono fun input ↦ hle (count input))

@[deprecated (since := "2026-12-05")]
alias IsPolyRealizableWithSilent.iterate_of_le_size :=
  IsPolyRealizableWithSilent.iterateM_of_le_size

end Iterate

end PFunctor.DynSystem.DynComputation
