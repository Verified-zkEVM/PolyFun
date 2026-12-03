/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Realizability.Closure
public import PolyFun.Realizability.PolyRun

/-!
# Combinators for polynomial runs

Each combinator builds a `PolyRun` on the realization that `PolyFun.Realizability.Closure` gives
for the same construction, and an `implements_` theorem names the free program that its machine
implements. The rounds and the space bound come from those of the parts:

* `PolyRun.ofFn` runs an admissible map in no rounds. Its only state is the result.
* `PolyRun.mapResult` postcomposes an admissible map on results. The rounds and the space bound
  are unchanged.
* `PolyRun.call` makes one call computed from the input, then applies an admissible answer map. It
  takes one round. Its space bound needs a polynomial bound on the size of the result at every
  allowed answer. `PolyRun.exists_size_answer_le_of_size_idx_le` derives one from a polynomial
  bound on the size of the allowed answer indices.
* `PolyRun.wrap` relabels a run along an admissible lens. A contract pulls every allowed answer
  back to an allowed answer of the source run. The rounds and the space bound are unchanged.
  `PolyRun.inl` and `PolyRun.inr` embed a run into a sum of interfaces.

## Main definitions

* `PFunctor.DynSystem.DynComputation.PolyRun.ofFn`: the run of an admissible map.
* `PFunctor.DynSystem.DynComputation.PolyRun.mapResult`: postcomposition on results.
* `PFunctor.DynSystem.DynComputation.PolyRun.call`: the run of a single call.
* `PFunctor.DynSystem.DynComputation.PolyRun.wrap`, `PFunctor.DynSystem.DynComputation.PolyRun.inl`,
  `PFunctor.DynSystem.DynComputation.PolyRun.inr`: relabelling along a lens.

## Main statements

* `PFunctor.DynSystem.DynComputation.PolyRun.implements_ofFn`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_mapResult`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_call`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_wrap`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_inl`,
  `PFunctor.DynSystem.DynComputation.PolyRun.implements_inr`: the programs the combinators run.
* `PFunctor.DynSystem.DynComputation.PolyRun.exists_size_answer_le_of_size_idx_le`: a polynomial
  bound on the size of the allowed answer indices bounds the results of an admissible answer map.
-/

@[expose] public section

universe u v

namespace PFunctor.DynSystem.DynComputation

open StepClass

variable {p : PFunctor.{u, u}} [DecidableEq p.A] {α β : Type u}
  {C : StepClass.{u, v}} [P : C.HasProd] [S : C.HasSum] [O : C.HasOption] [C.HasSize]
  {bd : Boundary C p α β} {allows : ∀ position, p.B position → Prop}

namespace PolyRun

/-! ## Admissible maps -/

/-- The polynomial run of an admissible map, on `Realization.ofFn`. The machine returns
`f input` at once, so the run takes no rounds and its only state is the result. -/
@[simps rounds space]
def ofFn [C.IsPolySize] {f : α → β} (hf : C.Hom bd.input bd.out f) : PolyRun C bd allows where
  toRealization := Realization.ofFn hf
  rounds _ := 0
  resolves input := resolvesInUnder_return _ allows 0 _ (f input) (view_init_ofFn f input)
  rounds_poly := isPolyBounded_const bd.input 0
  space input := HasSize.size bd.out (f input)
  space_le input reached hreach := by
    rw [hreach.eq_of_view_eq_inl (view_init_ofFn f input)]
    rfl
  space_poly := hf.isPolyBounded_size

/-- The run of an admissible map implements the program that returns its value. -/
theorem implements_ofFn [C.IsPolySize] {f : α → β} (hf : C.Hom bd.input bd.out f) :
    (ofFn (allows := allows) hf).machine.Implements fun input => FreeM.pure (f input) :=
  DynComputation.implements_ofFn f

/-! ## Result postcomposition -/

/-- Postcomposition of a polynomial run with an admissible map on results, on
`Realization.mapResult`. The machine has the same states and the same queries, so the rounds and
the space bound are unchanged. -/
@[simps rounds space]
def mapResult (R : PolyRun C bd allows) {γ : Type u} {outRep : C.Str γ} {g : β → γ}
    (hg : C.Hom bd.out outRep g) : PolyRun C (bd.withOut outRep) allows where
  toRealization := R.toRealization.mapResult hg
  rounds := R.rounds
  resolves input := (resolvesInUnder_mapResult_iff R.machine allows _ _).mpr (R.resolves input)
  rounds_poly := R.rounds_poly
  space := R.space
  space_le input reached hreach :=
    R.space_le input reached ((reachableUnder_mapResult_iff R.machine allows _ _).mp hreach)
  space_poly := R.space_poly

/-- Postcomposition maps the result of the implemented program. -/
theorem implements_mapResult (R : PolyRun C bd allows) {γ : Type u} {outRep : C.Str γ}
    {g : β → γ} (hg : C.Hom bd.out outRep g) {program : α → FreeM p β}
    (h : R.machine.Implements program) :
    (R.mapResult hg).machine.Implements fun input => FreeM.map g (program input) :=
  h.mapResult g

/-! ## A single call -/

section Call

variable [C.IsDistributive] [C.IsPolySize] {query : α → p.A} {answer : α × p.Idx → β}

omit [DecidableEq p.A] [C.IsDistributive] in
/-- A polynomial bound on the size of the allowed answer indices bounds the results of an
admissible answer map at the allowed answers. The conclusion is the hypothesis `out_le` of
`PolyRun.call`. -/
theorem exists_size_answer_le_of_size_idx_le
    (hanswer : C.Hom (P.prod bd.input bd.idx) bd.out answer)
    (idx_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input direction, allows (query input) direction →
        HasSize.size bd.idx ⟨query input, direction⟩ ≤ bound input) :
    ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input direction, allows (query input) direction →
        HasSize.size bd.out (answer (input, ⟨query input, direction⟩)) ≤ bound input := by
  obtain ⟨idxBound, hidxPoly, hidx⟩ := idx_le
  obtain ⟨c₁, d₁, h₁⟩ := hanswer.isPolyBounded_size
  obtain ⟨c₂, d₂, h₂⟩ := IsPolySize.size_prod_le bd.input bd.idx
  refine ⟨fun input => c₁ * (c₂ * (HasSize.size bd.input input + idxBound input + 1) ^ d₂ + 1) ^ d₁,
    (((isPolyBounded_size bd.input).add hidxPoly).mul_succ_pow c₂ d₂).mul_succ_pow c₁ d₁,
    fun input direction hallows => (h₁ _).trans ?_⟩
  dsimp only
  gcongr
  refine (h₂ _ _).trans ?_
  gcongr
  exact hidx input direction hallows

/-- The polynomial run of a single call, on `Realization.call`: the call `query input`, then the
value `answer (input, index)` at the answer `index`. The run takes one round. Its states are the
input and the results at the allowed answers.

The hypothesis `out_le` bounds the size of the result at every allowed answer by a polynomial in
the input. The space bound needs it, because the states after the call hold those results and an
interface can allow answers of any size. `exists_size_answer_le_of_size_idx_le` derives it from a
polynomial bound on the size of the allowed answer indices. It can also hold when the answer indices
have no such bound, for an answer map that discards or truncates large answers. -/
@[simps! rounds]
noncomputable def call (hquery : C.Hom bd.input bd.pos query)
    (hanswer : C.Hom (P.prod bd.input bd.idx) bd.out answer)
    (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx)
    (out_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input direction, allows (query input) direction →
        HasSize.size bd.out (answer (input, ⟨query input, direction⟩)) ≤ bound input) :
    PolyRun C bd allows :=
  ofReachableBound (Realization.call hquery hanswer htag) (fun _ => 1)
    (fun input => resolvesInUnder_call _ _ allows input) (isPolyBounded_const bd.input 1) (by
      obtain ⟨outBound, houtPoly, hout⟩ := out_le
      obtain ⟨c, d, hinr⟩ := isPolyBounded_size_inr bd.input bd.out
      refine ⟨fun input => HasSize.size (S.sum bd.input bd.out) (Sum.inl input) +
          c * (outBound input + 1) ^ d,
        (isPolyBounded_size_inl bd.input bd.out).add (houtPoly.mul_succ_pow c d),
        fun input reached hreach => ?_⟩
      rcases eq_inl_or_exists_of_reachableUnder_call hreach with rfl | ⟨direction, hallows, rfl⟩
      · exact Nat.le_add_right _ _
      · refine le_add_left ((hinr _).trans ?_)
        gcongr
        exact hout input direction hallows)

/-- The run of a single call implements the program that makes the call and returns the answer
map's value. -/
theorem implements_call (hquery : C.Hom bd.input bd.pos query)
    (hanswer : C.Hom (P.prod bd.input bd.idx) bd.out answer)
    (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx)
    (out_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input direction, allows (query input) direction →
        HasSize.size bd.out (answer (input, ⟨query input, direction⟩)) ≤ bound input) :
    (call hquery hanswer htag out_le).machine.Implements fun input =>
      (FreeM.lift (query input)).bind fun direction =>
        FreeM.pure (answer (input, ⟨query input, direction⟩)) :=
  DynComputation.implements_call _ _

end Call

/-! ## Interface transport -/

section Wrap

variable {q : PFunctor.{u, u}} [DecidableEq q.A] {allowsQ : ∀ position, q.B position → Prop}
  {posRep : C.Str q.A} {idxRep : C.Str q.Idx}

/-- Relabelling a polynomial run along an admissible lens, on `Realization.wrap`. The contract
says that every allowed answer to a relabelled query pulls back to an allowed answer to the source
query. The relabelled machine has the same states, so the rounds and the space bound carry
over. -/
@[simps rounds space]
def wrap (R : PolyRun C bd allows) {lens : Lens p q}
    (hlens : lens.IsAdmissible C bd posRep idxRep)
    (contract : ∀ position direction, allowsQ (lens.toFunA position) direction →
      allows position (lens.toFunB position direction)) :
    PolyRun C (bd.withInterface posRep idxRep) allowsQ where
  toRealization := R.toRealization.wrap hlens
  rounds := R.rounds
  resolves input := (R.resolves input).wrap contract
  rounds_poly := R.rounds_poly
  space := R.space
  space_le input reached hreach := R.space_le input reached (hreach.of_wrap contract)
  space_poly := R.space_poly

/-- Relabelling along a lens relabels the implemented program. -/
theorem implements_wrap (R : PolyRun C bd allows) {lens : Lens p q}
    (hlens : lens.IsAdmissible C bd posRep idxRep)
    (contract : ∀ position direction, allowsQ (lens.toFunA position) direction →
      allows position (lens.toFunB position direction))
    {program : α → FreeM p β} (h : R.machine.Implements program) :
    (R.wrap hlens contract).machine.Implements fun input => (program input).mapLens lens :=
  h.wrap lens

end Wrap

section Inl

variable {q : PFunctor.{u, u}} [DecidableEq (p + q).A]
  {allowsPQ : ∀ position, (p + q).B position → Prop}
  {posRep : C.Str (p + q).A} {idxRep : C.Str (p + q).Idx}

/-- A polynomial run over `p` as a run over the left summand of `p + q`, along `Lens.inl`. The run
covers the answers that the relation on `p + q` allows at left positions. -/
@[simps! rounds space]
def inl (R : PolyRun C bd fun position direction => allowsPQ (Sum.inl position) direction)
    (hlens : (Lens.inl (P := p) (Q := q)).IsAdmissible C bd posRep idxRep) :
    PolyRun C (bd.withInterface posRep idxRep) allowsPQ :=
  R.wrap hlens fun _ _ hallows => hallows

/-- Embedding into the left summand relabels the implemented program along `Lens.inl`. -/
theorem implements_inl
    (R : PolyRun C bd fun position direction => allowsPQ (Sum.inl position) direction)
    (hlens : (Lens.inl (P := p) (Q := q)).IsAdmissible C bd posRep idxRep)
    {program : α → FreeM p β} (h : R.machine.Implements program) :
    (R.inl hlens).machine.Implements fun input => (program input).mapLens Lens.inl :=
  R.implements_wrap hlens _ h

end Inl

section Inr

variable {q : PFunctor.{u, u}} [DecidableEq (q + p).A]
  {allowsQP : ∀ position, (q + p).B position → Prop}
  {posRep : C.Str (q + p).A} {idxRep : C.Str (q + p).Idx}

/-- A polynomial run over `p` as a run over the right summand of `q + p`, along `Lens.inr`. The run
covers the answers that the relation on `q + p` allows at right positions. -/
@[simps! rounds space]
def inr (R : PolyRun C bd fun position direction => allowsQP (Sum.inr position) direction)
    (hlens : (Lens.inr (P := q) (Q := p)).IsAdmissible C bd posRep idxRep) :
    PolyRun C (bd.withInterface posRep idxRep) allowsQP :=
  R.wrap hlens fun _ _ hallows => hallows

/-- Embedding into the right summand relabels the implemented program along `Lens.inr`. -/
theorem implements_inr
    (R : PolyRun C bd fun position direction => allowsQP (Sum.inr position) direction)
    (hlens : (Lens.inr (P := q) (Q := p)).IsAdmissible C bd posRep idxRep)
    {program : α → FreeM p β} (h : R.machine.Implements program) :
    (R.inr hlens).machine.Implements fun input => (program input).mapLens Lens.inr :=
  R.implements_wrap hlens _ h

end Inr

end PolyRun

end PFunctor.DynSystem.DynComputation
