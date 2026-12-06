/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Realizability.Basic

/-!
# Closure properties of admissible realizability

Realizability is closed under the operations that leave a machine's dynamics
intact or reindex them by an admissible map, and it transports along refinements
of the ambient step class. A public realization witnesses each closure theorem, such as
`Realization.seqComp` for sequential composition, so that later certificates can extend it.
Each asks of the class exactly the structure its construction consumes. Budget monotonicity and
the bridge from the bounded to the unbounded predicate are in `PolyFun.Realizability.Basic`.

## Main definitions

* `PFunctor.Lens.IsAdmissible`: the position map and the flattened answer pullback of a lens
  are `C`-morphisms.
* `PFunctor.DynSystem.DynComputation.Realization.ofFn`,
  `PFunctor.DynSystem.DynComputation.Realization.precomp`,
  `PFunctor.DynSystem.DynComputation.Realization.mapResult`,
  `PFunctor.DynSystem.DynComputation.Realization.seqComp`,
  `PFunctor.DynSystem.DynComputation.Realization.wrap`,
  `PFunctor.DynSystem.DynComputation.Realization.mapRefines`: the realizations behind the
  closure theorems.
* `PFunctor.DynSystem.DynComputation.Realization.call`: the realization of a single call, on
  `DynComputation.call`. Its state is the input or the result. Needs `IsDistributive` and the
  tag test of `Lens.id`, as a `Lens.IsAdmissible` hypothesis.
* `PFunctor.DynSystem.DynComputation.Realization.withInput`: the realization of
  `DynComputation.withInput`, whose state pairs a state with the input. Needs `IsDistributive`.
* `PFunctor.DynSystem.DynComputation.Realization.sumElim`: the realization of
  `DynComputation.sumElim`, on a sum of inputs and a sum of states. Needs `IsDistributive`.

## Main statements

* `PFunctor.DynSystem.DynComputation.isRealizableBy_ofFn`: an immediately returning program,
  realized by the one-step machine whose states are its own results. Needs the returning map to be
  admissible.
* `PFunctor.DynSystem.DynComputation.IsRealizableBy.precomp` and
  `PFunctor.DynSystem.DynComputation.IsRealizableWithin.precomp`: input precomposition, realized by
  `setInit`. The machine, its state representation, and both of its remaining step maps are
  untouched. Only the initialization obligation changes.
* `PFunctor.DynSystem.DynComputation.IsRealizableBy.mapResult` and
  `PFunctor.DynSystem.DynComputation.IsRealizableWithin.mapResult`: postcomposition on results,
  realized by `mapResult`. The readout gains a `Sum.map` and the transition is unchanged.
* `PFunctor.DynSystem.DynComputation.IsRealizableBy.seqComp` and
  `PFunctor.DynSystem.DynComputation.IsRealizableWithin.seqComp`: **closure under `FreeM.bind`**,
  realized by `seqComp`. The state is the coproduct of the two phases' states, and budgets add.
  Needs `IsDistributive`.
* `PFunctor.DynSystem.DynComputation.IsRealizableBy.wrap` and
  `PFunctor.DynSystem.DynComputation.IsRealizableWithin.wrap`: interface transport along a lens,
  realized by `wrap`. Needs the lens to be `Lens.IsAdmissible`.
* `PFunctor.DynSystem.DynComputation.IsRealizableBy.mono` and
  `PFunctor.DynSystem.DynComputation.IsRealizableWithin.mono'`: transport along a
  `StepClass.Refines`.
* `PFunctor.DynSystem.DynComputation.isRealizableBy_call`: a single call followed by an
  admissible answer map is realizable.

## Implementation notes

Distributivity is consumed where a step map splits on a sum while it retains other data. The
composite `update?` of a sequential composition splits twice: on the state summand, and then on
the first phase's readout, each time retaining the answer index. The transitions of
`Realization.call` and `Realization.sumElim` split on the state summand in the same way, and the
readout of `Realization.withInput` splits on the readout of `R` while it retains the input. The
*readout* side of a sequential composition needs no products at all, only `comp_mem`, `elim_mem`,
and `inr_mem`.

None of this needs a decidable-equality test on interface positions, and that is a
consequence of `update?` being partial: each phase's own transition already returns
`none` on an answer it is not waiting for. The composite therefore inherits the tag test
rather than performing it. With the total `updateFlat` no uniform equation holds and
an equality-test axiom would be forced; see `PolyFun.Realizability.Machine`.

A tag test surfaces where a machine's own transition compares an answer against the
position it exposes. Interface transport is one such place, because pulling an
answer back along a lens must compare it against the position the lens exposes.
That is why `wrap` takes a `Lens.IsAdmissible` hypothesis while `seqComp` takes
none. `Realization.call` and `Realization.loop` are others: their transitions perform the
comparison themselves, and state the test as `(Lens.id p).IsAdmissible`.
-/

@[expose] public section

universe u v v₂

namespace PFunctor

namespace DynSystem.DynComputation

variable {p : PFunctor.{u, u}} {α β : Type u}
  {C : StepClass.{u, v}} [P : C.HasProd] [S : C.HasSum] [O : C.HasOption]
  [DecidableEq p.A] {bd : Boundary C p α β} {program : α → FreeM p β}

/-! ## Immediately returning programs -/

/-- The admissible realization of an immediately returning program. The machine `ofFn f` uses the
result type as its state type, represented by `bd.out`. It initializes to the result, returns it
through the left injection at `head`, and gives `none` at every input to `update?`. -/
@[simps machine state]
def Realization.ofFn {f : α → β} (hf : C.Hom bd.input bd.out f) : Realization C bd where
  machine := DynComputation.ofFn (p := p) f
  state := bd.out
  init_mem := hf
  head_mem := StepClass.HasSum.inl_mem bd.out bd.pos
  update_mem := (StepClass.HasOption.none_mem (bd.stateIdx bd.out) bd.out).congr fun step =>
    (update?_of_view_return (DynComputation.ofFn (p := p) f) (view_ofFn f step.1) step.2).symm

/-- An admissible returning map gives an immediately returning realization,
`Realization.ofFn`. -/
theorem isRealizableBy_ofFn {f : α → β} (hf : C.Hom bd.input bd.out f) :
    IsRealizableBy C bd (fun input => FreeM.pure (f input)) :=
  ⟨Realization.ofFn hf, implements_ofFn f⟩

/-- A constant program is realizable whenever the constant is: the special case
of `isRealizableBy_ofFn` at a constant returning map. -/
theorem isRealizableBy_pure {value : β}
    (hvalue : C.Hom bd.input bd.out fun _ : α => value) :
    IsRealizableBy C bd fun _ : α => (FreeM.pure value : FreeM p β) :=
  isRealizableBy_ofFn hvalue

/-! ## Input precomposition -/

/-- The admissible realization of input precomposition along an admissible map. The machine is
the original one with its initialization precomposed with `f`. Its state representation, its
readout and transition maps, and hence their admissibility proofs, are shared definitionally. -/
@[simps machine state]
def Realization.precomp (R : Realization C bd) {γ : Type u} {inputRep : C.Str γ} {f : γ → α}
    (hf : C.Hom inputRep bd.input f) : Realization C (bd.withInput inputRep) where
  machine := R.machine.contramapInput f
  state := R.state
  init_mem := by
    change C.Hom inputRep R.state (R.machine.init ∘ f)
    exact C.comp_mem hf R.init_mem
  head_mem := R.head_mem
  update_mem := R.update_mem

/-- Input precomposition along an admissible map, realized by `Realization.precomp`. -/
theorem IsRealizableBy.precomp {γ : Type u} {inputRep : C.Str γ} {f : γ → α}
    (h : IsRealizableBy C bd program) (hf : C.Hom inputRep bd.input f) :
    IsRealizableBy C (bd.withInput inputRep) fun input => program (f input) := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R.precomp hf, hR.contramapInput f⟩

/-- Input precomposition preserves the query budget: reindexing inputs performs
no queries of its own. -/
theorem IsRealizableWithin.precomp {γ : Type u} {inputRep : C.Str γ} {f : γ → α}
    {k : ℕ} (h : IsRealizableWithin C bd program k)
    (hf : C.Hom inputRep bd.input f) :
    IsRealizableWithin C (bd.withInput inputRep) (fun input => program (f input)) k := by
  obtain ⟨R, hR⟩ := h
  rw [implementsWithin_iff_implements_and_bound] at hR
  refine ⟨R.precomp hf, ?_⟩
  rw [implementsWithin_iff_implements_and_bound]
  exact ⟨hR.1.contramapInput f, fun input => hR.2 (f input)⟩

/-! ## Result postcomposition -/

/-- The admissible realization of postcomposition on results along an admissible map. The
machine is the original one with its readout postcomposed, which acts on the one-step readout
`β ⊕ p.A` by `Sum.map` and leaves the flattened transition alone. The state representation is
shared. -/
@[simps machine state]
def Realization.mapResult (R : Realization C bd) {γ : Type u} {outRep : C.Str γ} {g : β → γ}
    (hg : C.Hom bd.out outRep g) : Realization C (bd.withOut outRep) where
  machine := R.machine.mapResult g
  state := R.state
  init_mem := R.init_mem
  head_mem := (C.comp_mem R.head_mem
      (StepClass.HasSum.map_mem hg (C.id_mem bd.pos))).congr fun state =>
    (head_mapResult R.machine g state).symm
  update_mem := R.update_mem.congr fun step => (update?_mapResult R.machine g step).symm

/-- Postcomposition on results along an admissible map, realized by `Realization.mapResult`. -/
theorem IsRealizableBy.mapResult {γ : Type u} {outRep : C.Str γ} {g : β → γ}
    (h : IsRealizableBy C bd program) (hg : C.Hom bd.out outRep g) :
    IsRealizableBy C (bd.withOut outRep)
      fun input => FreeM.map g (program input) := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R.mapResult hg, hR.mapResult g⟩

/-- Postcomposition on results preserves the query budget: mapping a returned
value performs no queries of its own. -/
theorem IsRealizableWithin.mapResult {γ : Type u} {outRep : C.Str γ} {g : β → γ}
    {k : ℕ} (h : IsRealizableWithin C bd program k)
    (hg : C.Hom bd.out outRep g) :
    IsRealizableWithin C (bd.withOut outRep)
      (fun input => FreeM.map g (program input)) k := by
  obtain ⟨R, hR⟩ := h
  rw [implementsWithin_iff_implements_and_bound] at hR
  refine ⟨R.mapResult hg, ?_⟩
  rw [implementsWithin_iff_implements_and_bound]
  refine ⟨hR.1.mapResult g, fun input => ?_⟩
  exact (FreeM.isRollBound_map_iff (program input) g k _ _).mpr (hR.2 input)

/-! ## Sequential composition -/

section SeqComp

variable [D : C.IsDistributive] {γ : Type u} {outRep : C.Str γ}
  {program₁ : α → FreeM p β} {program₂ : β → FreeM p γ}

/-- The admissible realization of a sequential composition.

The state is the coproduct of the two phases' states. The readout needs only
`comp_mem`, `elim_mem`, and `inr_mem`, and no products. The partial transition
is where distributivity enters, twice: once to split on the state summand, once to
split on the first phase's readout while retaining the answer index. -/
@[simps machine state]
def Realization.seqComp (R₁ : Realization C bd)
    (R₂ : Realization C (bd.mid outRep)) :
    Realization C (bd.withOut outRep) where
  machine := R₁.machine.seqComp R₂.machine
  state := S.sum R₁.state R₂.state
  init_mem := by
    refine (C.comp_mem R₁.init_mem (S.inl_mem R₁.state R₂.state)).congr ?_
    intro input
    rfl
  head_mem := by
    refine (S.elim_mem
      (C.comp_mem R₁.head_mem
        (S.elim_mem (C.comp_mem R₂.init_mem R₂.head_mem)
          (S.inr_mem outRep bd.pos)))
      R₂.head_mem).congr ?_
    intro state
    cases state with
    | inl state₁ => exact (head_seqComp_inl R₁.machine R₂.machine state₁).symm
    | inr state₂ => exact (head_seqComp_inr R₁.machine R₂.machine state₂).symm
  update_mem := by
    -- The right summand: advance the second phase and re-tag the result.
    have hRight : C.Hom (P.prod R₂.state bd.idx)
        (StepClass.HasOption.option (S.sum R₁.state R₂.state))
        (fun x => Option.map Sum.inr (R₂.machine.update? x)) :=
      C.comp_mem R₂.update_mem
        (StepClass.HasOption.omap_mem (S.inr_mem R₁.state R₂.state))
    -- The left summand, first phase still exposing a query.
    have hQuery : C.Hom (P.prod bd.pos (P.prod R₁.state bd.idx))
        (StepClass.HasOption.option (S.sum R₁.state R₂.state))
        (fun y => Option.map Sum.inl (R₁.machine.update? y.2)) :=
      C.comp_mem (P.snd_mem bd.pos (P.prod R₁.state bd.idx))
        (C.comp_mem R₁.update_mem
          (StepClass.HasOption.omap_mem (S.inl_mem R₁.state R₂.state)))
    -- The left summand, first phase already returned: hand over to the second.
    have hHandoff : C.Hom (P.prod bd.out (P.prod R₁.state bd.idx))
        (StepClass.HasOption.option (S.sum R₁.state R₂.state))
        (fun y => Option.map Sum.inr
          (R₂.machine.update? (R₂.machine.init y.1, y.2.2))) :=
      C.comp_mem
        (P.pair_mem
          (C.comp_mem (P.fst_mem bd.out (P.prod R₁.state bd.idx)) R₂.init_mem)
          (C.comp_mem (P.snd_mem bd.out (P.prod R₁.state bd.idx))
            (P.snd_mem R₁.state bd.idx)))
        hRight
    -- Splitting on the first phase's readout, retaining the state and the index.
    have hLeft : C.Hom (P.prod R₁.state bd.idx)
        (StepClass.HasOption.option (S.sum R₁.state R₂.state))
        (fun x => Sum.elim
          (fun value => Option.map Sum.inr
            (R₂.machine.update? (R₂.machine.init value, x.2)))
          (fun _ : p.A => Option.map Sum.inl (R₁.machine.update? x))
          (R₁.machine.head x.1)) :=
      C.comp_mem
        (P.withInput_mem (C.comp_mem (P.fst_mem R₁.state bd.idx) R₁.head_mem))
        (StepClass.IsDistributive.elimCtx_mem hHandoff hQuery)
    -- Splitting on the state summand.
    refine (StepClass.IsDistributive.elimCtx_mem hLeft hRight).congr ?_
    intro x
    obtain ⟨state, index⟩ := x
    cases state with
    | inl state₁ =>
        exact (update?_seqComp_inl R₁.machine R₂.machine state₁ index).symm
    | inr state₂ =>
        exact (update?_seqComp_inr R₁.machine R₂.machine state₂ index).symm

/-- **Closure under `bind`.** A realization of the first phase and a realization of
the second compose into a realization of their sequential composition,
`Realization.seqComp`.

The middle boundary is `bd.mid outRep`: the second phase reads the first's results
and shares its interface. Distributivity is what the composite transition needs,
and only there: the readout side needs no products at all. -/
theorem IsRealizableBy.seqComp (h₁ : IsRealizableBy C bd program₁)
    (h₂ : IsRealizableBy C (bd.mid outRep) program₂) :
    IsRealizableBy C (bd.withOut outRep)
      fun input => FreeM.bind (program₁ input) program₂ := by
  obtain ⟨R₁, hR₁⟩ := h₁
  obtain ⟨R₂, hR₂⟩ := h₂
  exact ⟨R₁.seqComp R₂, hR₁.seqComp hR₂⟩

/-- Sequential composition of bounded realizations, with additive budgets. The
query budget is exactly the one the underlying `ImplementsWithin.seqComp`
supplies. -/
theorem IsRealizableWithin.seqComp {k₁ k₂ : ℕ}
    (h₁ : IsRealizableWithin C bd program₁ k₁)
    (h₂ : IsRealizableWithin C (bd.mid outRep) program₂ k₂) :
    IsRealizableWithin C (bd.withOut outRep)
      (fun input => FreeM.bind (program₁ input) program₂) (k₁ + k₂) := by
  obtain ⟨R₁, hR₁⟩ := h₁
  obtain ⟨R₂, hR₂⟩ := h₂
  exact ⟨R₁.seqComp R₂, hR₁.seqComp hR₂⟩

end SeqComp

/-! ## Retaining the input -/

section WithInput

variable [C.IsDistributive]

/-- The admissible realization of `DynComputation.withInput`. The state pairs the state of `R`
with the input, represented by the product. Initialization pairs `R`'s with the identity. The
readout attaches the carried input to a returned value, a case analysis in context that needs
distributivity. The transition steps the first component and keeps the second, through the strength
of `Option`. -/
@[simps machine state]
def Realization.withInput (R : Realization C bd) :
    Realization C (bd.withOut (P.prod bd.out bd.input)) where
  machine := R.machine.withInput
  state := P.prod R.state bd.input
  init_mem := P.withInput_mem R.init_mem
  head_mem := by
    refine (C.comp_mem (P.pairRight_mem R.head_mem)
      (StepClass.IsDistributive.elimCtx_mem (S.inl_mem (P.prod bd.out bd.input) bd.pos)
        (C.comp_mem (P.fst_mem bd.pos bd.input)
          (S.inr_mem (P.prod bd.out bd.input) bd.pos)))).congr ?_
    rintro ⟨state, input⟩
    rw [head_withInput, Function.comp_apply]
    rcases R.machine.head state with value | position <;> rfl
  update_mem := by
    have hexchange : C.Hom (P.prod (P.prod R.state bd.input) bd.idx)
        (P.prod (P.prod R.state bd.idx) bd.input) fun x ↦ ((x.1.1, x.2), x.1.2) :=
      P.pair_mem
        (P.pair_mem (C.comp_mem (P.fst_mem _ bd.idx) (P.fst_mem R.state bd.input))
          (P.snd_mem _ bd.idx))
        (C.comp_mem (P.fst_mem _ bd.idx) (P.snd_mem R.state bd.input))
    refine (C.comp_mem hexchange (C.comp_mem (P.pairRight_mem R.update_mem)
      (StepClass.HasOption.omapCtx_mem (C.id_mem (P.prod R.state bd.input))))).congr ?_
    rintro ⟨⟨state, input⟩, index⟩
    exact (update?_withInput R.machine (state, input) index).symm

end WithInput

/-! ## Case analysis on the input -/

section SumElim

variable [C.IsDistributive] {γ : Type u} {inputRep : C.Str γ}

/-- The admissible realization of case analysis on the input, `DynComputation.sumElim`. The
input is represented by the sum of the two input representations, and the state by the sum of the
two state representations. Initialization and the readout act summandwise. The transition splits
on the state summand while it retains the answer index, which needs distributivity. -/
@[simps machine state]
def Realization.sumElim (R₁ : Realization C bd) (R₂ : Realization C (bd.withInput inputRep)) :
    Realization C (bd.withInput (S.sum bd.input inputRep)) where
  machine := R₁.machine.sumElim R₂.machine
  state := S.sum R₁.state R₂.state
  init_mem := StepClass.HasSum.map_mem R₁.init_mem R₂.init_mem
  head_mem := by
    refine (S.elim_mem R₁.head_mem R₂.head_mem).congr ?_
    rintro (state | state)
    · exact (head_sumElim_inl R₁.machine R₂.machine state).symm
    · exact (head_sumElim_inr R₁.machine R₂.machine state).symm
  update_mem := by
    refine (StepClass.IsDistributive.elimCtx_mem
      (C.comp_mem R₁.update_mem (O.omap_mem (S.inl_mem R₁.state R₂.state)))
      (C.comp_mem R₂.update_mem (O.omap_mem (S.inr_mem R₁.state R₂.state)))).congr ?_
    rintro ⟨state | state, index⟩
    · exact (update?_sumElim_inl R₁.machine R₂.machine state index).symm
    · exact (update?_sumElim_inr R₁.machine R₂.machine state index).symm

end SumElim

/-! ## Interface transport -/

section Wrap

variable {q : PFunctor.{u, u}} [DecidableEq q.A]

variable (posRep : C.Str q.A) (idxRep : C.Str q.Idx)

/-- A lens is `C`-admissible, relative to a boundary for its source interface and
representations for its target interface, when its position map and its flattened
index pullback are `C`-morphisms.

Two fields rather than one existential: the pullback is uniquely determined by the
lens, so it is `Lens.pullHeadIdx` and only its admissibility is a hypothesis.

Admissible lenses compose from products, sums and optional values alone
(`Lens.IsAdmissible.comp`, in `PolyFun.Realizability.Interface`). Identities are different.
`pullHeadIdx` compares the incoming answer's tag against the position the lens exposes, so
even the *identity* lens's pullback performs a decidable equality test on positions, and
that is exactly the operation the rest of this layer is designed not to require of a step
class. The admissibility of `Lens.id p`, the tag test, is therefore a genuine hypothesis
about the class, satisfiable by every realistic one but not derivable from the mixins.
That is also why `seqComp` needs no such hypothesis: each phase's own `update?` performs
its own tag test internally. -/
structure _root_.PFunctor.Lens.IsAdmissible (C : StepClass.{u, v}) [C.HasProd]
    [C.HasSum] [C.HasOption] {p q : PFunctor.{u, u}} [DecidableEq q.A]
    {α β : Type u} (bd : Boundary C p α β) (posRep : C.Str q.A)
    (idxRep : C.Str q.Idx) (lens : Lens p q) : Prop where
  /-- The position map is admissible. -/
  onPos : C.Hom bd.pos posRep lens.toFunA
  /-- The flattened index pullback is admissible. -/
  onPull : C.Hom (StepClass.HasProd.prod bd.head idxRep)
    (StepClass.HasOption.option bd.idx) (lens.pullHeadIdx β)

/-- The admissible realization of interface transport along an admissible lens. The readout is
post-composed with the lens's position map; the transition pulls an answer back along the lens
before feeding it to the underlying computation. The state representation is shared.

The resolved case needs no constant-map axiom: `pullHeadIdx` returns `none` at a
resolved readout, and the underlying `update?` is `none` there anyway. -/
@[simps machine state]
def Realization.wrap (R : Realization C bd) {posRep : C.Str q.A} {idxRep : C.Str q.Idx}
    {lens : Lens p q} (hlens : lens.IsAdmissible C bd posRep idxRep) :
    Realization C (bd.withInterface posRep idxRep) where
  machine := R.machine.wrap lens
  state := R.state
  init_mem := R.init_mem
  head_mem := (C.comp_mem R.head_mem
      (S.map_mem (C.id_mem bd.out) hlens.onPos)).congr fun state =>
    (head_wrap R.machine lens state).symm
  update_mem := by
    refine (C.comp_mem
      (P.withInput_mem (C.comp_mem (P.pairRight_mem R.head_mem) hlens.onPull))
      (StepClass.HasOption.obindCtx_mem
        (C.comp_mem
          (P.pair_mem
            (C.comp_mem (P.snd_mem bd.idx (P.prod R.state idxRep))
              (P.fst_mem R.state idxRep))
            (P.fst_mem bd.idx (P.prod R.state idxRep)))
          R.update_mem))).congr ?_
    intro x
    obtain ⟨state, index⟩ := x
    obtain ⟨iposition, idirection⟩ := index
    exact (update?_wrap R.machine lens state iposition idirection).symm

/-- Interface transport along an admissible lens, realized by `Realization.wrap`. -/
theorem IsRealizableBy.wrap {lens : Lens p q}
    (hlens : lens.IsAdmissible C bd posRep idxRep)
    (h : IsRealizableBy C bd program) :
    IsRealizableBy C (bd.withInterface posRep idxRep)
      fun input => (program input).mapLens lens := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R.wrap hlens, hR.wrap lens⟩

/-- Interface transport preserves the query budget: a lens relabels positions and
reindexes directions, leaving the branching structure alone. -/
theorem IsRealizableWithin.wrap {lens : Lens p q} {k : ℕ}
    (hlens : lens.IsAdmissible C bd posRep idxRep)
    (h : IsRealizableWithin C bd program k) :
    IsRealizableWithin C (bd.withInterface posRep idxRep)
      (fun input => (program input).mapLens lens) k := by
  obtain ⟨R, hR⟩ := h
  rw [implementsWithin_iff_implements_and_bound] at hR
  refine ⟨R.wrap hlens, ?_⟩
  rw [implementsWithin_iff_implements_and_bound]
  exact ⟨hR.1.wrap lens, fun input => FreeM.isTotalRollBound_mapLens lens _ (hR.2 input)⟩

end Wrap

/-! ## A single call -/

section Call

variable [C.IsDistributive] {query : α → p.A} {answer : α × p.Idx → β}

/-- The admissible realization of a single call: the machine `DynComputation.call` makes the call
`query input` and returns `answer (input, index)` at the answer `index`. Its state is the input
before the call and the result after it, represented by `S.sum bd.input bd.out`.

The transition checks that an answer is tagged with the position of the call. That tag test is
the pullback of the identity lens, so the hypothesis is that the identity lens is
`Lens.IsAdmissible`; the mixins do not provide it. Distributivity lets the transition dispatch
on the state while it retains the answer index. -/
@[simps machine state]
def Realization.call (hquery : C.Hom bd.input bd.pos query)
    (hanswer : C.Hom (P.prod bd.input bd.idx) bd.out answer)
    (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx) : Realization C bd where
  machine :=
    DynComputation.call query fun input direction ↦ answer (input, ⟨query input, direction⟩)
  state := S.sum bd.input bd.out
  init_mem := S.inl_mem bd.input bd.out
  head_mem := by
    refine (S.elim_mem (C.comp_mem hquery (S.inr_mem bd.out bd.pos))
      (S.inl_mem bd.out bd.pos)).congr ?_
    intro state
    cases state <;> simp [head_eq_sumMap_view]
  update_mem := by
    -- Before the call: check the tag against the call, then return the answer map's value.
    have hguard : C.Hom (P.prod bd.input bd.idx) (P.prod (O.option bd.idx) bd.input)
        fun x ↦ ((Lens.id p).pullHeadIdx β (Sum.inr (query x.1), x.2), x.1) :=
      (P.pair_mem (C.comp_mem (P.pairRight_mem (C.comp_mem hquery (S.inr_mem bd.out bd.pos)))
        htag.onPull) (P.fst_mem bd.input bd.idx)).congr fun _ ↦ rfl
    have hreturn : C.Hom (P.prod bd.idx bd.input) (S.sum bd.input bd.out)
        fun y ↦ Sum.inr (answer (y.2, y.1)) :=
      (C.comp_mem (P.swap_mem bd.idx bd.input)
        (C.comp_mem hanswer (S.inr_mem bd.input bd.out))).congr fun _ ↦ rfl
    have hbefore : C.Hom (P.prod bd.input bd.idx) (O.option (S.sum bd.input bd.out))
        fun x ↦ ((Lens.id p).pullHeadIdx β (Sum.inr (query x.1), x.2)).map
          fun index ↦ Sum.inr (answer (x.1, index)) :=
      (C.comp_mem hguard (StepClass.HasOption.omapCtx_mem hreturn)).congr fun _ ↦ rfl
    -- After the call: the machine has returned and takes no step.
    refine (StepClass.IsDistributive.elimCtx_mem hbefore
      (O.none_mem (P.prod bd.out bd.idx) (S.sum bd.input bd.out))).congr ?_
    rintro ⟨state, position, direction⟩
    cases state with
    | inl input =>
        by_cases h : position = query input
        · subst h
          rw [update?_of_view_query _ (view_call_inl _ _ input) direction]
          exact congrArg (Option.map _)
            ((Lens.id p).pullHeadIdx_inr_toFunA β (query input) direction)
        · refine (congrArg (Option.map _)
            ((Lens.id p).pullHeadIdx_inr_of_ne β (query input) h)).trans ?_
          exact (update?_of_view_query_of_ne _ (view_call_inl _ _ input)
            (index := ⟨position, direction⟩) h).symm
    | inr value =>
        exact (update?_of_view_return _ (view_call_inr _ _ value) _).symm

/-- A single call whose query and answer map are admissible is realizable, by
`Realization.call`, when the identity lens is admissible. -/
theorem isRealizableBy_call (hquery : C.Hom bd.input bd.pos query)
    (hanswer : C.Hom (P.prod bd.input bd.idx) bd.out answer)
    (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx) :
    IsRealizableBy C bd fun input ↦
      (FreeM.lift (query input)).bind fun direction ↦
        FreeM.pure (answer (input, ⟨query input, direction⟩)) :=
  ⟨Realization.call hquery hanswer htag, implements_call _ _⟩

end Call

/-! ## Enlarging the step class -/

variable {D : StepClass.{u, v₂}} [D.HasProd] [D.HasSum] [D.HasOption]

/-- A realization for a class translated along a refinement of step classes: the same machine,
with its state representation and its three admissibility proofs translated. -/
@[simps machine state]
def Realization.mapRefines (R : Realization C bd) (Ref : C.Refines D) :
    Realization D (bd.mapRefines Ref) where
  machine := R.machine
  state := Ref.str R.state
  init_mem := Ref.hom R.init_mem
  head_mem := by
    rw [Boundary.head, Boundary.mapRefines, ← Ref.str_sum]
    exact Ref.hom R.head_mem
  update_mem := by
    rw [Boundary.stateIdx, Boundary.mapRefines, ← Ref.str_prod, ← Ref.str_option]
    exact Ref.hom R.update_mem

/-- Realizability transports along a refinement of step classes: a realization by
an admissible machine for a small class is one for every larger class,
`Realization.mapRefines`. -/
theorem IsRealizableBy.mono (Ref : C.Refines D) (h : IsRealizableBy C bd program) :
    IsRealizableBy D (bd.mapRefines Ref) program := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R.mapRefines Ref, hR⟩

/-- Bounded realizability transports along a refinement of step classes. -/
theorem IsRealizableWithin.mono' {k : ℕ} (Ref : C.Refines D)
    (h : IsRealizableWithin C bd program k) :
    IsRealizableWithin D (bd.mapRefines Ref) program k := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R.mapRefines Ref, hR⟩

end DynSystem.DynComputation

end PFunctor
