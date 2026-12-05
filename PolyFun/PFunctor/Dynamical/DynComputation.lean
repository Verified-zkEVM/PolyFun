/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Simulation
public import PolyFun.PFunctor.Free.Resumption

/-!
# Returning dynamical computations

A `DynComputation p α β` is a machine with hidden state that, started on an input `a : α`, makes
queries of the interface `p` and may return a value of type `β`. It is a hidden-state
realization of an `α`-indexed family of `Resumption p β` computations, and its denotation
`DynComputation.denote` is that family. The underlying `Machine` runs over the operation-first
polynomial `p + C β`. At a query state, an answer selects the next state. At a return state, the
interface exposes only the result and provides no directions. This avoids the unused query
data that a separate return readout would leave at such a state. In particular,
`DynComputation.ofFn` and the `Pure` instance need no chosen point of `p`.

Sequential composition `DynComputation.seqComp` runs on the sum of the two state types. It hands
the first computation's return value to the second computation in the same observation,
without adding a transition. It denotes monadic bind on `Resumption`. `DynComputation.withInput`
keeps the input in a second state component and pairs it with the result. It denotes
`fun a ↦ (·, a) <$> M.denote a`. `DynComputation.sumElim` runs one of two computations on the
payload of a sum input, on the sum of their state types. It denotes the case analysis of the two
denotations.

## Main definitions

* `PFunctor.DynSystem.DynComputation`: a returning computation with hidden state and an
  initial state for each input.
* `PFunctor.DynSystem.DynComputation.view`: the one-step view of a state, a returned value or a
  query with its continuation.
* `PFunctor.DynSystem.DynComputation.denote`: the state-free `Resumption` semantics.
* `PFunctor.DynSystem.DynComputation.ObsEq`: equal denotations at every input.
* `PFunctor.DynSystem.DynComputation.dimap`, `PFunctor.DynSystem.DynComputation.wrap`: change the
  input and result types, and change the query interface along a lens.
* `PFunctor.DynSystem.DynComputation.seqComp`: sequential composition.
* `PFunctor.DynSystem.DynComputation.ofFn`, `PFunctor.DynSystem.DynComputation.ofStep`,
  `PFunctor.DynSystem.DynComputation.ofResumption`, `PFunctor.DynSystem.DynComputation.ofFreeM`:
  computations from a function, a step function, resumptions and free programs.
* `PFunctor.DynSystem.DynComputation.Implements`: the computation denotes a given family of
  free programs.
* `PFunctor.DynSystem.DynComputation.withInput`: return the input alongside the result.
* `PFunctor.DynSystem.DynComputation.call`: one call computed from the input, then a result
  computed from the input and the answer.
* `PFunctor.DynSystem.DynComputation.sumElim`: run one of two computations, by the summand of the
  input.

## Main statements

* `PFunctor.DynSystem.DynComputation.behavior_eq_of_view_eq_map`: a state map that commutes with
  the one-step views preserves behavior.
* `PFunctor.DynSystem.DynComputation.denote_seqComp`: sequential composition denotes
  `Resumption.bind`.
* `PFunctor.DynSystem.DynComputation.seqComp_assoc_obsEq`: sequential composition is associative
  up to `ObsEq`.
* `PFunctor.DynSystem.DynComputation.denote_ofFreeM`: `ofFreeM` denotes
  `FreeM.toResumption` of its program.
* `PFunctor.DynSystem.DynComputation.implements_of_isSimulation`: a synchronized simulation
  from the computation to `ofFreeM program` that relates the initial states proves
  `Implements program`.
* `PFunctor.DynSystem.DynComputation.implements_ofFn`,
  `PFunctor.DynSystem.DynComputation.implements_call`: the programs that `ofFn` and `call`
  implement.
* `PFunctor.DynSystem.DynComputation.denote_sumElim`,
  `PFunctor.DynSystem.DynComputation.Implements.sumElim`: case analysis on the input denotes and
  implements the case analysis of the two computations.
-/

@[expose] public section

universe u v w x uA uB uA₂ uB₂ uα uβ uγ uδ uε uζ

namespace PFunctor

namespace DynSystem

/-- A stateful realization of a returning computation over `p`. Its dynamics
are uniformly available as `.toDynSystem`, while `init` selects the
initial state for each input. -/
structure DynComputation (p : PFunctor.{uA, uB}) (α : Type uα) (β : Type uβ)
    extends Machine.{u, max uβ uA, uB} (p + C.{uβ, uB} β) where
  /-- Where the computation starts, given an input. -/
  init : α → State

namespace DynComputation

variable {p : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ}

/-- The computational one-step view of a state: either a returned value or a
visible query paired with its state-valued continuation. -/
def view (M : DynComputation.{u} p α β) (state : M.State) : β ⊕ p.Obj M.State :=
  Resumption.unpack (M.toDynSystem.out state)

/-- Two descriptions of the same exposed query have the same continuation. Keeping the
polynomial carrier abstract avoids unfolding its dependent response type in consumers. -/
theorem next_eq_of_view_query (M : DynComputation.{u} p α β) {state : M.State}
    {position : p.A} {next next' : p.B position → M.State}
    (h : M.view state = Sum.inr ⟨position, next⟩)
    (h' : M.view state = Sum.inr ⟨position, next'⟩) : next = next' :=
  eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (h.symm.trans h'))).2

/-- The canonical state-free semantics of a dynamical computation. -/
def denote (M : DynComputation.{u} p α β) (input : α) : Resumption p β :=
  M.toDynSystem.behavior (M.init input)

/-- The resumption destructor of the behavior from an arbitrary hidden state
is exactly the computation's one-step view, with recursive behaviors in every
query continuation. -/
@[simp] theorem dest_behavior_view (M : DynComputation.{u} p α β) (state : M.State) :
    Resumption.dest (M.toDynSystem.behavior state) =
      Sum.map (fun value : β => value) (p.map M.toDynSystem.behavior) (M.view state) := by
  unfold Resumption.dest view
  rw [DynSystem.dest_behavior]
  change Resumption.unpack
      ((p + C.{uβ, uB} β).map M.toDynSystem.behavior
        (M.toDynSystem.out state)) = _
  exact Resumption.unpack_map _ _

/-- A state map that commutes with the one-step views preserves behavior. Its graph is a
simulation, by `isSimulation_graph`. -/
theorem behavior_eq_of_view_eq_map {δ : Type uδ} {M : DynComputation.{u} p α β}
    {N : DynComputation.{v} p δ β} (f : M.State → N.State)
    (hf : ∀ state, N.view (f state) = Sum.map id (p.map f) (M.view state)) (state : M.State) :
    N.toDynSystem.behavior (f state) = M.toDynSystem.behavior state :=
  (behavior_eq_of_isSimulation (isSimulation_graph f fun state ↦
    Resumption.viewEquiv.injective ((hf state).trans (Resumption.unpack_map f _).symm)) rfl).symm

/-- An immediately returning computation determined by its input. No point of
`p` is needed because a return is represented by a directionless position of
`C β`. -/
def ofFn (f : α → β) : DynComputation.{uβ} p α β where
  State := β
  toDynSystem := Sum.inr ⇆ fun _ => PEmpty.elim
  init := f

@[simp] theorem ofFn_state (f : α → β) : (ofFn (p := p) f).State = β := rfl

@[simp] theorem ofFn_init (f : α → β) (input : α) :
    (ofFn (p := p) f).init input = f input := rfl

@[simp] theorem view_ofFn (f : α → β) (value : β) :
    (ofFn (p := p) f).view value = Sum.inl value := rfl

@[simp] theorem view_init_ofFn (f : α → β) (input : α) :
    (ofFn (p := p) f).view ((ofFn (p := p) f).init input) = Sum.inl (f input) := rfl

@[simp] theorem denote_ofFn (f : α → β) (input : α) :
    (ofFn (p := p) f).denote input = Resumption.pure (f input) := by
  apply M.eq_of_dest_eq
  unfold denote Resumption.pure ofFn
  rw [DynSystem.dest_behavior, M.dest_mk]
  exact Sigma.ext rfl (heq_of_eq (funext (PEmpty.elim ·)))

/-- The `Pure` operation is the input-independent specialization of `ofFn`. -/
instance : Pure (DynComputation.{uβ} p α) where
  pure value := ofFn fun _ => value

theorem pure_eq_ofFn (value : β) :
    (pure value : DynComputation.{uβ} p α β) = ofFn (fun _ => value) := rfl

@[simp] theorem pure_state (value : β) :
    (pure value : DynComputation.{uβ} p α β).State = β := rfl

@[simp] theorem pure_init (value : β) (input : α) :
    (pure value : DynComputation.{uβ} p α β).init input = value := rfl

@[simp] theorem view_pure (value state : β) :
    (pure value : DynComputation.{uβ} p α β).view state = Sum.inl state := rfl

@[simp] theorem view_init_pure (value : β) (input : α) :
    (pure value : DynComputation.{uβ} p α β).view
      ((pure value : DynComputation.{uβ} p α β).init input) = Sum.inl value := rfl

@[simp] theorem denote_pure (value : β) (input : α) :
    (pure value : DynComputation.{uβ} p α β).denote input = Resumption.pure value := by
  change (ofFn (p := p) (fun _ : α => value)).denote input = Resumption.pure value
  exact denote_ofFn (fun _ : α => value) input

/-- The denotation exposes exactly the computational view at the initialized
state, recursively denoting every query continuation. -/
@[simp] theorem dest_denote (M : DynComputation.{u} p α β) (input : α) :
    Resumption.dest (M.denote input) =
      Sum.map (fun value : β => value) (p.map M.toDynSystem.behavior)
        (M.view (M.init input)) := by
  unfold denote
  exact dest_behavior_view M (M.init input)

/-! ## Observational equivalence and variance -/

/-- Two returning computations are observationally equivalent when their
state-free resumption semantics agree at every input. Their hidden state types
and state universes may be unrelated. -/
def ObsEq (M : DynComputation.{u} p α β) (N : DynComputation.{v} p α β) : Prop :=
  ∀ input, M.denote input = N.denote input

@[refl] theorem ObsEq.refl (M : DynComputation.{u} p α β) : ObsEq M M :=
  fun _ => rfl

@[symm] theorem ObsEq.symm {M : DynComputation.{u} p α β}
    {N : DynComputation.{v} p α β} (h : ObsEq M N) : ObsEq N M :=
  fun input => (h input).symm

@[trans] theorem ObsEq.trans {M : DynComputation.{u} p α β}
    {N : DynComputation.{v} p α β} {O : DynComputation.{w} p α β}
    (hMN : ObsEq M N) (hNO : ObsEq N O) : ObsEq M O :=
  fun input => (hMN input).trans (hNO input)

/-- Reindex a returning computation contravariantly along an input map. -/
def contramapInput {γ : Type uγ} (M : DynComputation.{u} p α β) (f : γ → α) :
    DynComputation.{u} p γ β where
  State := M.State
  toDynSystem := M.toDynSystem
  init := M.init ∘ f

@[simp] theorem contramapInput_state {γ : Type uγ} (f : γ → α)
    (M : DynComputation.{u} p α β) : (M.contramapInput f).State = M.State := rfl

@[simp] theorem contramapInput_init {γ : Type uγ} (f : γ → α)
    (M : DynComputation.{u} p α β) (input : γ) :
    (M.contramapInput f).init input = M.init (f input) := rfl

@[simp] theorem contramapInput_view {γ : Type uγ} (f : γ → α)
    (M : DynComputation.{u} p α β) (state : M.State) :
    (M.contramapInput f).view state = M.view state := rfl

@[simp] theorem contramapInput_denote {γ : Type uγ} (f : γ → α)
    (M : DynComputation.{u} p α β) (input : γ) :
    (M.contramapInput f).denote input = M.denote (f input) := rfl

/-- Replace a returning computation's initialization map, possibly changing the
input type, while keeping its dynamics untouched. Reducible so that the state
type, one-step views, and behaviors of `M.setInit g` reduce to those of `M`:
computations sharing `toMachine` share every derived step map definitionally. -/
abbrev setInit {γ : Type uγ} (M : DynComputation.{u} p α β)
    (g : γ → M.State) : DynComputation.{u} p γ β :=
  ⟨M.toMachine, g⟩

@[simp] theorem setInit_state {γ : Type uγ} (M : DynComputation.{u} p α β)
    (g : γ → M.State) : (M.setInit g).State = M.State := rfl

@[simp] theorem setInit_init {γ : Type uγ} (M : DynComputation.{u} p α β)
    (g : γ → M.State) (input : γ) : (M.setInit g).init input = g input := rfl

@[simp] theorem setInit_view {γ : Type uγ} (M : DynComputation.{u} p α β)
    (g : γ → M.State) (state : M.State) :
    (M.setInit g).view state = M.view state := rfl

/-- Replacing initialization leaves the state-indexed behavior unchanged. -/
@[simp] theorem setInit_behavior {γ : Type uγ} (M : DynComputation.{u} p α β)
    (g : γ → M.State) (state : M.State) :
    (M.setInit g).toDynSystem.behavior state = M.toDynSystem.behavior state :=
  rfl

@[simp] theorem setInit_denote {γ : Type uγ} (M : DynComputation.{u} p α β)
    (g : γ → M.State) (input : γ) :
    (M.setInit g).denote input = M.toDynSystem.behavior (g input) := rfl

/-- Reindexing inputs is exactly precomposing the initialization map. -/
theorem contramapInput_eq_setInit {γ : Type uγ} (M : DynComputation.{u} p α β)
    (f : γ → α) : M.contramapInput f = M.setInit (M.init ∘ f) := rfl

private def mapResultLift {γ : Type uγ} (f : β → γ) :
    Lens.{max uβ uA, uB, max uγ uA, uB}
      (p + C.{uβ, uB} β) (p + C.{uγ, uB} γ) :=
  Lens.sumMap (Lens.id p) (Lens.toConst f)

/-- Map the returned value of a computation while preserving its hidden state
and visible-query interface. -/
@[implicit_reducible]
def mapResult {γ : Type uγ} (M : DynComputation.{u} p α β) (f : β → γ) :
    DynComputation.{u} p α γ where
  State := M.State
  toDynSystem := Lens.comp
    (Lens.sumMap (Lens.id p) (Lens.toConst f)) M.toDynSystem
  init := M.init

@[simp] theorem mapResult_view {γ : Type uγ} (f : β → γ)
    (M : DynComputation.{u} p α β) (state : M.State) :
    (M.mapResult f).view state = match M.view state with
      | Sum.inl value => Sum.inl (f value)
      | Sum.inr query => Sum.inr query := by
  unfold view mapResult
  change Resumption.unpack
      (Lens.mapObj (mapResultLift f)
        (M.toDynSystem.out state)) = _
  rcases h : M.toDynSystem.out state with ⟨position, next⟩
  rcases position with position | value <;> rfl

@[simp] theorem mapResult_state {γ : Type uγ} (f : β → γ)
    (M : DynComputation.{u} p α β) : (M.mapResult f).State = M.State := rfl

@[simp] theorem mapResult_init {γ : Type uγ} (f : β → γ)
    (M : DynComputation.{u} p α β) (input : α) :
    (M.mapResult f).init input = M.init input := rfl

/-- Mapping returned values commutes exactly with state behavior. -/
theorem behavior_mapResult {γ : Type uγ} (f : β → γ)
    (M : DynComputation.{u} p α β) (state : M.State) :
    (M.mapResult f).toDynSystem.behavior state =
      Resumption.map f (M.toDynSystem.behavior state) := by
  apply Resumption.bisim
    (fun left right => ∃ current : M.State,
      left = (M.mapResult f).toDynSystem.behavior current ∧
      right = Resumption.map f (M.toDynSystem.behavior current))
  · rintro left right ⟨current, rfl, rfl⟩
    rcases h : M.view current with value | query
    · exact .pure (f value)
        (by rw [dest_behavior_view, mapResult_view, h]; rfl)
        (by simp [Resumption.map, dest_behavior_view, h])
    · cases query with
      | mk position next =>
        exact .query position
          (fun direction => (M.mapResult f).toDynSystem.behavior (next direction))
          (fun direction => Resumption.map f
            (M.toDynSystem.behavior (next direction)))
          (by rw [dest_behavior_view, mapResult_view, h]; rfl)
          (by simp [Resumption.map, dest_behavior_view, h])
          (fun direction => ⟨next direction, rfl, rfl⟩)
  · exact ⟨state, rfl, rfl⟩

@[simp] theorem mapResult_denote {γ : Type uγ} (f : β → γ)
    (M : DynComputation.{u} p α β) (input : α) :
    (M.mapResult f).denote input = Resumption.map f (M.denote input) :=
  behavior_mapResult f M (M.init input)

private def wrapLift {q : PFunctor.{uA₂, uB₂}} (lens : Lens p q) :
    Lens.{max uβ uA, uB, max uβ uA₂, uB₂}
      (p + C.{uβ, uB} β) (q + C.{uβ, uB₂} β) :=
  Lens.sumMap lens (Lens.toConst (fun value : β => value))

/-- Change a returning computation's visible-query interface along a lens while preserving its
hidden state and return values. -/
@[implicit_reducible]
def wrap {q : PFunctor.{uA₂, uB₂}} (M : DynComputation.{u} p α β)
    (lens : Lens p q) : DynComputation.{u} q α β where
  State := M.State
  toDynSystem := Lens.comp
    (Lens.sumMap lens (Lens.toConst (fun value : β => value))) M.toDynSystem
  init := M.init

@[simp] theorem wrap_view {q : PFunctor.{uA₂, uB₂}} (lens : Lens p q)
    (M : DynComputation.{u} p α β) (state : M.State) :
    (M.wrap lens).view state = match M.view state with
      | Sum.inl value => Sum.inl value
      | Sum.inr ⟨position, next⟩ =>
          Sum.inr ⟨lens.toFunA position,
            fun direction => next (lens.toFunB position direction)⟩ := by
  unfold view wrap
  change Resumption.unpack
      (Lens.mapObj (wrapLift lens)
        (M.toDynSystem.out state)) = _
  rcases h : M.toDynSystem.out state with ⟨position, next⟩
  rcases position with position | value <;> rfl

@[simp] theorem wrap_state {q : PFunctor.{uA₂, uB₂}} (lens : Lens p q)
    (M : DynComputation.{u} p α β) : (M.wrap lens).State = M.State := rfl

@[simp] theorem wrap_init {q : PFunctor.{uA₂, uB₂}} (lens : Lens p q)
    (M : DynComputation.{u} p α β) (input : α) :
    (M.wrap lens).init input = M.init input := rfl

/-- Interface transport commutes exactly with state behavior. -/
theorem behavior_wrap {q : PFunctor.{uA₂, uB₂}} (lens : Lens p q)
    (M : DynComputation.{u} p α β) (state : M.State) :
    (M.wrap lens).toDynSystem.behavior state =
      Resumption.mapLens lens (M.toDynSystem.behavior state) := by
  apply Resumption.bisim
    (fun left right => ∃ current : M.State,
      left = (M.wrap lens).toDynSystem.behavior current ∧
      right = Resumption.mapLens lens (M.toDynSystem.behavior current))
  · rintro left right ⟨current, rfl, rfl⟩
    rcases h : M.view current with value | query
    · exact .pure value
        (by rw [dest_behavior_view, wrap_view, h]; rfl)
        (by simp [dest_behavior_view, h])
    · cases query with
      | mk position next =>
        exact .query (lens.toFunA position)
          (fun direction => (M.wrap lens).toDynSystem.behavior
            (next (lens.toFunB position direction)))
          (fun direction => Resumption.mapLens lens
            (M.toDynSystem.behavior (next (lens.toFunB position direction))))
          (by rw [dest_behavior_view, wrap_view, h]; rfl)
          (by simp [dest_behavior_view, h])
          (fun direction => ⟨next (lens.toFunB position direction), rfl, rfl⟩)
  · exact ⟨state, rfl, rfl⟩

@[simp] theorem wrap_denote {q : PFunctor.{uA₂, uB₂}} (lens : Lens p q)
    (M : DynComputation.{u} p α β) (input : α) :
    (M.wrap lens).denote input = Resumption.mapLens lens (M.denote input) :=
  behavior_wrap lens M (M.init input)

/-- Simultaneously reindex inputs and map returned values. -/
def dimap {γ : Type uγ} {δ : Type uδ} (M : DynComputation.{u} p α β)
    (f : γ → α) (g : β → δ) : DynComputation.{u} p γ δ :=
  (M.contramapInput f).mapResult g

@[simp] theorem dimap_state {γ : Type uγ} {δ : Type uδ} (f : γ → α) (g : β → δ)
    (M : DynComputation.{u} p α β) : (M.dimap f g).State = M.State := rfl

@[simp] theorem dimap_init {γ : Type uγ} {δ : Type uδ} (f : γ → α) (g : β → δ)
    (M : DynComputation.{u} p α β) (input : γ) :
    (M.dimap f g).init input = M.init (f input) := rfl

@[simp] theorem dimap_view {γ : Type uγ} {δ : Type uδ} (f : γ → α) (g : β → δ)
    (M : DynComputation.{u} p α β) (state : M.State) :
    (M.dimap f g).view state = match M.view state with
      | Sum.inl value => Sum.inl (g value)
      | Sum.inr query => Sum.inr query := by
  unfold dimap mapResult contramapInput view
  change Resumption.unpack
      (Lens.mapObj (mapResultLift g)
        (M.toDynSystem.out state)) = _
  rcases h : M.toDynSystem.out state with ⟨position, next⟩
  rcases position with position | value <;> rfl

@[simp] theorem dimap_denote {γ : Type uγ} {δ : Type uδ} (f : γ → α) (g : β → δ)
    (M : DynComputation.{u} p α β) (input : γ) :
    (M.dimap f g).denote input = Resumption.map g (M.denote (f input)) := by
  simp [dimap]

/-! ### Variance laws -/

private theorem mapResultLift_id :
    mapResultLift (p := p) (id : β → β) =
      Lens.id.{max uβ uA, uB} (p + C.{uβ, uB} β) := by
  refine Lens.ext _ _ (fun position => by cases position <;> rfl)
    (fun position => by cases position <;> [rfl; exact funext (·.elim)])

private theorem mapResultLift_comp {γ : Type uγ} {δ : Type uδ}
    (f : β → γ) (g : γ → δ) :
    Lens.comp (mapResultLift (p := p) g) (mapResultLift (p := p) f) =
      mapResultLift (p := p) (g ∘ f) := by
  refine Lens.ext _ _ (fun position => by cases position <;> rfl)
    (fun position => by cases position <;> [rfl; exact funext (·.elim)])

private theorem wrapLift_id :
    wrapLift (β := β) (Lens.id p) =
      Lens.id.{max uβ uA, uB} (p + C.{uβ, uB} β) := by
  refine Lens.ext _ _ (fun position => by cases position <;> rfl)
    (fun position => by cases position <;> [rfl; exact funext (·.elim)])

private theorem wrapLift_comp {q : PFunctor.{uA₂, uB₂}}
    {r : PFunctor.{uγ, uδ}} (lens₁ : Lens p q) (lens₂ : Lens q r) :
    Lens.comp (wrapLift (β := β) lens₂) (wrapLift (β := β) lens₁) =
      wrapLift (β := β) (lens₂ ∘ₗ lens₁) := by
  refine Lens.ext _ _ (fun position => by cases position <;> rfl)
    (fun position => by cases position <;> [rfl; exact funext (·.elim)])

private theorem mapResultLift_wrapLift {q : PFunctor.{uA₂, uB₂}}
    {γ : Type uγ} (f : β → γ) (lens : Lens p q) :
    Lens.comp (wrapLift (β := γ) lens) (mapResultLift (p := p) f) =
      Lens.comp (mapResultLift (p := q) f) (wrapLift (β := β) lens) := by
  refine Lens.ext _ _ (fun position => by cases position <;> rfl)
    (fun position => by cases position <;> [rfl; exact funext (·.elim)])

@[simp] theorem contramapInput_id (M : DynComputation.{u} p α β) :
    M.contramapInput id = M := by
  cases M
  rfl

@[simp] theorem contramapInput_comp {γ : Type uγ} {δ : Type uδ}
    (M : DynComputation.{u} p α β) (f : γ → α) (g : δ → γ) :
    (M.contramapInput f).contramapInput g = M.contramapInput (f ∘ g) := rfl

@[simp] theorem mapResult_id (M : DynComputation.{u} p α β) :
    M.mapResult id = M := by
  change ({ State := M.State
            toDynSystem := Lens.comp (mapResultLift (p := p) (id : β → β)) M.toDynSystem
            init := M.init } : DynComputation p α β) = M
  rw [mapResultLift_id, Lens.id_comp]

@[simp] theorem mapResult_comp {γ : Type uγ} {δ : Type uδ}
    (M : DynComputation.{u} p α β) (f : β → γ) (g : γ → δ) :
    (M.mapResult f).mapResult g = M.mapResult (g ∘ f) := by
  change ({ State := M.State
            toDynSystem := Lens.comp (Lens.comp (mapResultLift (p := p) g)
              (mapResultLift (p := p) f)) M.toDynSystem
            init := M.init } : DynComputation p α δ) =
    { State := M.State
      toDynSystem := Lens.comp (mapResultLift (p := p) (g ∘ f)) M.toDynSystem
      init := M.init }
  rw [mapResultLift_comp]

@[simp] theorem wrap_id (M : DynComputation.{u} p α β) :
    M.wrap (Lens.id p) = M := by
  change ({ State := M.State
            toDynSystem := Lens.comp (wrapLift (β := β) (Lens.id p)) M.toDynSystem
            init := M.init } : DynComputation p α β) = M
  rw [wrapLift_id, Lens.id_comp]

@[simp] theorem wrap_comp {q : PFunctor.{uA₂, uB₂}} {r : PFunctor.{uγ, uδ}}
    (M : DynComputation.{u} p α β) (lens₁ : Lens p q) (lens₂ : Lens q r) :
    (M.wrap lens₁).wrap lens₂ = M.wrap (Lens.comp lens₂ lens₁) := by
  change ({ State := M.State
            toDynSystem := Lens.comp (Lens.comp (wrapLift (β := β) lens₂)
              (wrapLift (β := β) lens₁)) M.toDynSystem
            init := M.init } : DynComputation r α β) =
    { State := M.State
      toDynSystem := Lens.comp (wrapLift (β := β) (Lens.comp lens₂ lens₁)) M.toDynSystem
      init := M.init }
  rw [wrapLift_comp]

theorem mapResult_wrap {q : PFunctor.{uA₂, uB₂}} {γ : Type uγ}
    (M : DynComputation.{u} p α β) (f : β → γ) (lens : Lens p q) :
    (M.mapResult f).wrap lens = (M.wrap lens).mapResult f := by
  change ({ State := M.State
            toDynSystem := Lens.comp (Lens.comp (wrapLift (β := γ) lens)
              (mapResultLift (p := p) f)) M.toDynSystem
            init := M.init } : DynComputation q α γ) =
    { State := M.State
      toDynSystem := Lens.comp (Lens.comp (mapResultLift (p := q) f)
        (wrapLift (β := β) lens)) M.toDynSystem
      init := M.init }
  rw [mapResultLift_wrapLift]

@[simp] theorem dimap_id (M : DynComputation.{u} p α β) :
    M.dimap id id = M := by
  simp [dimap]

theorem contramapInput_mapResult {γ : Type uγ} {δ : Type uδ}
    (M : DynComputation.{u} p α β) (f : γ → α) (g : β → δ) :
    (M.mapResult g).contramapInput f = (M.contramapInput f).mapResult g := rfl

@[simp] theorem dimap_comp {γ : Type uγ} {δ : Type uδ}
    {ε : Type uε} {ζ : Type uζ}
    (M : DynComputation.{u} p α β) (f₁ : γ → α) (g₁ : β → δ)
    (f₂ : ε → γ) (g₂ : δ → ζ) :
    (M.dimap f₁ g₁).dimap f₂ g₂ =
      M.dimap (f₁ ∘ f₂) (g₂ ∘ g₁) := by
  unfold dimap
  rw [contramapInput_mapResult, contramapInput_comp, mapResult_comp]

/-! ### Observational congruence -/

theorem ObsEq.contramapInput {M : DynComputation.{u} p α β}
    {N : DynComputation.{v} p α β} (h : ObsEq M N) {γ : Type uγ} (f : γ → α) :
    ObsEq (M.contramapInput f) (N.contramapInput f) :=
  fun input => h (f input)

theorem ObsEq.mapResult {M : DynComputation.{u} p α β}
    {N : DynComputation.{v} p α β} (h : ObsEq M N) {γ : Type uγ} (f : β → γ) :
    ObsEq (M.mapResult f) (N.mapResult f) := by
  intro input
  simp only [mapResult_denote, h input]

theorem ObsEq.wrap {M : DynComputation.{u} p α β}
    {N : DynComputation.{v} p α β} (h : ObsEq M N)
    {q : PFunctor.{uA₂, uB₂}} (lens : Lens p q) :
    ObsEq (M.wrap lens) (N.wrap lens) := by
  intro input
  simp only [wrap_denote, h input]

theorem ObsEq.dimap {M : DynComputation.{u} p α β}
    {N : DynComputation.{v} p α β} (h : ObsEq M N)
    {γ : Type uγ} {δ : Type uδ} (f : γ → α) (g : β → δ) :
    ObsEq (M.dimap f g) (N.dimap f g) := by
  intro input
  simp only [dimap_denote, h (f input)]

/-! ## Sequential composition -/

private theorem view_of_packedStep {S : Type u}
    (step : S → β ⊕ p.Obj S) (init : α → S) (state : S) :
    ({ State := S
       toDynSystem :=
        (fun current => (Resumption.pack (step current)).1) ⇆
          fun current => (Resumption.pack (step current)).2
       init := init } : DynComputation p α β).view state = step state := by
  change Resumption.unpack (Resumption.pack (step state)) = step state
  exact Resumption.unpack_pack (step state)

/-- Run `M₁` until it returns an intermediate value, then immediately expose
the initial view of `M₂` at that value. The sum state records which machine
owns the next visible query; a return-to-query handoff introduces neither a
silent transition nor a fabricated query. -/
def seqComp {γ : Type uγ} (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) : DynComputation.{max u v} p α γ :=
  let step : M₁.State ⊕ M₂.State → γ ⊕ p.Obj (M₁.State ⊕ M₂.State)
    | Sum.inl state₁ =>
        match M₁.view state₁ with
        | Sum.inl value =>
            Sum.map (fun result : γ => result)
              (p.map (Sum.inr : M₂.State → M₁.State ⊕ M₂.State))
              (M₂.view (M₂.init value))
        | Sum.inr query =>
            Sum.inr (p.map (Sum.inl : M₁.State → M₁.State ⊕ M₂.State) query)
    | Sum.inr state₂ =>
        Sum.map (fun result : γ => result)
          (p.map (Sum.inr : M₂.State → M₁.State ⊕ M₂.State))
          (M₂.view state₂)
  { State := M₁.State ⊕ M₂.State
    toDynSystem :=
      (fun state => (Resumption.pack (step state)).1) ⇆
        fun state => (Resumption.pack (step state)).2
    init := fun input => Sum.inl (M₁.init input) }

@[simp] theorem seqComp_state {γ : Type uγ} (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) :
    (M₁.seqComp M₂).State = (M₁.State ⊕ M₂.State) := rfl

@[simp] theorem seqComp_init {γ : Type uγ} (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) (input : α) :
    (M₁.seqComp M₂).init input = Sum.inl (M₁.init input) := rfl

@[simp] theorem seqComp_view_inl {γ : Type uγ} (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) (state₁ : M₁.State) :
    (M₁.seqComp M₂).view (Sum.inl state₁) =
      match M₁.view state₁ with
      | Sum.inl value =>
          Sum.map (fun result : γ => result)
            (p.map (Sum.inr : M₂.State → M₁.State ⊕ M₂.State))
            (M₂.view (M₂.init value))
      | Sum.inr query =>
          Sum.inr (p.map (Sum.inl : M₁.State → M₁.State ⊕ M₂.State) query) := by
  unfold seqComp
  exact view_of_packedStep _ _ _

@[simp] theorem seqComp_view_inr {γ : Type uγ} (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) (state₂ : M₂.State) :
    (M₁.seqComp M₂).view (Sum.inr state₂) =
      Sum.map (fun result : γ => result)
        (p.map (Sum.inr : M₂.State → M₁.State ⊕ M₂.State))
        (M₂.view state₂) := by
  unfold seqComp
  exact view_of_packedStep _ _ _

/-- At a left state whose first computation has returned `value`, the composite shows the initial
view of the second computation at `value`. -/
theorem seqComp_view_inl_of_return {γ : Type uγ} (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) {state₁ : M₁.State} {value : β}
    (hview : M₁.view state₁ = Sum.inl value) :
    (M₁.seqComp M₂).view (Sum.inl state₁) =
      Sum.map (fun result : γ => result)
        (p.map (Sum.inr : M₂.State → M₁.State ⊕ M₂.State))
        (M₂.view (M₂.init value)) := by
  rw [seqComp_view_inl, hview]
  rfl

/-- At a left state whose first computation makes a query, the composite makes the same query and
continues in the first computation. -/
theorem seqComp_view_inl_of_query {γ : Type uγ} (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) {state₁ : M₁.State}
    {position : p.A} {next : p.B position → M₁.State}
    (hview : M₁.view state₁ = Sum.inr ⟨position, next⟩) :
    (M₁.seqComp M₂).view (Sum.inl state₁) =
      Sum.inr ⟨position, fun direction => Sum.inl (next direction)⟩ := by
  rw [seqComp_view_inl, hview]
  rfl

private def seqCompSem {γ : Type uγ} (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) :
    M₁.State ⊕ M₂.State → Resumption p γ
  | Sum.inl state₁ => Resumption.bind (M₁.toDynSystem.behavior state₁) M₂.denote
  | Sum.inr state₂ => M₂.toDynSystem.behavior state₂

private theorem seqCompSem_coalg {γ : Type uγ}
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (state : M₁.State ⊕ M₂.State) :
    Resumption.dest (seqCompSem M₁ M₂ state) =
      Sum.map (fun result : γ => result) (p.map (seqCompSem M₁ M₂))
        ((M₁.seqComp M₂).view state) := by
  cases state with
  | inl state₁ =>
      rcases h₁ : M₁.view state₁ with value | ⟨position, next⟩
      · rcases h₂ : M₂.view (M₂.init value) with result | ⟨position, next⟩
        · rw [seqComp_view_inl, h₁]
          simp only [seqComp_state]
          rw [h₂]
          simp only [seqCompSem, Resumption.dest_bind, dest_behavior_view, h₁,
            dest_denote, h₂, Sum.map_inl]
        · rw [seqComp_view_inl, h₁]
          simp only [seqComp_state]
          rw [h₂]
          simp only [seqCompSem, Resumption.dest_bind, dest_behavior_view, h₁,
            dest_denote, h₂, Sum.map_inl, Sum.map_inr]
          rfl
      · rw [seqComp_view_inl, h₁]
        simp only [seqCompSem, Resumption.dest_bind, dest_behavior_view, h₁,
          Sum.map_inr]
        rfl
  | inr state₂ =>
      rcases h₂ : M₂.view state₂ with result | ⟨position, next⟩
      · rw [seqComp_view_inr, h₂]
        simp only [seqCompSem, dest_behavior_view, h₂, Sum.map_inl]
      · rw [seqComp_view_inr, h₂]
        simp only [seqCompSem, dest_behavior_view, h₂, Sum.map_inr]
        rfl

/-- State-level semantics of sequential composition. Phase-one states denote
resumption bind; phase-two states denote the second computation directly. -/
theorem behavior_seqComp {γ : Type uγ} (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) (state : M₁.State ⊕ M₂.State) :
    (M₁.seqComp M₂).toDynSystem.behavior state =
      match state with
      | Sum.inl state₁ =>
          Resumption.bind (M₁.toDynSystem.behavior state₁) M₂.denote
      | Sum.inr state₂ => M₂.toDynSystem.behavior state₂ := by
  have hsem : seqCompSem M₁ M₂ =
      Resumption.corec (M₁.seqComp M₂).view :=
    Resumption.corec_unique _ _ (seqCompSem_coalg M₁ M₂)
  have hbehavior : (M₁.seqComp M₂).toDynSystem.behavior =
      Resumption.corec (M₁.seqComp M₂).view :=
    Resumption.corec_unique _ _ (dest_behavior_view (M₁.seqComp M₂))
  change (M₁.seqComp M₂).toDynSystem.behavior state = seqCompSem M₁ M₂ state
  exact congrFun (hbehavior.trans hsem.symm) state

@[simp] theorem behavior_seqComp_inl {γ : Type uγ}
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (state₁ : M₁.State) :
    (M₁.seqComp M₂).toDynSystem.behavior (Sum.inl state₁) =
      Resumption.bind (M₁.toDynSystem.behavior state₁) M₂.denote :=
  behavior_seqComp M₁ M₂ (Sum.inl state₁)

@[simp] theorem behavior_seqComp_inr {γ : Type uγ}
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (state₂ : M₂.State) :
    (M₁.seqComp M₂).toDynSystem.behavior (Sum.inr state₂) =
      M₂.toDynSystem.behavior state₂ :=
  behavior_seqComp M₁ M₂ (Sum.inr state₂)

/-- Sequential composition realizes resumption bind exactly. -/
@[simp] theorem denote_seqComp {γ : Type uγ} (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) (input : α) :
    (M₁.seqComp M₂).denote input =
      Resumption.bind (M₁.denote input) M₂.denote := by
  unfold denote
  exact behavior_seqComp_inl M₁ M₂ (M₁.init input)

/-- Sequential composition is congruent in both computations, independently
of all four hidden-state types and universes. -/
theorem ObsEq.seqComp {γ : Type uγ}
    {M₁ : DynComputation.{u} p α β} {N₁ : DynComputation.{v} p α β}
    {M₂ : DynComputation.{w} p β γ} {N₂ : DynComputation.{x} p β γ}
    (h₁ : ObsEq M₁ N₁) (h₂ : ObsEq M₂ N₂) :
    ObsEq (M₁.seqComp M₂) (N₁.seqComp N₂) := by
  intro input
  simp only [denote_seqComp]
  exact congrArg₂ Resumption.bind (h₁ input) (funext h₂)

/-- Sequential composition is associative up to observational equivalence;
structural equality is intentionally not claimed because the sum states nest
in different ways. -/
theorem seqComp_assoc_obsEq {γ : Type uγ} {δ : Type uδ}
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (M₃ : DynComputation.{w} p γ δ) :
    ObsEq ((M₁.seqComp M₂).seqComp M₃) (M₁.seqComp (M₂.seqComp M₃)) := by
  intro input
  simp only [denote_seqComp]
  calc
    _ = Resumption.bind (M₁.denote input)
        (fun value => Resumption.bind (M₂.denote value) M₃.denote) :=
      Resumption.bind_assoc (M₁.denote input) M₂.denote M₃.denote
    _ = Resumption.bind (M₁.denote input) (M₂.seqComp M₃).denote := by
      apply congrArg (Resumption.bind (M₁.denote input))
      funext value
      exact (denote_seqComp M₂ M₃ value).symm

/-- An immediate first computation is observationally input substitution. -/
theorem ofFn_seqComp_obsEq {γ : Type uγ} (f : α → β)
    (M : DynComputation.{u} p β γ) :
    ObsEq ((ofFn (p := p) f).seqComp M) (M.contramapInput f) := by
  intro input
  simp only [denote_seqComp, denote_ofFn, Resumption.pure_bind,
    contramapInput_denote]

/-- An immediate second computation is observationally result mapping. -/
theorem seqComp_ofFn_obsEq {γ : Type uγ} (M : DynComputation.{u} p α β)
    (f : β → γ) :
    ObsEq (M.seqComp (ofFn (p := p) f)) (M.mapResult f) := by
  intro input
  simp only [denote_seqComp, mapResult_denote, Resumption.map]
  apply congrArg (Resumption.bind (M.denote input))
  funext value
  exact denote_ofFn f value

/-! ## Realizations from a raw step function -/

/-- Realize a returning computation from a one-step transition, which returns either
a value or a visible query with an explicit state-valued continuation, together
with an initialization.

This is the primary constructor for a hand-built machine: the supplied step
function is exactly what `view` reads back, so no repackaging is visible to the
caller. Reducible, so the state type and one-step views of a computation built
this way are transparently those of the supplied data. -/
abbrev ofStep {S : Type u} (stepFn : S → β ⊕ p.Obj S) (init : α → S) :
    DynComputation.{u} p α β where
  State := S
  toDynSystem :=
    (fun state => (Resumption.pack (β := β) (stepFn state)).1) ⇆
      fun state => (Resumption.pack (β := β) (stepFn state)).2
  init := init

@[simp] theorem ofStep_state {S : Type u} (stepFn : S → β ⊕ p.Obj S)
    (init : α → S) : (ofStep (p := p) stepFn init).State = S := rfl

@[simp] theorem ofStep_init {S : Type u} (stepFn : S → β ⊕ p.Obj S)
    (init : α → S) (input : α) :
    (ofStep (p := p) stepFn init).init input = init input := rfl

@[simp] theorem view_ofStep {S : Type u} (stepFn : S → β ⊕ p.Obj S)
    (init : α → S) (state : S) :
    (ofStep (p := p) stepFn init).view state = stepFn state :=
  Resumption.unpack_pack (stepFn state)

/-! ## Resumption realizations -/

/-- Realize a family of resumptions directly, using the resumption itself as
the hidden state. This is the canonical (generally infinite-state) realization
of state-free resumption semantics. -/
def ofResumption (semantics : α → Resumption p β) : DynComputation p α β where
  State := Resumption p β
  toDynSystem := (fun state => (M.dest state).1) ⇆ fun state => (M.dest state).2
  init := semantics

@[simp] theorem ofResumption_state (semantics : α → Resumption p β) :
    (ofResumption semantics).State = Resumption p β := rfl

@[simp] theorem ofResumption_init (semantics : α → Resumption p β) (input : α) :
    (ofResumption semantics).init input = semantics input := rfl

@[simp] theorem view_ofResumption (semantics : α → Resumption p β)
    (state : Resumption p β) :
    (ofResumption semantics).view state = Resumption.dest state := by
  unfold view ofResumption Resumption.dest
  rfl

@[simp] theorem denote_ofResumption (semantics : α → Resumption p β) (input : α) :
    (ofResumption semantics).denote input = semantics input := by
  unfold denote ofResumption
  exact M.corec_dest _

/-! ## Well-founded free programs -/

/-- Realize an input-indexed family of well-founded free programs as a returning
dynamical computation whose states are the residual programs. -/
def ofFreeM (program : α → FreeM p β) : DynComputation p α β where
  State := FreeM p β
  toDynSystem :=
    (fun
      | .pure value => Sum.inr value
      | .liftBind position _ => Sum.inl position) ⇆
    fun state => match state with
      | .pure _ => PEmpty.elim
      | .liftBind _ next => next
  init := program

@[simp] theorem ofFreeM_state (program : α → FreeM p β) :
    (ofFreeM program).State = FreeM p β := rfl

@[simp] theorem ofFreeM_init (program : α → FreeM p β) (input : α) :
    (ofFreeM program).init input = program input := rfl

@[simp] theorem view_ofFreeM_pure (program : α → FreeM p β) (value : β) :
    (ofFreeM program).view (pure value) = Sum.inl value := rfl

theorem view_ofFreeM_liftBind (program : α → FreeM p β)
    (position : p.A) (next : p.B position → FreeM p β) :
    (ofFreeM program).view (FreeM.liftBind position next) =
      Sum.inr ⟨position, next⟩ := rfl

/-- `ofFreeM` has exactly the tau-free resumption semantics of its source
program. -/
@[simp] theorem denote_ofFreeM (program : α → FreeM p β) (input : α) :
    (ofFreeM program).denote input = FreeM.toResumption (program input) := by
  let machine := (ofFreeM program).toDynSystem
  have hsem : FreeM.toResumption = machine.behavior := by
    apply DynSystem.behavior_unique machine
    intro state
    cases state with
    | pure value =>
        simp only [FreeM.toResumption, Resumption.pure, M.dest_mk]
        change ⟨Sum.inr value, PEmpty.elim⟩ =
          (p + C β).map FreeM.toResumption ⟨Sum.inr value, PEmpty.elim⟩
        exact Sigma.ext rfl (heq_of_eq (funext (PEmpty.elim ·)))
    | liftBind position next =>
        simp only [FreeM.toResumption, Resumption.query, M.dest_mk]
        change ⟨Sum.inl position, fun direction => FreeM.toResumption (next direction)⟩ =
          (p + C β).map FreeM.toResumption ⟨Sum.inl position, next⟩
        rfl
  exact (congrFun hsem (program input)).symm

/-- A state whose behavior is the returned program `pure value` returns `value`. -/
theorem view_eq_inl_of_behavior_eq_toResumption_pure (M : DynComputation.{u} p α β)
    {state : M.State} {value : β}
    (h : M.toDynSystem.behavior state = FreeM.toResumption (pure value)) :
    M.view state = Sum.inl value := by
  have hdest := (M.dest_behavior_view state).symm.trans
    ((congrArg Resumption.dest h).trans (FreeM.dest_toResumption_pure value))
  cases hview : M.view state with
  | inl result => rw [hview] at hdest; cases hdest; rfl
  | inr query => rw [hview] at hdest; cases hdest

/-- A state whose behavior is the program `FreeM.liftBind position next` exposes the query
`position`, and the behavior of its successor at each answer is the corresponding branch of the
program. -/
theorem exists_view_eq_inr_of_behavior_eq_toResumption_liftBind (M : DynComputation.{u} p α β)
    {state : M.State} {position : p.A} {next : p.B position → FreeM p β}
    (h : M.toDynSystem.behavior state = FreeM.toResumption (FreeM.liftBind position next)) :
    ∃ successor : p.B position → M.State, M.view state = Sum.inr ⟨position, successor⟩ ∧
      ∀ direction, M.toDynSystem.behavior (successor direction) =
        FreeM.toResumption (next direction) := by
  have hdest := (M.dest_behavior_view state).symm.trans
    ((congrArg Resumption.dest h).trans (FreeM.dest_toResumption_liftBind position next))
  cases hview : M.view state with
  | inl result => rw [hview] at hdest; cases hdest
  | inr query =>
      rcases query with ⟨source, successor⟩
      rw [hview] at hdest
      have hsigma := Sum.inr.inj hdest
      obtain rfl : source = position := (Sigma.mk.inj hsigma).1
      exact ⟨successor, rfl, congrFun (eq_of_heq (Sigma.mk.inj hsigma).2)⟩

/-- Qualitative semantic correctness of a returning dynamical computation
with respect to a well-founded free program. Resource bounds are deliberately not
part of this predicate. -/
def Implements (M : DynComputation p α β) (program : α → FreeM p β) : Prop :=
  ∀ input, M.denote input = FreeM.toResumption (program input)

/-- Two realizations of the same well-founded program family are observationally
equivalent, even when their hidden state types differ. -/
theorem ObsEq.of_implements {M : DynComputation.{u} p α β}
    {N : DynComputation.{v} p α β} {program : α → FreeM p β}
    (hM : M.Implements program) (hN : N.Implements program) : ObsEq M N :=
  fun input => (hM input).trans (hN input).symm

/-- Observationally equivalent computations implement exactly the same well-founded
program families. -/
theorem ObsEq.implements_iff {M : DynComputation.{u} p α β}
    {N : DynComputation.{v} p α β} (h : ObsEq M N) (program : α → FreeM p β) :
    M.Implements program ↔ N.Implements program := by
  constructor
  · intro hM input
    exact (h input).symm.trans (hM input)
  · intro hN input
    exact (h input).trans (hN input)

/-- Qualitative implementation is contravariant in the input type. -/
theorem Implements.contramapInput {M : DynComputation.{u} p α β}
    {program : α → FreeM p β} (h : M.Implements program)
    {γ : Type uγ} (f : γ → α) :
    (M.contramapInput f).Implements (program ∘ f) := by
  intro input
  exact h (f input)

/-- Mapping returned values transports qualitative implementation. -/
theorem Implements.mapResult {M : DynComputation.{u} p α β}
    {program : α → FreeM p β} (h : M.Implements program)
    {γ : Type uγ} (f : β → γ) :
    (M.mapResult f).Implements (fun input => FreeM.map f (program input)) := by
  intro input
  simp only [mapResult_denote, h input, FreeM.toResumption_map]

/-- Simultaneous input and result variance transports qualitative
implementation. -/
theorem Implements.dimap {M : DynComputation.{u} p α β}
    {program : α → FreeM p β} (h : M.Implements program)
    {γ : Type uγ} {δ : Type uδ} (f : γ → α) (g : β → δ) :
    (M.dimap f g).Implements
      (fun input => FreeM.map g (program (f input))) := by
  intro input
  simp only [dimap_denote, h (f input), FreeM.toResumption_map]

/-- Interface transport along a lens preserves qualitative implementation. -/
theorem Implements.wrap {M : DynComputation.{u} p α β}
    {program : α → FreeM p β} (h : M.Implements program)
    {q : PFunctor.{uA₂, uB₂}} (lens : Lens p q) :
    (M.wrap lens).Implements (fun input => (program input).mapLens lens) := by
  intro input
  simp only [wrap_denote, h input, FreeM.toResumption_mapLens]

/-- Sequentially composing qualitative implementations implements free-monad
bind, with the intermediate value selecting the second program. -/
theorem Implements.seqComp {γ : Type uγ}
    {M₁ : DynComputation.{u} p α β} {M₂ : DynComputation.{v} p β γ}
    {program₁ : α → FreeM p β} {program₂ : β → FreeM p γ}
    (h₁ : M₁.Implements program₁) (h₂ : M₂.Implements program₂) :
    (M₁.seqComp M₂).Implements
      (fun input => FreeM.bind (program₁ input) program₂) := by
  intro input
  rw [denote_seqComp, h₁ input]
  calc
    Resumption.bind (FreeM.toResumption (program₁ input)) M₂.denote =
        Resumption.bind (FreeM.toResumption (program₁ input))
          (fun value => FreeM.toResumption (program₂ value)) := by
      apply congrArg (Resumption.bind (FreeM.toResumption (program₁ input)))
      funext value
      exact h₂ value
    _ = FreeM.toResumption (FreeM.bind (program₁ input) program₂) :=
      (FreeM.toResumption_bind (program₁ input) program₂).symm

/-- The immediately returning machine of `f` implements the programs that return `f input`. -/
theorem implements_ofFn (f : α → β) :
    (ofFn (p := p) f).Implements fun input ↦ FreeM.pure (f input) := by
  intro input
  rw [denote_ofFn]
  rfl

@[simp] theorem implements_ofFreeM (program : α → FreeM p β) :
    Implements (ofFreeM program) program :=
  denote_ofFreeM program

@[simp] theorem implements_ofResumption (program : α → FreeM p β) :
    Implements (ofResumption fun input => FreeM.toResumption (program input)) program :=
  denote_ofResumption _

/-- A synchronized state simulation from a dynamical implementation to the
canonical residual-program realization proves qualitative implementation. -/
theorem implements_of_isSimulation (M : DynComputation p α β)
    (program : α → FreeM p β) (R : M.State → FreeM p β → Prop)
    (simulation : IsSimulation M.toDynSystem (ofFreeM program).toDynSystem R)
    (init_rel : ∀ input, R (M.init input) (program input)) :
    M.Implements program := by
  intro input
  rw [← denote_ofFreeM program input]
  exact behavior_eq_of_isSimulation simulation (init_rel input)

/-! ## Retaining the input -/

/-- Run `M` while carrying its input in a second state component, and return the input alongside
the result: the machine counterpart of pairing a result with the retained input. Semantically it
is `fun a ↦ (·, a) <$> M.denote a` (`denote_withInput`). -/
abbrev withInput (M : DynComputation.{u} p α β) : DynComputation.{max u uα} p α (β × α) :=
  ofStep (S := M.State × α)
    (fun state ↦ Sum.map (fun value ↦ (value, state.2)) (p.map fun next ↦ (next, state.2))
      (M.view state.1))
    (fun input ↦ (M.init input, input))

@[simp] theorem withInput_init (M : DynComputation.{u} p α β) (input : α) :
    M.withInput.init input = (M.init input, input) := rfl

theorem view_withInput (M : DynComputation.{u} p α β) (state : M.State × α) :
    M.withInput.view state = Sum.map (fun value ↦ (value, state.2))
      (p.map fun next ↦ (next, state.2)) (M.view state.1) :=
  view_ofStep _ _ state

theorem view_withInput_of_return (M : DynComputation.{u} p α β) {state : M.State × α}
    {value : β} (h : M.view state.1 = Sum.inl value) :
    M.withInput.view state = Sum.inl (value, state.2) := by
  rw [view_withInput, h]; rfl

theorem view_withInput_of_query (M : DynComputation.{u} p α β) {state : M.State × α}
    {position : p.A} {next : p.B position → M.State}
    (h : M.view state.1 = Sum.inr ⟨position, next⟩) :
    M.withInput.view state = Sum.inr ⟨position, fun direction ↦ (next direction, state.2)⟩ := by
  rw [view_withInput, h]; rfl

/-- A query exposed by the input-retaining machine is a query of the underlying machine, and every
continuation keeps the carried input. -/
theorem view_eq_query_of_withInput_view_eq_query (M : DynComputation.{u} p α β)
    {state : M.State × α} {position : p.A} {next : p.B position → M.State × α}
    (h : M.withInput.view state = Sum.inr ⟨position, next⟩) :
    M.view state.1 = Sum.inr ⟨position, fun direction ↦ (next direction).1⟩ ∧
      ∀ direction, (next direction).2 = state.2 := by
  rw [view_withInput] at h
  rcases hview : M.view state.1 with value | ⟨position', next'⟩
  · grind
  · rw [hview] at h
    have h' := Sum.inr.inj h
    cases h'
    exact ⟨rfl, fun _ ↦ rfl⟩

/-- A returning state of the input-retaining machine returns the underlying value with the
carried input. -/
theorem view_eq_return_of_withInput_view_eq_return (M : DynComputation.{u} p α β)
    {state : M.State × α} {result : β × α} (h : M.withInput.view state = Sum.inl result) :
    M.view state.1 = Sum.inl result.1 ∧ result.2 = state.2 := by
  rw [view_withInput] at h
  rcases hview : M.view state.1 with value | ⟨position', next'⟩
  · grind
  · simp_all

/-- State-level semantics: retaining the input attaches it to every returned value. -/
theorem behavior_withInput (M : DynComputation.{u} p α β) (state : M.State) (input : α) :
    M.withInput.toDynSystem.behavior (state, input) =
      Resumption.map (fun value ↦ (value, input)) (M.toDynSystem.behavior state) := by
  apply Resumption.bisim
    (fun left right ↦ ∃ current : M.State,
      left = M.withInput.toDynSystem.behavior (current, input) ∧
      right = Resumption.map (fun value ↦ (value, input)) (M.toDynSystem.behavior current))
  · rintro left right ⟨current, rfl, rfl⟩
    rcases h : M.view current with value | ⟨position, next⟩
    · exact .pure (value, input)
        (by rw [dest_behavior_view, view_withInput_of_return M (state := (current, input)) h]; rfl)
        (by simp [Resumption.map, dest_behavior_view, h])
    · exact .query position
        (fun direction ↦ M.withInput.toDynSystem.behavior (next direction, input))
        (fun direction ↦ Resumption.map (fun value ↦ (value, input))
          (M.toDynSystem.behavior (next direction)))
        (by rw [dest_behavior_view, view_withInput_of_query M (state := (current, input)) h]; rfl)
        (by simp [Resumption.map, dest_behavior_view, h]; rfl)
        (fun direction ↦ ⟨next direction, rfl, rfl⟩)
  · exact ⟨state, rfl, rfl⟩

/-- Retaining the input denotes the original denotation with each result paired with the
input. -/
@[simp] theorem denote_withInput (M : DynComputation.{u} p α β) (input : α) :
    M.withInput.denote input =
      Resumption.map (fun value ↦ (value, input)) (M.denote input) :=
  behavior_withInput M (M.init input) input

/-- Retaining the input transports qualitative implementation to the program that pairs each
result with the input. -/
theorem Implements.withInput {M : DynComputation.{u} p α β} {program : α → FreeM p β}
    (h : M.Implements program) :
    M.withInput.Implements fun input ↦ FreeM.map (fun value ↦ (value, input)) (program input) := by
  intro input
  rw [denote_withInput, h input, FreeM.toResumption_map]

/-! ## A single call -/

/-- Make the call `query input`, then return `answer input direction` at the answer `direction`.
The state before the call holds the input, and the state after it holds the result. -/
@[implicit_reducible]
def call (query : α → p.A) (answer : (input : α) → p.B (query input) → β) :
    DynComputation.{max uα uβ} p α β :=
  ofStep (S := α ⊕ β)
    (Sum.elim
      (fun input ↦ Sum.inr ⟨query input, fun direction ↦ Sum.inr (answer input direction)⟩)
      Sum.inl)
    Sum.inl

@[simp] theorem call_state (query : α → p.A) (answer : (input : α) → p.B (query input) → β) :
    (call query answer).State = (α ⊕ β) := rfl

@[simp] theorem call_init (query : α → p.A) (answer : (input : α) → p.B (query input) → β)
    (input : α) : (call query answer).init input = Sum.inl input := rfl

@[simp] theorem view_call_inl (query : α → p.A) (answer : (input : α) → p.B (query input) → β)
    (input : α) :
    (call query answer).view (Sum.inl input) =
      Sum.inr ⟨query input, fun direction ↦ Sum.inr (answer input direction)⟩ :=
  view_ofStep _ _ _

@[simp] theorem view_call_inr (query : α → p.A) (answer : (input : α) → p.B (query input) → β)
    (value : β) : (call query answer).view (Sum.inr value) = Sum.inl value :=
  view_ofStep _ _ _

/-- The call machine implements the program that makes the call and returns the answer map's
value. -/
theorem implements_call (query : α → p.A) (answer : (input : α) → p.B (query input) → β) :
    (call query answer).Implements fun input ↦
      (FreeM.lift (query input)).bind fun direction ↦ FreeM.pure (answer input direction) := by
  have hreturn : ∀ value, (call query answer).toDynSystem.behavior (Sum.inr value) =
      Resumption.pure value := fun value ↦
    Resumption.eq_of_dest_eq (by rw [dest_behavior_view, view_call_inr, Resumption.dest_pure]; rfl)
  intro input
  apply Resumption.eq_of_dest_eq
  rw [dest_denote, call_init, view_call_inl, FreeM.dest_toResumption_lift_bind]
  simp only [Sum.map_inr]
  exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (funext fun direction ↦ hreturn _)))

/-! ## Case analysis on the input -/

/-- Run `M₁` on a left input and `M₂` on a right input. The state records which machine runs, and
each machine keeps its own queries and results. -/
@[implicit_reducible]
def sumElim {γ : Type uγ} (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p γ β) :
    DynComputation.{max u v} p (α ⊕ γ) β :=
  ofStep (S := M₁.State ⊕ M₂.State)
    (Sum.elim (fun state ↦ Sum.map id (p.map Sum.inl) (M₁.view state))
      (fun state ↦ Sum.map id (p.map Sum.inr) (M₂.view state)))
    (Sum.map M₁.init M₂.init)

section SumElim

variable {γ : Type uγ} (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p γ β)

@[simp] theorem sumElim_state : (M₁.sumElim M₂).State = (M₁.State ⊕ M₂.State) := rfl

@[simp] theorem sumElim_init (input : α ⊕ γ) :
    (M₁.sumElim M₂).init input = Sum.map M₁.init M₂.init input := rfl

@[simp] theorem view_sumElim_inl (state : M₁.State) :
    (M₁.sumElim M₂).view (Sum.inl state) = Sum.map id (p.map Sum.inl) (M₁.view state) :=
  view_ofStep _ _ _

@[simp] theorem view_sumElim_inr (state : M₂.State) :
    (M₁.sumElim M₂).view (Sum.inr state) = Sum.map id (p.map Sum.inr) (M₂.view state) :=
  view_ofStep _ _ _

/-- A left state behaves as the state of `M₁` it holds. -/
@[simp] theorem behavior_sumElim_inl (state : M₁.State) :
    (M₁.sumElim M₂).toDynSystem.behavior (Sum.inl state) = M₁.toDynSystem.behavior state :=
  behavior_eq_of_view_eq_map (N := M₁.sumElim M₂) Sum.inl (view_sumElim_inl M₁ M₂) state

/-- A right state behaves as the state of `M₂` it holds. -/
@[simp] theorem behavior_sumElim_inr (state : M₂.State) :
    (M₁.sumElim M₂).toDynSystem.behavior (Sum.inr state) = M₂.toDynSystem.behavior state :=
  behavior_eq_of_view_eq_map (N := M₁.sumElim M₂) Sum.inr (view_sumElim_inr M₁ M₂) state

/-- Case analysis on the input denotes the case analysis of the two denotations. -/
@[simp] theorem denote_sumElim (input : α ⊕ γ) :
    (M₁.sumElim M₂).denote input = Sum.elim M₁.denote M₂.denote input := by
  cases input with
  | inl input => exact behavior_sumElim_inl M₁ M₂ (M₁.init input)
  | inr input => exact behavior_sumElim_inr M₁ M₂ (M₂.init input)

variable {M₁ M₂} in
/-- Case analysis on the input implements the case analysis of the implemented programs. -/
theorem Implements.sumElim {program₁ : α → FreeM p β} {program₂ : γ → FreeM p β}
    (h₁ : M₁.Implements program₁) (h₂ : M₂.Implements program₂) :
    (M₁.sumElim M₂).Implements (Sum.elim program₁ program₂) := by
  rintro (input | input)
  · exact (denote_sumElim M₁ M₂ _).trans (h₁ input)
  · exact (denote_sumElim M₁ M₂ _).trans (h₂ input)

end SumElim

end DynComputation

end DynSystem

end PFunctor

/-- Locally scoped notation for qualitative implementation of a well-founded free
program. The turnstile-style symbol follows the common model-satisfaction
notation used for semantic realization judgments. -/
scoped[PFunctor.DynComputation] infix:50 " ⊨ " =>
  PFunctor.DynSystem.DynComputation.Implements
