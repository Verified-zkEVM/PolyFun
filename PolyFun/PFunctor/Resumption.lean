/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Lens.Basic
public import PolyFun.PFunctor.M

/-!
# Coinductive resumptions over polynomial interfaces

A `Resumption p β` is a possibly infinite computation that either returns a value in `β` or
exposes a visible query from `p` and continues from the selected direction. It has no silent
steps: every step that does not return is a query of `p`. It is the M-type of the
return-or-query polynomial `p + C β`, the coinductive counterpart of `FreeM p β`. A user builds
resumptions with `pure`, `query` and `corec`, inspects them with `dest`, and proves equalities
between them by bisimulation (`bisim`).

## Main definitions

* `PFunctor.Resumption`: possibly infinite computations that return or query `p`.
* `PFunctor.Resumption.dest`: the one-step view, a returned value or a query with its
  continuation.
* `PFunctor.Resumption.corec`: build a resumption from a return-or-query coalgebra.
* `PFunctor.Resumption.HeadMatch`: two resumptions take the same first step, with related
  continuations.
* `PFunctor.Resumption.bind`, `PFunctor.Resumption.map`: substitution of continuations at the
  returned values, and its functor action.
* `PFunctor.Resumption.mapLens`: transport a resumption along a lens of interfaces.
* `PFunctor.Resumption.instMonad`, `PFunctor.Resumption.instLawfulMonad`: the monad structure.

## Main statements

* `PFunctor.Resumption.bisim`: a relation whose related pairs take matching first steps relates
  only equal resumptions.
* `PFunctor.Resumption.corec_unique`: `corec` is the unique map that satisfies the coalgebra
  equation.
* `PFunctor.Resumption.bind_assoc`: `bind` is associative.
* `PFunctor.Resumption.mapLens_bind`: transport along a lens commutes with `bind`.

## Implementation notes

The named `map` and `bind` operations are maximally universe-polymorphic in
their source and target result types. The `Monad` and `LawfulMonad` instances
cover the ordinary specialization in which those result types live in one
chosen universe.
-/

@[expose] public section

universe uA uB uA₂ uB₂ uA₃ uB₃ uα uβ uγ uX uY

namespace PFunctor

/-- A possibly infinite computation that returns a `β` or performs a visible query from `p`,
with no silent steps. It is the M-type of the polynomial `p + C β`. -/
abbrev Resumption (p : PFunctor.{uA, uB}) (β : Type uβ) :=
  M.{max uβ uA, uB} (p + C.{uβ, uB} β)

namespace Resumption

variable {p : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ} {γ : Type uγ}

/-! ## One-step views -/

/-- Reassociate the extension of `p + C β` into the computational
return-or-query view. -/
def unpack {X : Type uX} : (p + C.{uβ, uB} β).Obj X → β ⊕ p.Obj X
  | .mk (Sum.inl position) next => Sum.inr (.mk position next)
  | .mk (Sum.inr value) _ => Sum.inl value

/-- Repack a computational return-or-query view as an extension of `p + C β`. -/
def pack {X : Type uX} : β ⊕ p.Obj X → (p + C.{uβ, uB} β).Obj X
  | Sum.inl value => .mk (Sum.inr value) PEmpty.elim
  | Sum.inr (.mk position next) => .mk (Sum.inl position) next

/- The right-hand sides are spelled with `.mk`, the constructor Mathlib's `M`-type
API (`M.bisim`, `M.dest_mk`, …) states its equations with. -/
@[simp] theorem pack_inl {X : Type uX} (value : β) :
    pack (p := p) (X := X) (Sum.inl value) = .mk (Sum.inr value) PEmpty.elim := rfl

@[simp] theorem pack_inr {X : Type uX} (position : p.A) (next : p.B position → X) :
    pack (Sum.inr (.mk position next) : β ⊕ p.Obj X) = .mk (Sum.inl position) next := rfl

@[simp] theorem unpack_pack {X : Type uX} (step : β ⊕ p.Obj X) :
    unpack (pack step) = step := by
  cases step with
  | inl _ => rfl
  | inr step => rcases step with ⟨_, _⟩; rfl

@[simp] theorem pack_unpack {X : Type uX} (step : (p + C.{uβ, uB} β).Obj X) :
    pack (unpack step) = step := by
  rcases step with ⟨shape, next⟩
  cases shape with
  | inl position => rfl
  | inr value => exact PFunctor.Obj.ext rfl (heq_of_eq (funext fun d => d.elim))

/-- The extension of `p + C β` is equivalent to the computational
return-or-query view. -/
def viewEquiv {X : Type uX} : (p + C.{uβ, uB} β).Obj X ≃ β ⊕ p.Obj X where
  toFun := unpack
  invFun := pack
  left_inv := pack_unpack
  right_inv := unpack_pack

@[simp] theorem unpack_map {X : Type uX} {Y : Type uY} (f : X → Y)
    (step : (p + C.{uβ, uB} β).Obj X) :
    unpack ((p + C.{uβ, uB} β).map f step) =
      Sum.map (fun value : β => value) (p.map f) (unpack step) := by
  rcases step with ⟨shape, next⟩
  cases shape <;> rfl

theorem pack_sum_map {X : Type uX} {Y : Type uY} (f : X → Y)
    (step : β ⊕ p.Obj X) :
    pack (Sum.map (fun value : β => value) (p.map f) step) =
      (p + C.{uβ, uB} β).map f (pack step) := by
  rcases step with value | ⟨position, next⟩
  · exact PFunctor.Obj.ext rfl (heq_of_eq (funext fun d => d.elim))
  · rfl

/-! ## Constructors, destructor, and corecursor -/

/-- A resumption that immediately returns `value`. -/
def pure (value : β) : Resumption p β :=
  M.mk (pack (Sum.inl value))

/-- A resumption that exposes `position` and continues according to the
selected direction. -/
def query (position : p.A) (next : p.B position → Resumption p β) : Resumption p β :=
  M.mk (pack (Sum.inr (.mk position next)))

/-- Observe whether a resumption returns or performs a visible query. -/
def dest (computation : Resumption p β) : β ⊕ p.Obj (Resumption p β) :=
  unpack (M.dest computation)

@[simp] theorem pack_dest (computation : Resumption p β) :
    pack (dest computation) = M.dest computation :=
  pack_unpack _

/-- The computational destructor is injective, just as the underlying
M-type destructor is. -/
theorem eq_of_dest_eq {left right : Resumption p β} (h : dest left = dest right) :
    left = right := by
  apply M.eq_of_dest_eq
  rw [← pack_dest left, ← pack_dest right, h]

@[simp] theorem dest_inj {left right : Resumption p β} :
    dest left = dest right ↔ left = right :=
  ⟨eq_of_dest_eq, fun h => h ▸ rfl⟩

/-- Build a resumption from a return-or-query coalgebra. -/
def corec {X : Type uX} (step : X → β ⊕ p.Obj X) (seed : X) : Resumption p β :=
  M.corec (fun state => pack (step state)) seed

@[simp] theorem dest_pure (value : β) : dest (pure (p := p) value) = Sum.inl value := by
  simp only [dest, pure, M.dest_mk, unpack_pack]

@[simp] theorem dest_query (position : p.A) (next : p.B position → Resumption p β) :
    dest (query position next) = Sum.inr (.mk position next) := by
  simp only [dest, query, M.dest_mk, unpack_pack]

@[simp] theorem dest_corec {X : Type uX} (step : X → β ⊕ p.Obj X) (seed : X) :
    dest (corec step seed) =
      Sum.map (fun value : β => value) (p.map (corec step)) (step seed) := by
  unfold dest corec
  rw [M.dest_corec, unpack_map, unpack_pack]

/-- Corecursing from the destructor reconstructs the original resumption. -/
@[simp] theorem corec_dest (computation : Resumption p β) :
    corec dest computation = computation := by
  unfold corec
  have hstep : (fun state : Resumption p β => pack (dest state)) = M.dest := funext pack_dest
  rw [hstep]
  exact M.corec_dest computation

/-! ## Coinduction and finality -/

/-- Two resumptions have matching computational heads with respect to `R`
when they return the same value, or expose the same query position and have
pointwise `R`-related continuations. -/
inductive HeadMatch (R : Resumption p β → Resumption p β → Prop) :
    Resumption p β → Resumption p β → Prop where
  | pure {left right : Resumption p β} (value : β)
      (left_dest : dest left = Sum.inl value)
      (right_dest : dest right = Sum.inl value) :
      HeadMatch R left right
  | query {left right : Resumption p β} (position : p.A)
      (left_next right_next : p.B position → Resumption p β)
      (left_dest : dest left = Sum.inr (.mk position left_next))
      (right_dest : dest right = Sum.inr (.mk position right_next))
      (next_rel : ∀ direction, R (left_next direction) (right_next direction)) :
      HeadMatch R left right

/-- Strengthen the relation used below a matching pair of resumption heads. -/
theorem HeadMatch.mono {R S : Resumption p β → Resumption p β → Prop}
    (hRS : ∀ {left right}, R left right → S left right)
    {left right : Resumption p β} (h : HeadMatch R left right) :
    HeadMatch S left right := by
  cases h with
  | pure value left_dest right_dest =>
      exact .pure value left_dest right_dest
  | query position left_next right_next left_dest right_dest next_rel =>
      exact .query position left_next right_next left_dest right_dest
        (fun direction => hRS (next_rel direction))

/-- Computational-view bisimulation principle for resumptions. Clients need
not expose the implementation polynomial `p + C β` or use raw `M.bisim`. -/
theorem bisim (R : Resumption p β → Resumption p β → Prop)
    (step : ∀ left right, R left right → HeadMatch R left right)
    {left right : Resumption p β} (h : R left right) : left = right := by
  refine M.bisim R ?_ left right h
  intro currentLeft currentRight hrel
  cases step currentLeft currentRight hrel with
  | pure value left_dest right_dest =>
      refine ⟨Sum.inr value, PEmpty.elim, PEmpty.elim, ?_, ?_, fun direction => ?_⟩
      · rw [← pack_dest, left_dest, pack_inl]
      · rw [← pack_dest, right_dest, pack_inl]
      · exact direction.elim
  | query position left_next right_next left_dest right_dest next_rel =>
      refine ⟨Sum.inl position, left_next, right_next, ?_, ?_, next_rel⟩
      · rw [← pack_dest, left_dest, pack_inr]
      · rw [← pack_dest, right_dest, pack_inr]

/-- Finality of `Resumption`: a function satisfying the computational
coalgebra equation is the computational corecursor. -/
theorem corec_unique {X : Type uX} (step : X → β ⊕ p.Obj X)
    (f : X → Resumption p β)
    (hf : ∀ state, dest (f state) =
      Sum.map (fun value : β => value) (p.map f) (step state)) :
    f = corec step := by
  unfold corec
  apply M.corec_unique (fun state => pack (step state)) f
  intro state
  rw [← pack_dest, hf]
  exact pack_sum_map f (step state)

/-! ## Functorial and monadic structure -/

/-- Lift one visible query, returning the selected direction. -/
def lift (position : p.A) : Resumption p (p.B position) :=
  query position pure

@[simp] theorem dest_lift (position : p.A) :
    dest (β := no_index (p.B position)) (lift position) = Sum.inr (.mk position pure) := by
  simp [lift]

/-- Step coalgebra for `bind`. The right summand records that execution has
entered the continuation selected by a returned source value. -/
def bindStep (k : α → Resumption p β) :
    Resumption p α ⊕ Resumption p β →
      β ⊕ p.Obj (Resumption p α ⊕ Resumption p β)
  | Sum.inl computation =>
      match dest computation with
      | Sum.inl value =>
          match dest (k value) with
          | Sum.inl result => Sum.inl result
          | Sum.inr (.mk position next) =>
              Sum.inr (.mk position (fun direction => Sum.inr (next direction)))
      | Sum.inr (.mk position next) =>
          Sum.inr (.mk position (fun direction => Sum.inl (next direction)))
  | Sum.inr computation =>
      match dest computation with
      | Sum.inl result => Sum.inl result
      | Sum.inr (.mk position next) =>
          Sum.inr (.mk position (fun direction => Sum.inr (next direction)))

/-- Monadic bind on resumptions. Named bind permits source and target result
types in different universes. -/
def bind (computation : Resumption p α) (k : α → Resumption p β) : Resumption p β :=
  corec (bindStep k) (Sum.inl computation)

/-- Map a function over the returned value of a resumption. Named map permits
source and target result types in different universes. -/
def map (f : α → β) (computation : Resumption p α) : Resumption p β :=
  bind computation (fun value => pure (f value))

private theorem corec_bindStep_inr (k : α → Resumption p β)
    (computation : Resumption p β) :
    corec (bindStep k) (Sum.inr computation) = computation := by
  refine M.bisim
    (fun left right => left = corec (bindStep k) (Sum.inr right)) ?_ _ _ rfl
  rintro left right rfl
  rcases h : dest right with result | ⟨position, next⟩
  · refine ⟨Sum.inr result, PEmpty.elim, PEmpty.elim, ?_, ?_, fun direction => ?_⟩
    · rw [← pack_dest, ← pack_inl]
      apply congrArg pack
      simp only [dest_corec, bindStep, h, Sum.map_inl]
    · rw [← pack_dest, ← pack_inl]
      exact congrArg pack h
    · exact direction.elim
  · refine ⟨Sum.inl position,
      (fun direction : p.B position => corec (bindStep k) (Sum.inr (next direction))),
      next, ?_, ?_, fun direction => rfl⟩
    · rw [← pack_dest, ← pack_inr]
      apply congrArg pack
      simp only [dest_corec, bindStep, h]
      rfl
    · rw [← pack_dest, ← pack_inr]
      exact congrArg pack h

@[simp] theorem dest_bind (computation : Resumption p α) (k : α → Resumption p β) :
    dest (bind computation k) =
      match dest computation with
      | Sum.inl value => dest (k value)
      | Sum.inr (.mk position next) =>
          Sum.inr (.mk position (fun direction => bind (next direction) k)) := by
  unfold bind
  rw [dest_corec]
  rcases h : dest computation with value | ⟨position, next⟩
  · rcases hk : dest (k value) with result | ⟨position, next⟩
    · simp [bindStep, h, hk]
    · simp only [bindStep, h, hk]
      apply congrArg Sum.inr
      apply PFunctor.Obj.ext
      · rfl
      · apply heq_of_eq
        funext direction
        exact corec_bindStep_inr k (next direction)
  · simp only [bindStep, h]
    rfl

@[simp] theorem pure_bind (value : α) (k : α → Resumption p β) :
    bind (pure value) k = k value := by
  apply eq_of_dest_eq
  simp

@[simp] theorem bind_query (position : p.A) (next : p.B position → Resumption p α)
    (k : α → Resumption p β) :
    bind (query position next) k = query position (fun direction => bind (next direction) k) := by
  apply eq_of_dest_eq
  simp

@[simp] theorem bind_pure (computation : Resumption p α) :
    bind computation pure = computation := by
  refine M.bisim
    (fun (left right : Resumption p α) =>
      ∃ source : Resumption p α, left = bind source pure ∧ right = source) ?_
    _ _ ⟨computation, rfl, rfl⟩
  rintro left right ⟨source, hleft, hright⟩
  rw [hleft, hright]
  rcases h : dest source with value | ⟨position, next⟩
  · refine ⟨Sum.inr value, PEmpty.elim, PEmpty.elim, ?_, ?_, fun direction => ?_⟩
    · rw [← pack_dest, ← pack_inl]
      simp_all
    · rw [← pack_dest, ← pack_inl]
      exact congrArg pack h
    · exact direction.elim
  · refine ⟨Sum.inl position, (fun direction : p.B position => bind (next direction) pure), next,
      ?_, ?_, fun direction => ⟨next direction, rfl, rfl⟩⟩
    · rw [← pack_dest, ← pack_inr]
      simp_all
    · rw [← pack_dest, ← pack_inr]
      exact congrArg pack h

/-- Associativity of `bind`: binding `k` and then `k'` is binding the composite continuation
`fun value => bind (k value) k'`. -/
theorem bind_assoc (computation : Resumption p α) (k : α → Resumption p β)
    (k' : β → Resumption p γ) :
    bind (bind computation k) k' = bind computation (fun value => bind (k value) k') := by
  refine M.bisim
    (fun (left right : Resumption p γ) => left = right ∨ ∃ source : Resumption p α,
      left = bind (bind source k) k' ∧
      right = bind source (fun value => bind (k value) k')) ?_
    _ _ (Or.inr ⟨computation, rfl, rfl⟩)
  rintro left right hrel
  rcases hrel with hEq | ⟨source, hleft, hright⟩
  · subst left
    rcases h : M.dest right with ⟨shape, next⟩
    exact ⟨shape, next, next, rfl, rfl, fun _ => Or.inl rfl⟩
  · rw [hleft, hright]
    rcases h : dest source with value | ⟨position, next⟩
    · rw [show source = pure value by
        apply eq_of_dest_eq
        simpa using h]
      simp only [pure_bind]
      rcases hk : M.dest (bind (k value) k') with ⟨shape, next⟩
      exact ⟨shape, next, next, rfl, rfl, fun _ => Or.inl rfl⟩
    · refine ⟨Sum.inl position,
        (fun direction : p.B position => bind (bind (next direction) k) k'),
        (fun direction : p.B position => bind (next direction) (fun value => bind (k value) k')),
        ?_, ?_, fun direction => Or.inr ⟨next direction, rfl, rfl⟩⟩
      · rw [← pack_dest, ← pack_inr]
        simp_all
      · rw [← pack_dest, ← pack_inr]
        simp_all

@[simp] theorem map_pure (f : α → β) (value : α) :
    map f (pure (p := p) value) = pure (f value) := by
  simp [map]

@[simp] theorem map_query (f : α → β) (position : p.A)
    (next : p.B position → Resumption p α) :
    map f (query position next) = query position (fun direction => map f (next direction)) := by
  simp [map]

@[simp] theorem map_id (computation : Resumption p α) :
    map id computation = computation := by
  change bind computation pure = computation
  exact bind_pure computation

theorem map_comp (g : β → γ) (f : α → β) (computation : Resumption p α) :
    map (g ∘ f) computation = map g (map f computation) := by
  rw [map, map, map, bind_assoc]
  simp

/-! ## Interface transport -/

section MapLens

variable {q : PFunctor.{uA₂, uB₂}} {r : PFunctor.{uA₃, uB₃}}

/-- One-step coalgebra for transporting a resumption along a polynomial
lens. The lens sends query positions forward and runtime directions backward. -/
def mapLensStep (lens : Lens p q) :
    Resumption p β → β ⊕ q.Obj (Resumption p β)
  | computation => match dest computation with
    | Sum.inl value => Sum.inl value
    | Sum.inr (.mk position next) =>
        Sum.inr (.mk (lens.toFunA position) fun direction => next (lens.toFunB position direction))

/-- Transport a resumption along a polynomial lens. -/
def mapLens (lens : Lens p q) (computation : Resumption p β) : Resumption q β :=
  corec (mapLensStep lens) computation

@[simp] theorem dest_mapLens (lens : Lens p q) (computation : Resumption p β) :
    dest (mapLens lens computation) = match dest computation with
      | Sum.inl value => Sum.inl value
      | Sum.inr (.mk position next) =>
          Sum.inr (.mk (lens.toFunA position) fun direction =>
            mapLens lens (next (lens.toFunB position direction))) := by
  unfold mapLens
  rw [dest_corec]
  rcases h : dest computation with value | ⟨position, next⟩
  · simp [mapLensStep, h]
  · simp only [mapLensStep, h]
    rfl

@[simp] theorem mapLens_pure (lens : Lens p q) (value : β) :
    mapLens lens (pure value) = pure value := by
  apply eq_of_dest_eq
  simp

@[simp] theorem mapLens_query (lens : Lens p q) (position : p.A)
    (next : p.B position → Resumption p β) :
    mapLens lens (query position next) =
      query (lens.toFunA position)
        (fun direction => mapLens lens (next (lens.toFunB position direction))) := by
  apply eq_of_dest_eq
  simp

@[simp] theorem mapLens_id (computation : Resumption p β) :
    mapLens (Lens.id p) computation = computation := by
  apply bisim
    (fun left right => ∃ source,
      left = mapLens (Lens.id p) source ∧ right = source)
  · rintro left right ⟨source, hleft, hright⟩
    subst left right
    rcases h : dest source with value | ⟨position, next⟩
    · exact .pure value (by rw [dest_mapLens, h]) h
    · exact .query position
        (fun direction => mapLens (Lens.id p) (next direction)) next
        (by rw [dest_mapLens, h]) h
        (fun direction => ⟨next direction, rfl, rfl⟩)
  · exact ⟨computation, rfl, rfl⟩

@[simp] theorem mapLens_mapLens (lens₂ : Lens q r) (lens₁ : Lens p q)
    (computation : Resumption p β) :
    mapLens lens₂ (mapLens lens₁ computation) =
      mapLens (lens₂ ∘ₗ lens₁) computation := by
  apply bisim
    (fun left right => ∃ source,
      left = mapLens lens₂ (mapLens lens₁ source) ∧
      right = mapLens (lens₂ ∘ₗ lens₁) source)
  · rintro left right ⟨source, rfl, rfl⟩
    rcases h : dest source with value | ⟨position, next⟩
    · exact .pure value (by simp [h]) (by simp [h])
    · exact .query (lens₂.toFunA (lens₁.toFunA position))
        (fun direction => mapLens lens₂
          (mapLens lens₁ (next (lens₁.toFunB position
            (lens₂.toFunB (lens₁.toFunA position) direction)))))
        (fun direction => mapLens (lens₂ ∘ₗ lens₁)
          (next (lens₁.toFunB position
            (lens₂.toFunB (lens₁.toFunA position) direction))))
        (by rw [dest_mapLens, dest_mapLens, h])
        (by rw [dest_mapLens, h]; rfl)
        (fun direction => ⟨_, rfl, rfl⟩)
  · exact ⟨computation, rfl, rfl⟩

theorem mapLens_bind (lens : Lens p q) (computation : Resumption p α)
    (k : α → Resumption p β) :
    mapLens lens (bind computation k) =
      bind (mapLens lens computation) (fun value => mapLens lens (k value)) := by
  apply bisim
    (fun left right => left = right ∨ ∃ source : Resumption p α,
      left = mapLens lens (bind source k) ∧
      right = bind (mapLens lens source) (fun value => mapLens lens (k value)))
  · intro left right hrel
    rcases hrel with hEq | ⟨source, hleft, hright⟩
    · subst left
      rcases h : dest right with value | ⟨position, next⟩
      · exact .pure value h h
      · exact .query position next next h h (fun _ => Or.inl rfl)
    · subst left right
      rcases h : dest source with value | ⟨position, next⟩
      · rw [show source = pure value by apply eq_of_dest_eq; simpa using h]
        simp only [pure_bind, mapLens_pure]
        rcases hk : dest (mapLens lens (k value)) with result | ⟨position, next⟩
        · exact .pure result hk hk
        · exact .query position next next hk hk (fun _ => Or.inl rfl)
      · exact .query (lens.toFunA position)
          (fun direction => mapLens lens
            (bind (next (lens.toFunB position direction)) k))
          (fun direction => bind
            (mapLens lens (next (lens.toFunB position direction)))
            (fun value => mapLens lens (k value)))
          (by simp [h]) (by simp [h])
          (fun direction => Or.inr ⟨next (lens.toFunB position direction), rfl, rfl⟩)
  · exact Or.inr ⟨computation, rfl, rfl⟩

theorem mapLens_map (lens : Lens p q) (f : α → β)
    (computation : Resumption p α) :
    mapLens lens (map f computation) = map f (mapLens lens computation) := by
  unfold map
  rw [mapLens_bind]
  simp

end MapLens

section Instances

universe u

variable {p : PFunctor.{uA, uB}} {α β γ : Type u}

/-- The monad of resumptions over `p`, with `Resumption.pure` as return and `Resumption.bind` as
bind, for result types in one universe. -/
instance instMonad : Monad (Resumption p) where
  pure := pure
  bind := bind

/-- The monadic return is the resumption leaf constructor. -/
theorem pure_eq_pure (value : α) : (Pure.pure value : Resumption p α) = pure value := rfl

/-- The monadic sequencing operation is resumption substitution. -/
theorem bind_eq_bind (tree : Resumption p α) (next : α → Resumption p β) :
    tree >>= next = bind tree next := rfl

@[simp] theorem map_eq_functor_map (f : α → β) (computation : Resumption p α) :
    f <$> computation = map f computation := rfl

/-- Resumptions over `p` form a lawful monad. -/
instance instLawfulMonad : LawfulMonad (Resumption p) := LawfulMonad.mk'
  (bind_pure_comp := by intros; rfl)
  (id_map := map_id)
  (pure_bind := pure_bind)
  (bind_assoc := bind_assoc)

end Instances

end Resumption

end PFunctor
