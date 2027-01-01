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
  rcases step with _ | ⟨_, _⟩ <;> rfl

@[simp] theorem pack_unpack {X : Type uX} (step : (p + C.{uβ, uB} β).Obj X) :
    pack (unpack step) = step := by
  rcases step with ⟨position | value, next⟩
  · rfl
  · exact PFunctor.Obj.ext rfl (heq_of_eq (funext fun d => d.elim))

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
  rcases step with ⟨_ | _, _⟩ <;> rfl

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
    left = right :=
  M.eq_of_dest_eq (viewEquiv.injective h)

@[simp] theorem dest_inj {left right : Resumption p β} :
    dest left = dest right ↔ left = right :=
  ⟨eq_of_dest_eq, fun h => h ▸ rfl⟩

/-- Build a resumption from a return-or-query coalgebra. -/
def corec {X : Type uX} (step : X → β ⊕ p.Obj X) (seed : X) : Resumption p β :=
  M.corec (fun state => pack (step state)) seed

@[simp] theorem dest_pure (value : β) : dest (pure (p := p) value) = Sum.inl value := rfl

@[simp] theorem dest_query (position : p.A) (next : p.B position → Resumption p β) :
    dest (query position next) = Sum.inr (.mk position next) := rfl

@[simp] theorem dest_corec {X : Type uX} (step : X → β ⊕ p.Obj X) (seed : X) :
    dest (corec step seed) =
      Sum.map (fun value : β => value) (p.map (corec step)) (step seed) := by
  unfold dest corec
  rw [M.dest_corec, unpack_map, unpack_pack]

/-- Corecursing from the destructor reconstructs the original resumption. -/
@[simp] theorem corec_dest (computation : Resumption p β) :
    corec dest computation = computation := by
  rw [corec, funext pack_dest, M.corec_dest]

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

/-- Every resumption matches itself when the relation below the heads is reflexive. -/
private theorem HeadMatch.refl {R : Resumption p β → Resumption p β → Prop} (hR : ∀ t, R t t)
    (t : Resumption p β) : HeadMatch R t t := by
  rcases h : dest t with value | ⟨position, next⟩
  · exact .pure value h h
  · exact .query position next next h h fun _ => hR _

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
      refine ⟨Sum.inr value, PEmpty.elim, PEmpty.elim, ?_, ?_, fun direction => direction.elim⟩
      · rw [← pack_dest, left_dest, pack_inl]
      · rw [← pack_dest, right_dest, pack_inl]
  | query position left_next right_next left_dest right_dest next_rel =>
      refine ⟨Sum.inl position, left_next, right_next, ?_, ?_, next_rel⟩
      · rw [← pack_dest, left_dest, pack_inr]
      · rw [← pack_dest, right_dest, pack_inr]

/-- Finality of `Resumption`: a function satisfying the computational
coalgebra equation is the computational corecursor. -/
theorem corec_unique {X : Type uX} (step : X → β ⊕ p.Obj X) (f : X → Resumption p β)
    (hf : ∀ state, dest (f state) =
      Sum.map (fun value : β => value) (p.map f) (step state)) :
    f = corec step :=
  M.corec_unique (fun state => pack (step state)) f fun state => by
    rw [← pack_dest, hf, pack_sum_map]

/-! ## Functorial and monadic structure -/

/-- Lift one visible query, returning the selected direction. -/
def lift (position : p.A) : Resumption p (p.B position) :=
  query position pure

@[simp] theorem dest_lift (position : p.A) :
    dest (β := no_index (p.B position)) (lift position) = Sum.inr (.mk position pure) := rfl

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
  refine bisim (fun left right => left = corec (bindStep k) (Sum.inr right)) ?_ rfl
  rintro _ source rfl
  rcases h : dest source with result | ⟨position, next⟩
  · exact .pure result (by simp [bindStep, h]) h
  · exact .query position _ next (by rw [dest_corec, bindStep, h]; rfl) h fun _ => rfl

@[simp] theorem dest_bind (computation : Resumption p α) (k : α → Resumption p β) :
    dest (bind computation k) =
      match dest computation with
      | Sum.inl value => dest (k value)
      | Sum.inr (.mk position next) =>
          Sum.inr (.mk position (fun direction => bind (next direction) k)) := by
  rcases h : dest computation with value | _
  · refine .trans ?_ (congrArg dest (corec_bindStep_inr k (k value)))
    simp only [bind, dest_corec, bindStep, h]
  · simp only [bind, dest_corec, bindStep, h]
    rfl

@[simp] theorem pure_bind (value : α) (k : α → Resumption p β) :
    bind (pure value) k = k value :=
  eq_of_dest_eq (by simp)

@[simp] theorem bind_query (position : p.A) (next : p.B position → Resumption p α)
    (k : α → Resumption p β) :
    bind (query position next) k = query position (fun direction => bind (next direction) k) :=
  eq_of_dest_eq (by simp)

@[simp] theorem bind_pure (computation : Resumption p α) :
    bind computation pure = computation := by
  refine bisim (fun left right => left = bind right pure) ?_ rfl
  rintro _ source rfl
  rcases h : dest source with value | ⟨position, next⟩
  · exact .pure value (by simp [h]) h
  · exact .query position _ next (by simp [h]) h fun _ => rfl

/-- Associativity of `bind`: binding `k` and then `k'` is binding the composite continuation
`fun value => bind (k value) k'`. -/
theorem bind_assoc (computation : Resumption p α) (k : α → Resumption p β)
    (k' : β → Resumption p γ) :
    bind (bind computation k) k' = bind computation (fun value => bind (k value) k') := by
  refine bisim (fun left right => left = right ∨ ∃ source : Resumption p α,
      left = bind (bind source k) k' ∧ right = bind source fun value => bind (k value) k')
    ?_ (.inr ⟨computation, rfl, rfl⟩)
  rintro left _ (rfl | ⟨source, rfl, rfl⟩)
  · exact .refl (fun _ => .inl rfl) left
  · rcases h : dest source with value | ⟨position, next⟩
    · obtain rfl : source = pure value := eq_of_dest_eq h
      simp only [pure_bind]
      exact .refl (fun _ => .inl rfl) _
    · exact .query position _ _ (by simp [h]) (by simp [h]) fun direction =>
        .inr ⟨next direction, rfl, rfl⟩

@[simp] theorem map_pure (f : α → β) (value : α) :
    map f (pure (p := p) value) = pure (f value) := by
  simp [map]

@[simp] theorem map_query (f : α → β) (position : p.A)
    (next : p.B position → Resumption p α) :
    map f (query position next) = query position (fun direction => map f (next direction)) := by
  simp [map]

@[simp] theorem map_id (computation : Resumption p α) :
    map id computation = computation :=
  bind_pure computation

theorem map_comp (g : β → γ) (f : α → β) (computation : Resumption p α) :
    map (g ∘ f) computation = map g (map f computation) := by
  simp [map, bind_assoc]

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
  simp only [mapLens, dest_corec, mapLensStep]
  rcases dest computation with _ | _ <;> rfl

@[simp] theorem mapLens_pure (lens : Lens p q) (value : β) :
    mapLens lens (pure value) = pure value :=
  eq_of_dest_eq (by simp)

@[simp] theorem mapLens_query (lens : Lens p q) (position : p.A)
    (next : p.B position → Resumption p β) :
    mapLens lens (query position next) =
      query (lens.toFunA position)
        (fun direction => mapLens lens (next (lens.toFunB position direction))) :=
  eq_of_dest_eq (by simp)

@[simp] theorem mapLens_id (computation : Resumption p β) :
    mapLens (Lens.id p) computation = computation := by
  refine bisim (fun left right => left = mapLens (Lens.id p) right) ?_ rfl
  rintro _ source rfl
  rcases h : dest source with value | ⟨position, next⟩
  · exact .pure value (by rw [dest_mapLens, h]) h
  · exact .query position _ next (by rw [dest_mapLens, h]) h fun _ => rfl

@[simp] theorem mapLens_mapLens (lens₂ : Lens q r) (lens₁ : Lens p q)
    (computation : Resumption p β) :
    mapLens lens₂ (mapLens lens₁ computation) =
      mapLens (lens₂ ∘ₗ lens₁) computation := by
  refine bisim (fun left right => ∃ source, left = mapLens lens₂ (mapLens lens₁ source) ∧
    right = mapLens (lens₂ ∘ₗ lens₁) source) ?_ ⟨computation, rfl, rfl⟩
  rintro _ _ ⟨source, rfl, rfl⟩
  rcases h : dest source with value | ⟨position, next⟩
  · exact .pure value (by simp [h]) (by simp [h])
  · exact .query (lens₂.toFunA (lens₁.toFunA position)) _ _
      (by rw [dest_mapLens, dest_mapLens, h]) (by rw [dest_mapLens, h]; rfl)
      fun _ => ⟨_, rfl, rfl⟩

theorem mapLens_bind (lens : Lens p q) (computation : Resumption p α)
    (k : α → Resumption p β) :
    mapLens lens (bind computation k) =
      bind (mapLens lens computation) (fun value => mapLens lens (k value)) := by
  refine bisim (fun left right => left = right ∨ ∃ source : Resumption p α,
      left = mapLens lens (bind source k) ∧
      right = bind (mapLens lens source) fun value => mapLens lens (k value))
    ?_ (.inr ⟨computation, rfl, rfl⟩)
  rintro left _ (rfl | ⟨source, rfl, rfl⟩)
  · exact .refl (fun _ => .inl rfl) left
  · rcases h : dest source with value | ⟨position, next⟩
    · obtain rfl : source = pure value := eq_of_dest_eq h
      simp only [pure_bind, mapLens_pure]
      exact .refl (fun _ => .inl rfl) _
    · exact .query (lens.toFunA position) _ _ (by simp [h]) (by simp [h]) fun direction =>
        .inr ⟨next (lens.toFunB position direction), rfl, rfl⟩

theorem mapLens_map (lens : Lens p q) (f : α → β)
    (computation : Resumption p α) :
    mapLens lens (map f computation) = map f (mapLens lens computation) := by
  simp [map, mapLens_bind]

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
  (bind_pure_comp := fun _ _ => rfl)
  (id_map := map_id)
  (pure_bind := pure_bind)
  (bind_assoc := bind_assoc)

end Instances

end Resumption

end PFunctor
