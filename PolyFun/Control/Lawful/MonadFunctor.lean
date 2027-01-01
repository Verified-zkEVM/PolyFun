/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

/-!
# Lawful monad functors

`MonadFunctor m n` maps an endo-transformation `{β : Type u} → m β → m β` of the inner monad over
the outer one. `LawfulMonadFunctor m n` states that this map preserves the identity and
composites, and `LawfulMonadFunctorT m n` states the same for the reflexive-transitive closure
`MonadFunctorT`, with instances for its reflexive and transitive steps. The classes parallel core's
`LawfulMonadLift` and `LawfulMonadLiftT`.

## Main definitions

* `LawfulMonadFunctor`: the identity and composition laws for one `MonadFunctor m n` step.
* `LawfulMonadFunctorT`: the same laws for `MonadFunctorT m n`. Its laws are exported as the
  simp lemmas `monadMap_id` and `monadMap_comp`.
* `lawfulMonadFunctorRefl`: the reflexive step of `MonadFunctorT` is lawful. An unnamed instance
  covers the transitive step.
-/

@[expose] public section

universe u v w

/-- A `MonadFunctor` whose map preserves the identity and composites of endo-transformations. -/
class LawfulMonadFunctor (m : semiOutParam (Type u → Type v)) (n : Type u → Type w)
    [Monad m] [Monad n] [MonadFunctor m n] : Prop where
  /-- Mapping the identity transformation gives the identity. -/
  monadMap_id {α : Type u} :
    MonadFunctor.monadMap (fun {β} => (id : m β → _)) = (id : n α → _)

  /-- Mapping a composite `f ∘ g` is the composite of the two maps. -/
  monadMap_comp {α : Type u} (f : {β : Type u} → m β → m β) (g : {γ : Type u} → m γ → m γ) :
    (@MonadFunctor.monadMap m n _ α f) ∘ (@MonadFunctor.monadMap m n _ α g) =
      @MonadFunctor.monadMap m n _ α (f ∘ g)

/-- A `MonadFunctorT` whose map preserves the identity and composites of endo-transformations. -/
class LawfulMonadFunctorT (m : Type u → Type v) (n : Type u → Type w) [Monad m] [Monad n]
    [MonadFunctorT m n] : Prop where
  /-- Mapping the identity transformation gives the identity. -/
  monadMap_id {α : Type u} :
    monadMap (fun {β} => (id : m β → _)) = (id : n α → _)

  /-- Mapping a composite `f ∘ g` is the composite of the two maps. -/
  monadMap_comp {α : Type u} (f : {β : Type u} → m β → m β) (g : {γ : Type u} → m γ → m γ) :
    (@monadMap m n _ α f) ∘ (@monadMap m n _ α g) = @monadMap m n _ α (f ∘ g)

export LawfulMonadFunctorT (monadMap_id monadMap_comp)

attribute [simp] monadMap_id monadMap_comp

/-- The transitive step of `MonadFunctorT` preserves lawfulness. -/
instance {m n o} [Monad m] [Monad n] [Monad o] [MonadFunctor n o] [MonadFunctorT m n]
    [LawfulMonadFunctor n o] [LawfulMonadFunctorT m n] : LawfulMonadFunctorT m o where
  monadMap_id {α} := by
    simp only [monadMap, monadMap_id, LawfulMonadFunctor.monadMap_id]
  monadMap_comp f g := by
    simp only [monadMap, monadMap_comp, LawfulMonadFunctor.monadMap_comp]

/-- The reflexive step of `MonadFunctorT` is lawful. -/
instance lawfulMonadFunctorRefl {m} [Monad m] : LawfulMonadFunctorT m m where
  monadMap_id := rfl
  monadMap_comp _ _ := rfl
