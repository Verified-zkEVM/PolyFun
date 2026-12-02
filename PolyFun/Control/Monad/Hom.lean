/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Mathlib.Control.Monad.Basic

/-!
# Morphisms between monads

A morphism of monads `m →ᵐ n` is a family of maps `m α → n α` that preserves `pure` and `bind`.
This file defines it as a structure, `MonadHom`. Between lawful monads, its map is natural
in the result type (`MonadHom.mmap_map`). A morphism is then data: a caller chooses it,
passes it as an argument, composes it with others and maps it through a monad transformer. Some
morphisms are canonical for the pair `(m, n)`, and instance search should find them. These belong
instead to core's lifting classes: `MonadLift` / `MonadLiftT` supply the map and
`LawfulMonadLift` / `LawfulMonadLiftT` (`Init/Control/Lawful/MonadLift/`) supply the same two
laws. `MonadHom.ofLift` turns a lawful lift into a `MonadHom`.

## Main definitions

- `NatHom`: a family of maps `m α → n α`, with no laws and no naturality condition.
- `MonadHom`: a family of maps that preserves `pure` and `bind`, written `m →ᵐ n`.
- `MonadHom.ofLift`: the morphism given by a lawful monad lift.
- `MonadHom.id` and `MonadHom.comp`: identity and composition, written `G ∘ᵐ F`.
- `MonadHom.pure`: the embedding of `Id` into a lawful monad by `pure`.
- `StateT.mapHom`, `ReaderT.mapHom`, `OptionT.mapHom`, `ExceptT.mapHom`: a morphism
  `m →ᵐ n` mapped through a monad transformer.

## Main statements

- `MonadHom.mmap_bind`: a morphism commutes with `bind`.
- `MonadHom.mmap_map`: between lawful monads, a morphism commutes with `<$>`.

## Implementation notes

Core has instances of the lifting classes for the standard transformers and a `liftM_*` simp
set. This file does not restate them. There is no instance that turns a `MonadHom` into a
`MonadLift`: instance search would then choose between morphisms that are different maps.

`MonadHom` is one structure that carries both the `pure` law and the `bind` law. There is no
`PureHom` / `BindHom` split in the style of Mathlib's `OneHom` / `MulHom`, and no
`MonadHomClass`. A `PureHom` would only preserve a pointing, and a `BindHom` would need laws
for a non-unital semimonad. Core's `LawfulMonadLift` also packages the `pure` and `bind` laws
together, and Mathlib's `CategoryTheory.MonadHom` packages compatibility with both the unit and
the multiplication. Batteries' `LawfulAlternativeLift` states its laws alongside a monad lift
rather than splitting the two monad laws. There is no `FunLike` instance either: a family
`(α : Type u) → FunLike F (m α) (n α)` would not give one function-like view of the whole
polymorphic family. PolyFun defines no structure for monad equivalences: two inverse
`MonadHom`s express one.

Mathlib's `CategoryTheory.MonadHom` is a morphism between categorical monads on a fixed
category. Here `MonadHom` allows monads with different output universes. The free-monad and
interaction APIs can use these polymorphic maps. For example, `PFunctor.FreeM.liftMHom'` in
`PolyFun/PFunctor/Free/Basic.lean` takes the underlying `NatHom` directly.
-/

@[expose] public section

universe u v w x y

variable {m : Type u → Type v} {n : Type u → Type w}

/-- A `NatHom m n` for two functors `m` and `n` is a map `m α → n α` for each possible type `α`.
It carries no naturality condition: it is a family of maps rather than a morphism `m ⟶ n` of
the functor category. -/
structure NatHom (m : Type u → Type v) (n : Type u → Type w) where
  /-- The underlying family of maps `m α → n α`, one for each type `α`. -/
  toFun : (α : Type u) → m α → n α

/-- `f mx` notation for `NatHom m n` applied to an element of `m α`, with implicit `α` inferred. -/
instance : CoeFun (NatHom m n) (fun _f => {α : Type u} → m α → n α) where
  coe f {α} x := f.toFun α x

/-- A `MonadHom m n` bundles a monad map `m ⟶ n` (represented as a `NatHom`) with proofs that
it respects the `bind` and `pure` operations in the underlying monad. -/
@[ext] structure MonadHom (m : Type u → Type v) [Pure m] [Bind m]
    (n : Type u → Type w) [Pure n] [Bind n] extends NatHom m n where
  /-- The map sends `pure x` to `pure x`. -/
  toFun_pure' {α} (x : α) : toFun α (pure x) = pure x
  /-- The map preserves bind, applying the map to `x` and to each computation `y a`. -/
  toFun_bind' {α β} (x : m α) (y : α → m β) :
    toFun β (x >>= y) = toFun α x >>= fun x => toFun β (y x)

@[inherit_doc] infixr:25 " →ᵐ " => MonadHom

attribute [simp, grind =] MonadHom.toFun_pure' MonadHom.toFun_bind'

/-- `F mx` notation for `m →ᵐ n` applied to an element of `m α`, with implicit `α` inferred. -/
instance {m : Type u → Type v} [Pure m] [Bind m] {n : Type u → Type w} [Pure n] [Bind n] :
    CoeFun (m →ᵐ n) (fun _f => {α : Type u} → m α → n α) where
  coe f {α} x := f.toFun α x

namespace MonadHom

variable {m : Type u → Type v} [Monad m]
  {n : Type u → Type w} [Monad n]
  {n' : Type u → Type x} [Monad n']
  {n'' : Type u → Type y} [Monad n'']
  {α β γ : Type u}

/-- Extensionality for monad homomorphisms: two morphisms agreeing on every argument at every
type are equal. -/
@[ext] protected theorem ext' {F G : m →ᵐ n}
    (h : ∀ α (x : m α), F x = G x) : F = G :=
  MonadHom.ext (funext fun α => funext fun x => h α x)

@[grind =] lemma mmap_pure (F : m →ᵐ n) (x : α) : F (pure x) = pure x :=
  F.toFun_pure' x

/-- A monad morphism commutes with `bind`: `F (mx >>= my)` is `F mx >>= fun x => F (my x)`. -/
@[grind =] lemma mmap_bind (F : m →ᵐ n) (mx : m α) (my : α → m β) :
    F (mx >>= my) = F mx >>= fun x => F (my x) :=
  F.toFun_bind' mx my

/-- Between lawful monads, a monad morphism commutes with `<$>`. -/
@[simp, grind =] lemma mmap_map [LawfulMonad m] [LawfulMonad n] (F : m →ᵐ n) (x : m α) (g : α → β) :
    F (g <$> x) = g <$> F x := by simp [monad_norm]

@[simp] lemma mmap_seq [LawfulMonad m] [LawfulMonad n] (F : m →ᵐ n) (x : m (α → β)) (y : m α) :
    F (x <*> y) = F x <*> F y := by simp [seq_eq_bind_map, F.mmap_bind, F.mmap_map]

@[simp] lemma mmap_seqLeft [LawfulMonad m] [LawfulMonad n] (F : m →ᵐ n) (x : m α) (y : m β) :
    F (x <* y) = F x <* F y := by simp [seqLeft_eq]

@[simp] lemma mmap_seqRight [LawfulMonad m] [LawfulMonad n] (F : m →ᵐ n) (x : m α) (y : m β) :
    F (x *> y) = F x *> F y := by simp [seqRight_eq]

@[simp] lemma mmap_ite (F : m →ᵐ n) (c : Prop) [Decidable c] (x y : m α) :
    F (if c then x else y) = if c then F x else F y := by split <;> rfl

@[simp] lemma mmap_dite (F : m →ᵐ n) (c : Prop) [Decidable c] (x : c → m α)
    (y : ¬ c → m α) : F (if h : c then x h else y h) = if h : c then F (x h) else F (y h) := by
  split <;> rfl

@[simp] lemma mmap_option_elim {γ : Type x} (F : m →ᵐ n) (o : Option γ) (x : m α)
    (f : γ → m α) : F (o.elim x f) = o.elim (F x) fun c => F (f c) := by cases o <;> rfl

@[simp] lemma mmap_sum_elim {γ : Type x} {δ : Type y} (F : m →ᵐ n) (s : γ ⊕ δ) (f : γ → m α)
    (g : δ → m α) : F (s.elim f g) = s.elim (fun c => F (f c)) fun d => F (g d) := by
  cases s <;> rfl

/-- Construct a `MonadHom` from a lawful monad lift. -/
def ofLift (m : Type u → Type v) (n : Type u → Type w) [Monad m] [Monad n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] : m →ᵐ n where
  toFun _ mx := liftM mx
  toFun_pure' := by simp
  toFun_bind' := by simp

@[simp, grind =] lemma ofLift_apply [MonadLiftT m n] [LawfulMonadLiftT m n] {α : Type u} (x : m α) :
    ofLift m n x = liftM x := rfl

/-- The identity morphism between a monad and itself. -/
def id (m : Type u → Type v) [Monad m] : m →ᵐ m where
  toFun _ mx := mx
  toFun_pure' _ := by simp
  toFun_bind' _ _ := by simp

@[simp, grind =] lemma id_apply (mx : m α) : MonadHom.id m mx = mx := rfl

/-- Compose two `MonadHom`s together by applying them in sequence. -/
protected def comp (G : n →ᵐ n') (F : m →ᵐ n) : m →ᵐ n' where
  toFun _ := G.toFun _ ∘ F.toFun _
  toFun_pure' := by simp
  toFun_bind' := by simp

/-- Infix notation for composition of monad homomorphisms, `G ∘ᵐ F`. The superscript
matches the arrow `→ᵐ` and keeps the glyph distinct from Mathlib's `κ ∘ₘ μ`. -/
infixr:90 " ∘ᵐ " => MonadHom.comp

@[simp, grind =] lemma comp_apply (G : n →ᵐ n') (F : m →ᵐ n) (x : m α) :
    (G ∘ᵐ F) x = G (F x) := rfl

@[simp, grind =] lemma comp_id (F : m →ᵐ n) : F.comp (MonadHom.id m) = F := rfl

@[simp, grind =] lemma id_comp (F : m →ᵐ n) : (MonadHom.id n).comp F = F := rfl

@[grind =] lemma comp_assoc (H : n' →ᵐ n'') (G : n →ᵐ n') (F : m →ᵐ n) :
    (H ∘ᵐ G) ∘ᵐ F = H ∘ᵐ (G ∘ᵐ F) := rfl

/-- `pure`/`return` lawfully embed the `Id` monad into any lawful monad. -/
protected def pure (m) [Monad m] [LawfulMonad m] : Id →ᵐ m where
  toFun _ mx := pure mx.run
  toFun_pure' x := by simp
  toFun_bind' mx my := by simp

@[simp, grind =] lemma pure_apply (m) [Monad m] [LawfulMonad m] (x : Id α) :
    MonadHom.pure m x = pure x.run := rfl

end MonadHom

namespace StateT

variable {m : Type u → Type v} {n : Type u → Type w} [Monad m] [Monad n] {σ α : Type u}

/-- `StateT σ` maps a monad morphism `φ : m →ᵐ n` to a morphism `StateT σ m →ᵐ StateT σ n`.
From each initial state `s` it applies `φ` to `x.run s`, the run in `m` that returns the result
and the final state. With it, a naturality law of a fold, such as `PFunctor.FreeM.liftM_natural`,
applies to a handler that threads state through `StateT σ`. For example, the target morphism
can interpret the underlying run as an output distribution. -/
def mapHom (φ : m →ᵐ n) : StateT σ m →ᵐ StateT σ n where
  toFun _ x := StateT.mk fun s => φ (x.run s)
  toFun_pure' a := by ext s; simp
  toFun_bind' x y := by ext s; simp

@[simp] lemma run_mapHom (φ : m →ᵐ n) (x : StateT σ m α) (s : σ) :
    (StateT.mapHom φ x).run s = φ (x.run s) := rfl

@[simp] theorem mapHom_id :
    StateT.mapHom (σ := σ) (MonadHom.id m) = MonadHom.id (StateT σ m) := by
  apply MonadHom.ext'
  intro α x
  rfl

variable {n' : Type u → Type x} [Monad n']

@[simp] theorem mapHom_comp (G : n →ᵐ n') (F : m →ᵐ n) :
    StateT.mapHom (σ := σ) (G ∘ᵐ F) =
      StateT.mapHom (σ := σ) G ∘ᵐ StateT.mapHom (σ := σ) F := by
  apply MonadHom.ext'
  intro α x
  rfl

end StateT

namespace ReaderT

variable {m : Type u → Type v} {n : Type u → Type w} [Monad m] [Monad n] {ρ α : Type u}

/-- `ReaderT ρ` is functorial on monad morphisms, acting under the environment. -/
def mapHom (φ : m →ᵐ n) : ReaderT ρ m →ᵐ ReaderT ρ n where
  toFun _ x := ReaderT.mk fun r => φ (x.run r)
  toFun_pure' a := by ext r; simp
  toFun_bind' x y := by ext r; simp

@[simp] lemma run_mapHom (φ : m →ᵐ n) (x : ReaderT ρ m α) (r : ρ) :
    (ReaderT.mapHom φ x).run r = φ (x.run r) := rfl

@[simp] theorem mapHom_id :
    ReaderT.mapHom (ρ := ρ) (MonadHom.id m) = MonadHom.id (ReaderT ρ m) := by
  apply MonadHom.ext'
  intro α x
  rfl

variable {n' : Type u → Type x} [Monad n']

@[simp] theorem mapHom_comp (G : n →ᵐ n') (F : m →ᵐ n) :
    ReaderT.mapHom (ρ := ρ) (G ∘ᵐ F) =
      ReaderT.mapHom (ρ := ρ) G ∘ᵐ ReaderT.mapHom (ρ := ρ) F := by
  apply MonadHom.ext'
  intro α x
  rfl

end ReaderT

namespace OptionT

variable {m : Type u → Type v} {n : Type u → Type w} [Monad m] [Monad n] {α : Type u}

/-- `OptionT` is functorial on monad morphisms. The failure branch is preserved because a
monad morphism commutes with `pure`, so `none` is carried to `none`. -/
def mapHom (φ : m →ᵐ n) : OptionT m →ᵐ OptionT n where
  toFun _ x := OptionT.mk (φ x.run)
  toFun_pure' a := by
    apply OptionT.ext
    simp [OptionT.run_pure]
  toFun_bind' x y := by
    apply OptionT.ext
    have h : ∀ a : Option _, φ (a.elim (pure none) fun b => (y b).run)
        = a.elim (pure none) fun b => φ ((y b).run) := by
      intro a; cases a <;> simp
    simp only [OptionT.run_bind, OptionT.mk, Option.elimM, MonadHom.mmap_bind, h]
    rfl

@[simp] lemma run_mapHom (φ : m →ᵐ n) (x : OptionT m α) :
    (OptionT.mapHom φ x).run = φ x.run := rfl

@[simp] theorem mapHom_id :
    OptionT.mapHom (MonadHom.id m) = MonadHom.id (OptionT m) := by
  apply MonadHom.ext'
  intro α x
  rfl

variable {n' : Type u → Type x} [Monad n']

@[simp] theorem mapHom_comp (G : n →ᵐ n') (F : m →ᵐ n) :
    OptionT.mapHom (G ∘ᵐ F) = OptionT.mapHom G ∘ᵐ OptionT.mapHom F := by
  apply MonadHom.ext'
  intro α x
  rfl

end OptionT

namespace ExceptT

variable {m : Type u → Type v} {n : Type u → Type w} [Monad m] [Monad n] {ε α : Type u}

/-- `ExceptT ε` is functorial on monad morphisms. As for `OptionT`, the error branch
survives because a monad morphism preserves `pure`. -/
def mapHom (φ : m →ᵐ n) : ExceptT ε m →ᵐ ExceptT ε n where
  toFun _ x := ExceptT.mk (φ x.run)
  toFun_pure' a := by
    apply ExceptT.ext
    simp [ExceptT.run_pure]
  toFun_bind' x y := by
    apply ExceptT.ext
    simp only [ExceptT.run_bind, ExceptT.mk, MonadHom.mmap_bind]
    exact bind_congr fun a => by cases a with
      | error e => simp
      | ok b => rfl

@[simp] lemma run_mapHom (φ : m →ᵐ n) (x : ExceptT ε m α) :
    (ExceptT.mapHom φ x).run = φ x.run := rfl

@[simp] theorem mapHom_id :
    ExceptT.mapHom (ε := ε) (MonadHom.id m) = MonadHom.id (ExceptT ε m) := by
  apply MonadHom.ext'
  intro α x
  rfl

variable {n' : Type u → Type x} [Monad n']

@[simp] theorem mapHom_comp (G : n →ᵐ n') (F : m →ᵐ n) :
    ExceptT.mapHom (ε := ε) (G ∘ᵐ F) =
      ExceptT.mapHom (ε := ε) G ∘ᵐ ExceptT.mapHom (ε := ε) F := by
  apply MonadHom.ext'
  intro α x
  rfl

end ExceptT
