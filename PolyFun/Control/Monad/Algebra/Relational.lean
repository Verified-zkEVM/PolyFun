/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Order.CompleteLattice.Basic
public import PolyFun.Control.Monad.Algebra.WP
public import Std.WP

/-!
# Relational monad algebras

A relational monad algebra between monads `m₁` and `m₂` interprets a pair of programs
`x : m₁ α` and `y : m₂ β` against a relational postcondition `post : α → β → l`. It assigns
them a relational weakest precondition `rwp x y post` in the ordered carrier `l`, and the
relational triple `Triple pre x y post` holds exactly when `pre ≤ rwp x y post`. The class is the
two-monad analogue of `MAlgOrdered` and the base of the relational program logic. This file
states triples, bind rules, structural case splits, and lifts through monad transformers for
abstract monads and an abstract ordered carrier. Rules that use monad equations assume
lawfulness. `ExpectationWP.couplingAlgebra`, defined in
`PolyFun/Control/Monad/Measure/Relational/Algebra.lean`, constructs an algebra from couplings
of successful-output measures.

## Main definitions

- `MAlgRelOrdered`: a relational weakest-precondition operator `rwp`, sound for a pair of `pure`
  programs, monotone in the postcondition, and lax at `bind`.
- `MAlgRelOrdered.RelWP`, `MAlgRelOrdered.Triple`: the relational weakest precondition and the
  relational Hoare triple `pre ≤ RelWP x y post`.
- `MAlgRelOrdered.stateTLeft`, `MAlgRelOrdered.stateTRight`, `MAlgRelOrdered.stateTBoth`,
  `MAlgRelOrdered.readerTLeft`, `MAlgRelOrdered.readerTRight`, `MAlgRelOrdered.readerTBoth`:
  named lifts of a relational algebra through `StateT` and `ReaderT` on one side or both.
- `MAlgRelOrdered.optionTLeft`, `MAlgRelOrdered.optionTRight`, `MAlgRelOrdered.exceptTLeft`,
  `MAlgRelOrdered.exceptTRight`: named lifts through `OptionT` and `ExceptT` on one side, which
  read failure as `⊥`.
- `MAlgRelOrdered.StrictBind`: the property that the bind law of a given algebra holds with
  equality.
- `MAlgRelOrdered.Anchored`: the property of a given algebra that ties `rwp` to core weakest
  preconditions of the two sides when one side is `pure`.
- `MAlgRelOrdered.rwpExc`: the relational weakest precondition of two `ExceptT` programs, with a
  postcondition on both success and failure results.

## Main statements

- `MAlgRelOrdered.triple_bind`: the two-sided sequencing rule for triples.
- `MAlgRelOrdered.relWP_bind_left_le`, `MAlgRelOrdered.relWP_bind_right_le`: one-sided bind
  rules, in which only one program takes a bind step.
- `MAlgRelOrdered.StrictBind.relWP_bind`: under `StrictBind`, `RelWP` of two binds equals the
  nested `RelWP`.
- `MAlgRelOrdered.rwpExc_bind_le`: the sequencing rule for `rwpExc`.
- `MAlgRelOrdered.rwpExc_pure_left`, `MAlgRelOrdered.rwpExc_throw_left`: under `Anchored`,
  `rwpExc` with a left side that returns or throws at once equals the unary `wp` of the right
  side's run. The right-hand versions are symmetric.

## Implementation notes

The relational specification monad of Maillard et al.'s *simple framework* (POPL 2020, §2) is
fixed here to `(α → β → l) → l`, and the relational effect observation is the field `rwp`.
`MAlgRelOrdered` is the predicate-transformer case of that framework.

The transformer lifts are named definitions, not instances. Registering a left and a right lift
for the same transformer would give inequivalent instance paths when both sides use it.

## References

The ordered monad algebra perspective follows the `MonadAlgebras` development of the Loom
project (https://github.com/verse-lab/loom), described in the POPL 2026 paper *Foundational
Multi-Modal Program Verifiers* by Vladimir Gladshtein, George Pîrlea, Qiyuan Zhao, Vitaly Kurin,
and Ilya Sergey (DOI: https://doi.org/10.1145/3776719).

The relational framework, the one-sided bind rules and the strict effect observations follow
Maillard et al.: Kenji Maillard, Catalin Hritcu, Exequiel Rivas, and Antoine Van Muylder,
*The Next 700 Relational Program Logics*, POPL 2020
(DOI: https://doi.org/10.1145/3371072). Several rules are the relational counterparts of rules
in SSProve ([HARM+23] in `REFERENCES.md`).
-/

@[expose] public section

universe u v₁ v₂

/-! ### Automation contract

The `@[simp]` set here is deliberately much thinner than the unary one on core's `wp` in
`PolyFun/Control/Monad/ExactWP.lean`, and the reason is structural rather than an
oversight: **the relational layer is inequational by design.** `MAlgRelOrdered`'s
composition axiom is `rwp_bind_le`, an inequality, so the derived structural rules
(`relWP_map_left`, `relWP_map_right`, `relWP_bind_left_le`, `relWP_bind_right_le`) are
`≤` facts and cannot be rewrite rules at all. A relational logic that is equational at
`bind` makes a strictly stronger assumption. `StrictBind` adds exactly that assumption, and
`relWP_bind` is tagged because under that class the law *is* an equation.

The deliberately tagged relational equations are `relWP_pure` at the leaf, `relWP_bind`
under `StrictBind`, the four `rwpExc` corner rules, and the four one-sided `rwpExc` rules
under `Anchored` (`rwpExc_pure_left`, `rwpExc_pure_right`, `rwpExc_throw_left`,
`rwpExc_throw_right`). The remaining structural rules are
directed reasoning steps the user chooses. Reaching for `simp` on a bare `RelWP` goal and
finding nothing happens is the expected behaviour, not a missing lemma.

No `grind` annotations, for the same reason as the unary layer: the bind rules introduce
fresh higher-order arguments on the larger side.
-/

/-- An ordered relational monad algebra between `m₁` and `m₂`: an operator `rwp` that assigns
two programs and a relational postcondition a precondition in the preorder `l`. It returns the
postcondition's value on two `pure` programs, is monotone in the postcondition, and is lax at
`bind`: the nested `rwp` of the two continuations is at most the `rwp` of the two binds. -/
class MAlgRelOrdered (m₁ : Type u → Type v₁) (m₂ : Type u → Type v₂) (l : Type u)
    [Monad m₁] [Monad m₂] [Preorder l] where
  /-- Relational weakest precondition. -/
  rwp : {α β : Type u} → m₁ α → m₂ β → (α → β → l) → l
  /-- Pure rule for the relational weakest precondition. -/
  rwp_pure {α β : Type u} (a : α) (b : β) (post : α → β → l) :
      rwp (pure a) (pure b) post = post a b
  /-- Monotonicity in the relational postcondition. -/
  rwp_mono {α β : Type u} {x : m₁ α} {y : m₂ β} {post post' : α → β → l}
      (hpost : ∀ a b, post a b ≤ post' a b) :
      rwp x y post ≤ rwp x y post'
  /-- Sequential composition rule for relational WPs. -/
  rwp_bind_le {α β γ δ : Type u}
      (x : m₁ α) (y : m₂ β) (f : α → m₁ γ) (g : β → m₂ δ) (post : γ → δ → l) :
      rwp x y (fun a b => rwp (f a) (g b) post) ≤ rwp (x >>= f) (y >>= g) post

namespace MAlgRelOrdered

variable {m₁ : Type u → Type v₁} {m₂ : Type u → Type v₂} {l : Type u}
variable [Monad m₁] [Monad m₂] [Preorder l] [MAlgRelOrdered m₁ m₂ l]
variable {α β γ δ : Type u}

/-- Relational weakest precondition induced by `MAlgRelOrdered`. -/
abbrev RelWP (x : m₁ α) (y : m₂ β) (post : α → β → l) : l :=
  MAlgRelOrdered.rwp x y post

/-- The relational Hoare triple: the precondition `pre` lies below the relational weakest
precondition `RelWP x y post`. -/
def Triple (pre : l) (x : m₁ α) (y : m₂ β) (post : α → β → l) : Prop :=
  pre ≤ RelWP x y post

/-- On two `pure` programs, the relational weakest precondition is the postcondition at their
values. -/
@[simp]
theorem relWP_pure (a : α) (b : β) (post : α → β → l) :
    RelWP (pure a : m₁ α) (pure b : m₂ β) post = post a b :=
  MAlgRelOrdered.rwp_pure a b post

/-- The relational weakest precondition is monotone in the postcondition. -/
theorem relWP_mono (x : m₁ α) (y : m₂ β) {post post' : α → β → l}
    (hpost : ∀ a b, post a b ≤ post' a b) :
    RelWP x y post ≤ RelWP x y post' :=
  MAlgRelOrdered.rwp_mono hpost

/-- The lax bind law: the nested relational weakest precondition of the continuations is at most
that of the two binds. -/
theorem relWP_bind_le (x : m₁ α) (y : m₂ β) (f : α → m₁ γ) (g : β → m₂ δ)
    (post : γ → δ → l) :
    RelWP x y (fun a b => RelWP (f a) (g b) post) ≤ RelWP (x >>= f) (y >>= g) post :=
  MAlgRelOrdered.rwp_bind_le x y f g post

/-- The rule of consequence: a triple stays true under a stronger precondition and a weaker
postcondition. -/
theorem triple_conseq {pre pre' : l} {x : m₁ α} {y : m₂ β} {post post' : α → β → l}
    (hpre : pre' ≤ pre) (hpost : ∀ a b, post a b ≤ post' a b) :
    Triple pre x y post → Triple pre' x y post' := by
  intro hxy
  exact le_trans hpre (le_trans hxy (relWP_mono x y hpost))

/-- Two `pure` programs satisfy a triple whose precondition is at most the postcondition at
their values. -/
theorem triple_pure
    {pre : l} {a : α} {b : β} {post : α → β → l}
    (hpre : pre ≤ post a b) :
    Triple pre (pure a : m₁ α) (pure b : m₂ β) post := by
  simpa [Triple, relWP_pure] using hpre

/-- The two-sided sequencing rule: if `x` and `y` establish the intermediate relation `cut`, and
the continuations `f a` and `g b` establish `post` from `cut a b` for all `a` and `b`, then the
two binds establish `post`. -/
theorem triple_bind {pre : l} {x : m₁ α} {y : m₂ β}
    {f : α → m₁ γ} {g : β → m₂ δ}
    {cut : α → β → l} {post : γ → δ → l}
    (hxy : Triple pre x y cut)
    (hfg : ∀ a b, Triple (cut a b) (f a) (g b) post) :
    Triple pre (x >>= f) (y >>= g) post := by
  have hcut : pre ≤ RelWP x y (fun a b => RelWP (f a) (g b) post) :=
    le_trans hxy (relWP_mono x y hfg)
  exact le_trans hcut (relWP_bind_le x y f g post)

/-- Mapping on the left program is monotone for relational WP. -/
theorem relWP_map_left [LawfulMonad m₁] [LawfulMonad m₂]
    (f : α → γ) (x : m₁ α) (y : m₂ β) (post : γ → β → l) :
    RelWP x y (fun a b => post (f a) b) ≤ RelWP (f <$> x) y post := by
  have hbind := relWP_bind_le x y (fun a => pure (f a)) (fun b => pure b) post
  simpa [Functor.map, bind_pure_comp, relWP_pure] using hbind

/-- Mapping on the right program is monotone for relational WP. -/
theorem relWP_map_right [LawfulMonad m₁] [LawfulMonad m₂]
    (g : β → δ) (x : m₁ α) (y : m₂ β) (post : α → δ → l) :
    RelWP x y (fun a b => post a (g b)) ≤ RelWP x (g <$> y) post := by
  have hbind := relWP_bind_le x y (fun a => pure a) (fun b => pure (g b)) post
  simpa [Functor.map, bind_pure_comp, relWP_pure] using hbind

/-- `Triple` form of `relWP_map_left`. -/
theorem triple_map_left [LawfulMonad m₁] [LawfulMonad m₂]
    (f : α → γ) {pre : l} {x : m₁ α} {y : m₂ β} {post : γ → β → l}
    (h : Triple pre x y (fun a b => post (f a) b)) :
    Triple pre (f <$> x) y post :=
  le_trans h (relWP_map_left f x y post)

/-- `Triple` form of `relWP_map_right`. -/
theorem triple_map_right [LawfulMonad m₁] [LawfulMonad m₂]
    (g : β → δ) {pre : l} {x : m₁ α} {y : m₂ β} {post : α → δ → l}
    (h : Triple pre x y (fun a b => post a (g b))) :
    Triple pre x (g <$> y) post :=
  le_trans h (relWP_map_right g x y post)

/-! ### Asynchronous (one-sided) bind rules

These are the relational counterparts of SSProve's `apply_left` /
`apply_right` (`theories/Relational/GenericRulesSimple.v`) and Maillard
et al.'s asynchronous bind shapes (Eqs. 5–6 of *The Next 700 Relational
Program Logics*). They let one side bind without forcing the other side
to bind in lockstep, by absorbing the inactive side as a `pure`. Both are
direct consequences of `relWP_bind_le` and lawful right-unit.
-/

/-- Asynchronous bind on the left: the right side performs no bind step. -/
theorem relWP_bind_left_le [LawfulMonad m₂]
    (x : m₁ α) (f : α → m₁ γ) (y : m₂ β) (post : γ → β → l) :
    RelWP x y (fun a b => RelWP (f a) (pure b : m₂ β) post) ≤ RelWP (x >>= f) y post := by
  have h := relWP_bind_le (γ := γ) (δ := β) x y f (fun b : β => (pure b : m₂ β)) post
  simpa [bind_pure] using h

/-- Asynchronous bind on the right: the left side performs no bind step. -/
theorem relWP_bind_right_le [LawfulMonad m₁]
    (x : m₁ α) (y : m₂ β) (g : β → m₂ δ) (post : α → δ → l) :
    RelWP x y (fun a b => RelWP (pure a : m₁ α) (g b) post) ≤ RelWP x (y >>= g) post := by
  have h := relWP_bind_le (γ := α) (δ := δ) x y (fun a : α => (pure a : m₁ α)) g post
  simpa [bind_pure] using h

/-- `Triple` form of `relWP_bind_left_le`: chain a left-side `bind` against
a right-side that stays inert. -/
theorem triple_bind_left [LawfulMonad m₂]
    {pre : l} {x : m₁ α} {y : m₂ β} {f : α → m₁ γ}
    {cut : α → β → l} {post : γ → β → l}
    (hxy : Triple pre x y cut)
    (hf : ∀ a b, Triple (cut a b) (f a) (pure b : m₂ β) post) :
    Triple pre (x >>= f) y post := by
  have hcut : pre ≤ RelWP x y (fun a b => RelWP (f a) (pure b : m₂ β) post) :=
    le_trans hxy (relWP_mono x y hf)
  exact le_trans hcut (relWP_bind_left_le x f y post)

/-- `Triple` form of `relWP_bind_right_le`: chain a right-side `bind` against
a left-side that stays inert. -/
theorem triple_bind_right [LawfulMonad m₁]
    {pre : l} {x : m₁ α} {y : m₂ β} {g : β → m₂ δ}
    {cut : α → β → l} {post : α → δ → l}
    (hxy : Triple pre x y cut)
    (hg : ∀ a b, Triple (cut a b) (pure a : m₁ α) (g b) post) :
    Triple pre x (y >>= g) post := by
  have hcut : pre ≤ RelWP x y (fun a b => RelWP (pure a : m₁ α) (g b) post) :=
    le_trans hxy (relWP_mono x y hg)
  exact le_trans hcut (relWP_bind_right_le x y g post)

/-! ### Structural pure rules

Generic case-split rules that let `vcgen`-style proofs peel
boolean, decidable-propositional, dependent-`if`, `Option`, and `Sum`
case splits without unfolding `rwp`. These are the relational analogues
of SSProve's `if_rule` / `nat_rect_rule`
(`theories/Relational/GenericRulesSimple.v`) and Maillard et al.'s R1
rules. The `nat_rect` analogue is intentionally omitted: Lean's
`induction n` is the idiomatic substitute.
-/

/-- Boolean if-then-else with the same scrutinee on both sides. -/
theorem triple_ite (b : Bool) {pre : l} {x x' : m₁ α} {y y' : m₂ β}
    {post : α → β → l}
    (h_t : b = true → Triple pre x y post)
    (h_f : b = false → Triple pre x' y' post) :
    Triple pre (if b then x else x') (if b then y else y') post := by
  grind

/-- Decidable propositional if-then-else with the same scrutinee on both sides. -/
theorem triple_ite_prop {p : Prop} [Decidable p]
    {pre : l} {x x' : m₁ α} {y y' : m₂ β} {post : α → β → l}
    (h_t : p → Triple pre x y post)
    (h_f : ¬ p → Triple pre x' y' post) :
    Triple pre (if p then x else x') (if p then y else y') post := by
  grind

/-- Dependent if-then-else with the same scrutinee on both sides. -/
theorem triple_dite {p : Prop} [Decidable p] {pre : l}
    {x : p → m₁ α} {x' : ¬ p → m₁ α}
    {y : p → m₂ β} {y' : ¬ p → m₂ β}
    {post : α → β → l}
    (h_t : ∀ hp : p, Triple pre (x hp) (y hp) post)
    (h_f : ∀ hnp : ¬ p, Triple pre (x' hnp) (y' hnp) post) :
    Triple pre (if h : p then x h else x' h) (if h : p then y h else y' h) post := by
  grind

/-- `Option.elim` with the same scrutinee on both sides. -/
theorem triple_option_elim {α' : Type u} (oa : Option α') {pre : l}
    {x : m₁ α} {x' : α' → m₁ α}
    {y : m₂ β} {y' : α' → m₂ β}
    {post : α → β → l}
    (h_none : oa = none → Triple pre x y post)
    (h_some : ∀ a, oa = some a → Triple pre (x' a) (y' a) post) :
    Triple pre (oa.elim x x') (oa.elim y y') post := by
  cases oa with
  | none => simpa using h_none rfl
  | some a => simpa using h_some a rfl

/-- `Sum.elim` with the same scrutinee on both sides. -/
theorem triple_sum_elim {α' β' : Type u} (s : α' ⊕ β') {pre : l}
    {x : α' → m₁ α} {x' : β' → m₁ α}
    {y : α' → m₂ β} {y' : β' → m₂ β}
    {post : α → β → l}
    (h_inl : ∀ a, s = .inl a → Triple pre (x a) (y a) post)
    (h_inr : ∀ b, s = .inr b → Triple pre (x' b) (y' b) post) :
    Triple pre (s.elim x x') (s.elim y y') post := by
  cases s with
  | inl a => simpa using h_inl a rfl
  | inr b => simpa using h_inr b rfl

end MAlgRelOrdered

namespace MAlgRelOrdered

section Instances

variable {m₁ : Type u → Type v₁} {m₂ : Type u → Type v₂} {l : Type u}
variable [Monad m₁] [Monad m₂] [LawfulMonad m₁] [LawfulMonad m₂] [Preorder l]
variable [MAlgRelOrdered m₁ m₂ l]

/-- Left `StateT` lift for heterogeneous relational algebras.

This is a named definition rather than a global instance: registering both
left and right lifts creates inequivalent instance paths when both sides use
the same transformer. -/
@[instance_reducible]
noncomputable def stateTLeft (σ : Type u) :
    MAlgRelOrdered (StateT σ m₁) m₂ (σ → l) where
  rwp x y post := fun s =>
    MAlgRelOrdered.rwp (x.run s) y (fun xs b => post xs.1 b xs.2)
  rwp_pure a b post := by simp
  rwp_mono hpost := by
    intro s
    exact MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l) (fun xs b => hpost xs.1 b xs.2)
  rwp_bind_le x y f g post := by
    intro s
    simpa [StateT.run_bind] using
      (MAlgRelOrdered.rwp_bind_le (m₁ := m₁) (m₂ := m₂) (l := l)
        (x := x.run s) (y := y)
        (f := fun xs => (f xs.1).run xs.2) (g := g)
        (post := fun zs d => post zs.1 d zs.2))

/-- Right `StateT` lift for heterogeneous relational algebras. See
`stateTLeft` for why transformer-side choices are explicit. -/
@[instance_reducible]
noncomputable def stateTRight (σ : Type u) :
    MAlgRelOrdered m₁ (StateT σ m₂) (σ → l) where
  rwp x y post := fun s =>
    MAlgRelOrdered.rwp x (y.run s) (fun a ys => post a ys.1 ys.2)
  rwp_pure a b post := by simp
  rwp_mono hpost := by
    intro s
    exact MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l) (fun a ys => hpost a ys.1 ys.2)
  rwp_bind_le x y f g post := by
    intro s
    simpa [StateT.run_bind] using
      (MAlgRelOrdered.rwp_bind_le (m₁ := m₁) (m₂ := m₂) (l := l)
        (x := x) (y := y.run s)
        (f := f) (g := fun ys => (g ys.1).run ys.2)
        (post := fun c td => post c td.1 td.2))

/-- Two-sided `StateT` lift: both sides carry their own state.
The postcondition takes both output values and both final states. This named
definition fixes their order explicitly. -/
@[instance_reducible]
noncomputable def stateTBoth (σ₁ σ₂ : Type u) :
    MAlgRelOrdered (StateT σ₁ m₁) (StateT σ₂ m₂) (σ₁ → σ₂ → l) where
  rwp x y post := fun s₁ s₂ =>
    MAlgRelOrdered.rwp (x.run s₁) (y.run s₂)
      (fun p₁ p₂ => post p₁.1 p₂.1 p₁.2 p₂.2)
  rwp_pure a b post := by simp
  rwp_mono hpost := by
    intro s₁ s₂
    exact MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l)
      (fun p₁ p₂ => hpost p₁.1 p₂.1 p₁.2 p₂.2)
  rwp_bind_le x y f g post := by
    intro s₁ s₂
    simpa [StateT.run_bind] using
      (MAlgRelOrdered.rwp_bind_le (m₁ := m₁) (m₂ := m₂) (l := l)
        (x := x.run s₁) (y := y.run s₂)
        (f := fun p₁ => (f p₁.1).run p₁.2) (g := fun p₂ => (g p₂.1).run p₂.2)
        (post := fun p₁ p₂ => post p₁.1 p₂.1 p₁.2 p₂.2))

/-- Left `ReaderT` lift for heterogeneous relational algebras.

The environment is exposed in the carrier so the relational postcondition can depend
on the environment used to run the left computation. As with the `StateT` lifts, this is
named rather than globally registered to avoid inequivalent instance paths. -/
@[instance_reducible]
noncomputable def readerTLeft (ρ : Type u) :
    MAlgRelOrdered (ReaderT ρ m₁) m₂ (ρ → l) where
  rwp x y post := fun r =>
    MAlgRelOrdered.rwp (x.run r) y (fun a b => post a b r)
  rwp_pure a b post := by simp
  rwp_mono hpost := by
    intro r
    exact MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l)
      (fun a b => hpost a b r)
  rwp_bind_le x y f g post := by
    intro r
    simpa [ReaderT.run_bind] using
      (MAlgRelOrdered.rwp_bind_le (m₁ := m₁) (m₂ := m₂) (l := l)
        (x := x.run r) (y := y) (f := fun a => (f a).run r) (g := g)
        (post := fun c d => post c d r))

/-- Right `ReaderT` lift for heterogeneous relational algebras. See `readerTLeft` for
why transformer-side choices are explicit. -/
@[instance_reducible]
noncomputable def readerTRight (ρ : Type u) :
    MAlgRelOrdered m₁ (ReaderT ρ m₂) (ρ → l) where
  rwp x y post := fun r =>
    MAlgRelOrdered.rwp x (y.run r) (fun a b => post a b r)
  rwp_pure a b post := by simp
  rwp_mono hpost := by
    intro r
    exact MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l)
      (fun a b => hpost a b r)
  rwp_bind_le x y f g post := by
    intro r
    simpa [ReaderT.run_bind] using
      (MAlgRelOrdered.rwp_bind_le (m₁ := m₁) (m₂ := m₂) (l := l)
        (x := x) (y := y.run r) (f := f) (g := fun b => (g b).run r)
        (post := fun c d => post c d r))

/-- Two-sided `ReaderT` lift: each computation is run in its own environment, and the
postcondition can inspect both environments in left-to-right order. -/
@[instance_reducible]
noncomputable def readerTBoth (ρ₁ ρ₂ : Type u) :
    MAlgRelOrdered (ReaderT ρ₁ m₁) (ReaderT ρ₂ m₂) (ρ₁ → ρ₂ → l) where
  rwp x y post := fun r₁ r₂ =>
    MAlgRelOrdered.rwp (x.run r₁) (y.run r₂) (fun a b => post a b r₁ r₂)
  rwp_pure a b post := by simp
  rwp_mono hpost := by
    intro r₁ r₂
    exact MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l)
      (fun a b => hpost a b r₁ r₂)
  rwp_bind_le x y f g post := by
    intro r₁ r₂
    simpa [ReaderT.run_bind] using
      (MAlgRelOrdered.rwp_bind_le (m₁ := m₁) (m₂ := m₂) (l := l)
        (x := x.run r₁) (y := y.run r₂)
        (f := fun a => (f a).run r₁) (g := fun b => (g b).run r₂)
        (post := fun c d => post c d r₁ r₂))

end Instances

section FailureInstances

variable {m₁ : Type u → Type v₁} {m₂ : Type u → Type v₂} {l : Type u}
variable [Monad m₁] [Monad m₂] [LawfulMonad m₁] [LawfulMonad m₂] [Preorder l] [OrderBot l]
variable [MAlgRelOrdered m₁ m₂ l]

/-- Right `OptionT` lift (interpreting `none` as `⊥`). Explicit rather than
global to avoid left/right transformer diamonds. -/
@[instance_reducible]
noncomputable def optionTRight :
    MAlgRelOrdered m₁ (OptionT m₂) l where
  rwp x y post :=
    MAlgRelOrdered.rwp x y.run (fun a ob =>
      Lean.Order.pushOption (post a) (fun _ => ⊥) ob)
  rwp_pure a b post := by
    simp
  rwp_mono hpost :=
    MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l) (fun a ob => by
      cases ob with
      | none => exact le_rfl
      | some b => simpa using hpost a b)
  rwp_bind_le {α β γ δ} x y f g post := by
    let collapse : γ → Option δ → l := fun c od =>
      Lean.Order.pushOption (post c) (fun _ => ⊥) od
    let gRun : Option β → m₂ (Option δ) := fun ob =>
      Option.elim ob (pure none) (fun b => (g b).run)
    have hmono :
        MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) x y.run
          (fun a ob =>
            Lean.Order.pushOption
              (fun b => MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) (f a) (g b).run collapse)
              (fun _ => ⊥) ob)
        ≤
        MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) x y.run (fun a ob =>
          MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) (f a) (gRun ob) collapse) := by
      apply MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l)
      intro a ob
      cases ob with
      | none =>
          simp [gRun, collapse]
      | some b =>
          simp [gRun]
    exact le_trans hmono <|
      by
        simpa [OptionT.run_bind, Option.elimM, gRun, collapse] using
          (MAlgRelOrdered.rwp_bind_le (m₁ := m₁) (m₂ := m₂) (l := l)
            x y.run f gRun collapse)

/-- Left `OptionT` lift (interpreting `none` as `⊥`). Explicit rather than
global to avoid left/right transformer diamonds. -/
@[instance_reducible]
noncomputable def optionTLeft :
    MAlgRelOrdered (OptionT m₁) m₂ l where
  rwp x y post :=
    MAlgRelOrdered.rwp x.run y (fun oa b =>
      Lean.Order.pushOption (fun a => post a b) (fun _ => ⊥) oa)
  rwp_pure a b post := by
    simp
  rwp_mono hpost :=
    MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l) (fun oa b => by
      cases oa with
      | none => exact le_rfl
      | some a => simpa using hpost a b)
  rwp_bind_le {α β γ δ} x y f g post := by
    let collapse : Option γ → δ → l := fun oa b =>
      Lean.Order.pushOption (fun a => post a b) (fun _ => ⊥) oa
    let fRun : Option α → m₁ (Option γ) := fun oa =>
      Option.elim oa (pure none) (fun a => (f a).run)
    have hmono :
        MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) x.run y
          (fun oa b =>
            Lean.Order.pushOption
              (fun a => MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) (f a).run (g b) collapse)
              (fun _ => ⊥) oa)
        ≤
        MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) x.run y (fun oa b =>
          MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) (fRun oa) (g b) collapse) := by
      apply MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l)
      intro oa b
      cases oa with
      | none =>
          simp [fRun, collapse]
      | some a =>
          simp [fRun]
    have hmono' :
        MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) x.run y
          (fun oa b =>
            Lean.Order.pushOption
              (fun a => MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) (f a).run (g b) collapse)
              (fun _ => ⊥) oa)
        ≤
        MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) x.run y (fun oa b =>
          MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) (fRun oa) (g b) collapse) := by
      simpa [collapse] using hmono
    exact le_trans hmono' <|
      by
        simpa [OptionT.run_bind, Option.elimM, fRun, collapse] using
          (MAlgRelOrdered.rwp_bind_le (m₁ := m₁) (m₂ := m₂) (l := l)
            x.run y fRun g collapse)

/-- Right `ExceptT` lift (interpreting exceptions as `⊥`). Explicit rather
than global to avoid left/right transformer diamonds. -/
@[instance_reducible]
noncomputable def exceptTRight (ε : Type u) :
    MAlgRelOrdered m₁ (ExceptT ε m₂) l where
  rwp x y post :=
    MAlgRelOrdered.rwp x y.run (fun a eb =>
      Lean.Order.pushExcept (post a) (fun _ => ⊥) eb)
  rwp_pure a b post := by
    simp
  rwp_mono hpost :=
    MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l) (fun a eb => by
      cases eb with
      | error e => exact le_rfl
      | ok b => simpa using hpost a b)
  rwp_bind_le {α β γ δ} x y f g post := by
    let collapse : γ → Except ε δ → l := fun c ed =>
      Lean.Order.pushExcept (post c) (fun _ => ⊥) ed
    let gRun : Except ε β → m₂ (Except ε δ) := fun eb =>
      match eb with
      | Except.ok b => (g b).run
      | Except.error e => pure (Except.error e)
    have hmono :
        MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) x y.run
          (fun a eb =>
            Lean.Order.pushExcept
              (fun b => MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) (f a) (g b).run collapse)
              (fun _ => ⊥) eb)
        ≤
        MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) x y.run (fun a eb =>
          MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) (f a) (gRun eb) collapse) := by
      apply MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l)
      intro a eb
      cases eb with
      | error e =>
          simp [gRun, collapse]
      | ok b =>
          simp [gRun]
    exact le_trans hmono <|
      by
        convert MAlgRelOrdered.rwp_bind_le (m₁ := m₁) (m₂ := m₂) (l := l)
          x y.run f gRun collapse using 1
        rfl

/-- Left `ExceptT` lift (interpreting exceptions as `⊥`). Explicit rather
than global to avoid left/right transformer diamonds. -/
@[instance_reducible]
noncomputable def exceptTLeft (ε : Type u) :
    MAlgRelOrdered (ExceptT ε m₁) m₂ l where
  rwp x y post :=
    MAlgRelOrdered.rwp x.run y (fun ea b =>
      Lean.Order.pushExcept (fun a => post a b) (fun _ => ⊥) ea)
  rwp_pure a b post := by
    simp
  rwp_mono hpost :=
    MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l) (fun ea b => by
      cases ea with
      | error e => exact le_rfl
      | ok a => simpa using hpost a b)
  rwp_bind_le {α β γ δ} x y f g post := by
    let collapse : Except ε γ → δ → l := fun ec d =>
      Lean.Order.pushExcept (fun c => post c d) (fun _ => ⊥) ec
    let fRun : Except ε α → m₁ (Except ε γ) := fun ea =>
      match ea with
      | Except.ok a => (f a).run
      | Except.error e => pure (Except.error e)
    have hmono :
        MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) x.run y
          (fun ea b =>
            Lean.Order.pushExcept
              (fun a => MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) (f a).run (g b) collapse)
              (fun _ => ⊥) ea)
        ≤
        MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) x.run y (fun ea b =>
          MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) (l := l) (fRun ea) (g b) collapse) := by
      apply MAlgRelOrdered.rwp_mono (m₁ := m₁) (m₂ := m₂) (l := l)
      intro ea b
      cases ea with
      | error e =>
          simp [fRun, collapse]
      | ok a =>
          simp [fRun]
    exact le_trans hmono <|
      by
        convert MAlgRelOrdered.rwp_bind_le (m₁ := m₁) (m₂ := m₂) (l := l)
          x.run y fRun g collapse using 1
        rfl

end FailureInstances

/-! ## Strict bind subclass

Maillard et al.'s "simple framework" distinguishes *lax* relational
effect observations (the bind law is an inequality) from *strict* ones
(the bind law is an equality). The default `MAlgRelOrdered` class
records only the lax form via `rwp_bind_le`; the strict subclass
`StrictBind` adds the equality. Strictness holds when the underlying
relational specification monad is deterministic in both arguments
(Reader-, Writer-, plain-State-style without sampling), and is
preserved by every `StateT` lift in this file. Coupling-based
probabilistic carriers are intrinsically lax because the optimal
coupling for a composite computation can be more precise than the
sequential composition of optimal couplings.
-/

/-- A `MAlgRelOrdered` instance whose `rwp` bind law is an equality, not just an
inequality. This is the strict relational effect observation in the sense of
Maillard et al. (Def. 2 of *The Next 700 Relational Program Logics*). -/
class StrictBind (m₁ : Type u → Type v₁) (m₂ : Type u → Type v₂) (l : Type u)
    [Monad m₁] [Monad m₂] [Preorder l] [MAlgRelOrdered m₁ m₂ l] : Prop where
  /-- Strict bind law: relational WP of a sequenced computation equals the
  iterated relational WP. -/
  rwp_bind {α β γ δ : Type u} (x : m₁ α) (y : m₂ β) (f : α → m₁ γ) (g : β → m₂ δ)
      (post : γ → δ → l) :
    MAlgRelOrdered.rwp x y (fun a b => MAlgRelOrdered.rwp (f a) (g b) post) =
      MAlgRelOrdered.rwp (x >>= f) (y >>= g) post

namespace StrictBind

variable {m₁ : Type u → Type v₁} {m₂ : Type u → Type v₂} {l : Type u}
variable [Monad m₁] [Monad m₂] [Preorder l]
variable [MAlgRelOrdered m₁ m₂ l]
variable {α β γ δ : Type u}

/-- Strict version of `relWP_bind_le`: under `StrictBind` the bind law is an
equality, so the relational WP of a sequenced computation can be rewritten in
either direction. -/
@[simp]
theorem relWP_bind [StrictBind m₁ m₂ l]
    (x : m₁ α) (y : m₂ β) (f : α → m₁ γ) (g : β → m₂ δ) (post : γ → δ → l) :
    RelWP x y (fun a b => RelWP (f a) (g b) post) = RelWP (x >>= f) (y >>= g) post :=
  StrictBind.rwp_bind x y f g post

end StrictBind

section StrictBindInstances

variable {m₁ : Type u → Type v₁} {m₂ : Type u → Type v₂} {l : Type u}
variable [Monad m₁] [Monad m₂] [Preorder l]
variable [MAlgRelOrdered m₁ m₂ l]

/-! `StrictBind` is `Prop`-valued, so the witnesses below are theorems. Proof irrelevance
means a theorem installs as a `local instance` just as a definition would; install the
matching named algebra and its witness together at each verification boundary. -/

/-- Strictness lifts through the named left `StateT` algebra. -/
theorem strictBind_stateTLeft [StrictBind m₁ m₂ l] (σ : Type u) :
    letI := stateTLeft (m₁ := m₁) (m₂ := m₂) (l := l) σ
    StrictBind (StateT σ m₁) m₂ (σ → l) := by
  let := stateTLeft (m₁ := m₁) (m₂ := m₂) (l := l) σ
  refine { rwp_bind := ?_ }
  intro α β γ δ x y f g post
  funext s
  have h := StrictBind.rwp_bind (m₁ := m₁) (m₂ := m₂) (l := l)
    (x := x.run s) (y := y) (f := fun xs => (f xs.1).run xs.2) (g := g)
    (post := fun zs d => post zs.1 d zs.2)
  convert h using 1
  rfl

/-- Strictness lifts through the named right `StateT` algebra. -/
theorem strictBind_stateTRight [StrictBind m₁ m₂ l] (σ : Type u) :
    letI := stateTRight (m₁ := m₁) (m₂ := m₂) (l := l) σ
    StrictBind m₁ (StateT σ m₂) (σ → l) := by
  let := stateTRight (m₁ := m₁) (m₂ := m₂) (l := l) σ
  refine { rwp_bind := ?_ }
  intro α β γ δ x y f g post
  funext s
  have h := StrictBind.rwp_bind (m₁ := m₁) (m₂ := m₂) (l := l)
    (x := x) (y := y.run s) (f := f) (g := fun ys => (g ys.1).run ys.2)
    (post := fun c td => post c td.1 td.2)
  convert h using 1
  rfl

/-- Strictness lifts through the named two-sided `StateT` algebra. -/
theorem strictBind_stateTBoth [StrictBind m₁ m₂ l] (σ₁ σ₂ : Type u) :
    letI := stateTBoth (m₁ := m₁) (m₂ := m₂) (l := l) σ₁ σ₂
    StrictBind (StateT σ₁ m₁) (StateT σ₂ m₂) (σ₁ → σ₂ → l) := by
  let := stateTBoth (m₁ := m₁) (m₂ := m₂) (l := l) σ₁ σ₂
  refine { rwp_bind := ?_ }
  intro α β γ δ x y f g post
  funext s₁ s₂
  have h := StrictBind.rwp_bind (m₁ := m₁) (m₂ := m₂) (l := l)
    (x := x.run s₁) (y := y.run s₂)
    (f := fun p₁ => (f p₁.1).run p₁.2) (g := fun p₂ => (g p₂.1).run p₂.2)
    (post := fun p₁ p₂ => post p₁.1 p₂.1 p₁.2 p₂.2)
  convert h using 1
  rfl

/-- Strictness lifts through the named left `ReaderT` algebra. -/
theorem strictBind_readerTLeft [StrictBind m₁ m₂ l] (ρ : Type u) :
    letI := readerTLeft (m₁ := m₁) (m₂ := m₂) (l := l) ρ
    StrictBind (ReaderT ρ m₁) m₂ (ρ → l) := by
  let := readerTLeft (m₁ := m₁) (m₂ := m₂) (l := l) ρ
  refine { rwp_bind := ?_ }
  intro α β γ δ x y f g post
  funext r
  have h := StrictBind.rwp_bind (m₁ := m₁) (m₂ := m₂) (l := l)
    (x := x.run r) (y := y) (f := fun a => (f a).run r) (g := g)
    (post := fun c d => post c d r)
  convert h using 1
  rfl

/-- Strictness lifts through the named right `ReaderT` algebra. -/
theorem strictBind_readerTRight [StrictBind m₁ m₂ l] (ρ : Type u) :
    letI := readerTRight (m₁ := m₁) (m₂ := m₂) (l := l) ρ
    StrictBind m₁ (ReaderT ρ m₂) (ρ → l) := by
  let := readerTRight (m₁ := m₁) (m₂ := m₂) (l := l) ρ
  refine { rwp_bind := ?_ }
  intro α β γ δ x y f g post
  funext r
  have h := StrictBind.rwp_bind (m₁ := m₁) (m₂ := m₂) (l := l)
    (x := x) (y := y.run r) (f := f) (g := fun b => (g b).run r)
    (post := fun c d => post c d r)
  convert h using 1
  rfl

/-- Strictness lifts through the named two-sided `ReaderT` algebra. -/
theorem strictBind_readerTBoth [StrictBind m₁ m₂ l] (ρ₁ ρ₂ : Type u) :
    letI := readerTBoth (m₁ := m₁) (m₂ := m₂) (l := l) ρ₁ ρ₂
    StrictBind (ReaderT ρ₁ m₁) (ReaderT ρ₂ m₂) (ρ₁ → ρ₂ → l) := by
  let := readerTBoth (m₁ := m₁) (m₂ := m₂) (l := l) ρ₁ ρ₂
  refine { rwp_bind := ?_ }
  intro α β γ δ x y f g post
  funext r₁ r₂
  have h := StrictBind.rwp_bind (m₁ := m₁) (m₂ := m₂) (l := l)
    (x := x.run r₁) (y := y.run r₂)
    (f := fun a => (f a).run r₁) (g := fun b => (g b).run r₂)
    (post := fun c d => post c d r₁ r₂)
  convert h using 1
  rfl

end StrictBindInstances

/-! ## Anchored subclass

A relational logic is *anchored* to core weakest-precondition interpretations of its two sides
when relational reasoning collapses to unary reasoning whenever one of the two computations is a
`pure` value. The two coherence axioms

* `rwp_pure_left a y post = wp y (post a) ⊥`
* `rwp_pure_right x b post = wp x (fun a => post a b) ⊥`

freeze the relational `rwp` to the underlying unary `wp` at one of the two corners,
recovering Maillard et al.'s "two unary triples + a relational triple" pattern from
[*The Next 700 Relational Program Logics*, POPL 2020] without committing to the full
relative-monad machinery. They are precisely the ingredient missing from the lossy
exception lifts (see `exceptTLeft` / `exceptTRight` above), which collapse failure to
`⊥`. The relational combinator that tracks success and failure separately is
`rwpExc` below; anchoring collapses its `rwpExc_pure_*` and `rwpExc_throw_*` corners to the
unary `wp` of the other side's underlying run, whose `Except` result keeps both branches.

Anchoring is independent of `StrictBind`. A coupling-based probabilistic carrier is
anchored (Dirac couplings are unique) but is not strict, while a deterministic
specification monad is strict and anchored.
-/

open Std.WP

/-- A property of a `MAlgRelOrdered` algebra: it *anchors* the relational WP to core
weakest-precondition interpretations of the two sides at `pure`. The two axioms are the relational
analogues of a fact about couplings: the only coupling of the Dirac measure at `a` with a measure
`q` is the image of `q` under `(a, ·)`, and symmetrically on the right. Once one side is a Dirac,
the relational WP collapses to the unary WP of the other side, specialized at the Dirac point. -/
class Anchored (m₁ : Type u → Type v₁) (m₂ : Type u → Type v₂) (l : Type u)
    [Monad m₁] [Monad m₂] [CompleteLattice l]
    [WPMonad m₁ l EStack⟨⟩] [WPMonad m₂ l EStack⟨⟩] [MAlgRelOrdered m₁ m₂ l] : Prop where
  /-- Left anchoring: when the left computation is `pure a`, the relational WP equals
  the unary WP of the right computation evaluated at the postcondition specialized at
  `a`. -/
  rwp_pure_left {α β : Type u} (a : α) (y : m₂ β) (post : α → β → l) :
    MAlgRelOrdered.rwp (pure a : m₁ α) y post = wp y (post a) Lean.Order.bot
  /-- Right anchoring: when the right computation is `pure b`, the relational WP equals
  the unary WP of the left computation evaluated at the postcondition specialized at
  `b`. -/
  rwp_pure_right {α β : Type u} (x : m₁ α) (b : β) (post : α → β → l) :
    MAlgRelOrdered.rwp x (pure b : m₂ β) post = wp x (fun a => post a b) Lean.Order.bot

namespace Anchored

variable {m₁ : Type u → Type v₁} {m₂ : Type u → Type v₂} {l : Type u}
variable [Monad m₁] [Monad m₂] [CompleteLattice l]
variable [WPMonad m₁ l EStack⟨⟩] [WPMonad m₂ l EStack⟨⟩] [MAlgRelOrdered m₁ m₂ l]
variable {α β : Type u}

/-- `RelWP`-flavoured restatement of the left anchoring axiom. -/
theorem relWP_pure_left [Anchored m₁ m₂ l] (a : α) (y : m₂ β) (post : α → β → l) :
    RelWP (pure a : m₁ α) y post = wp y (post a) Lean.Order.bot :=
  Anchored.rwp_pure_left a y post

/-- `RelWP`-flavoured restatement of the right anchoring axiom. -/
theorem relWP_pure_right [Anchored m₁ m₂ l] (x : m₁ α) (b : β) (post : α → β → l) :
    RelWP x (pure b : m₂ β) post = wp x (fun a => post a b) Lean.Order.bot :=
  Anchored.rwp_pure_right x b post

end Anchored

/-! ## Relational exception WP

`rwpExc` is the relational weakest precondition of two `ExceptT` programs. It evaluates them
against a postcondition indexed by *both* result branches, so all four success/failure
combinations are tracked separately, rather than collapsing failure to `⊥` the way the
`exceptTLeft` / `exceptTRight` lifts above do.

It is derived: it uses only the *base* relational algebra
`MAlgRelOrdered m₁ m₂ l` on the underlying monads, never a lifted one. Under `Anchored`
it collapses to the unary `wp` of the other side's underlying run whenever one side has a pure
underlying result, either a success or an immediate failure. The anchoring axioms exist to make
this collapse available.
-/

section Exc

variable {m₁ : Type u → Type v₁} {m₂ : Type u → Type v₂} {l : Type u}
variable [Monad m₁] [Monad m₂] [Preorder l] [MAlgRelOrdered m₁ m₂ l]
variable {α β γ δ ε₁ ε₂ : Type u}

/-- Relational weakest precondition for a pair of `ExceptT` computations, tracking the
success and failure branches of both sides separately. -/
def rwpExc (x : ExceptT ε₁ m₁ α) (y : ExceptT ε₂ m₂ β)
    (post : Except ε₁ α → Except ε₂ β → l) : l :=
  MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) x.run y.run post

/-- `rwpExc` is the base relational weakest precondition of the two underlying runs. -/
theorem rwpExc_def (x : ExceptT ε₁ m₁ α) (y : ExceptT ε₂ m₂ β)
    (post : Except ε₁ α → Except ε₂ β → l) :
    rwpExc x y post = MAlgRelOrdered.rwp (m₁ := m₁) (m₂ := m₂) x.run y.run post :=
  rfl

/-- Both sides succeed. -/
@[simp] theorem rwpExc_pure_pure (a : α) (b : β)
    (post : Except ε₁ α → Except ε₂ β → l) :
    rwpExc (pure a : ExceptT ε₁ m₁ α) (pure b : ExceptT ε₂ m₂ β) post =
      post (Except.ok a) (Except.ok b) :=
  MAlgRelOrdered.rwp_pure _ _ _

/-- The left side throws while the right succeeds: the failure branch is *recorded*,
not collapsed. -/
@[simp] theorem rwpExc_throw_pure (e : ε₁) (b : β)
    (post : Except ε₁ α → Except ε₂ β → l) :
    rwpExc (ExceptT.mk (pure (Except.error e)) : ExceptT ε₁ m₁ α)
      (pure b : ExceptT ε₂ m₂ β) post = post (Except.error e) (Except.ok b) :=
  MAlgRelOrdered.rwp_pure _ _ _

/-- The right side throws while the left succeeds. -/
@[simp] theorem rwpExc_pure_throw (a : α) (e : ε₂)
    (post : Except ε₁ α → Except ε₂ β → l) :
    rwpExc (pure a : ExceptT ε₁ m₁ α)
      (ExceptT.mk (pure (Except.error e)) : ExceptT ε₂ m₂ β) post =
      post (Except.ok a) (Except.error e) :=
  MAlgRelOrdered.rwp_pure _ _ _

/-- Both sides throw. -/
@[simp] theorem rwpExc_throw_throw (e₁ : ε₁) (e₂ : ε₂)
    (post : Except ε₁ α → Except ε₂ β → l) :
    rwpExc (ExceptT.mk (pure (Except.error e₁)) : ExceptT ε₁ m₁ α)
      (ExceptT.mk (pure (Except.error e₂)) : ExceptT ε₂ m₂ β) post =
      post (Except.error e₁) (Except.error e₂) :=
  MAlgRelOrdered.rwp_pure _ _ _

/-- Monotonicity in the four-branch postcondition. -/
theorem rwpExc_mono {x : ExceptT ε₁ m₁ α} {y : ExceptT ε₂ m₂ β}
    {post post' : Except ε₁ α → Except ε₂ β → l}
    (hpost : ∀ ea eb, post ea eb ≤ post' ea eb) :
    rwpExc x y post ≤ rwpExc x y post' :=
  MAlgRelOrdered.rwp_mono hpost

/-- Sequential composition for `ExceptT`, inherited from `rwp_bind_le`. The two
continuations run only on successful results; an error on either side is propagated
unchanged, exactly as it is by `ExceptT.bind`. -/
theorem rwpExc_bind_le (x : ExceptT ε₁ m₁ α) (y : ExceptT ε₂ m₂ β)
    (f : α → ExceptT ε₁ m₁ γ) (g : β → ExceptT ε₂ m₂ δ)
    (post : Except ε₁ γ → Except ε₂ δ → l) :
    rwpExc x y (fun ea eb =>
        rwpExc (ExceptT.mk (ExceptT.bindCont f ea))
          (ExceptT.mk (ExceptT.bindCont g eb)) post) ≤
      rwpExc (x >>= f) (y >>= g) post :=
  MAlgRelOrdered.rwp_bind_le _ _ _ _ _

end Exc

section AnchoredExc

variable {m₁ : Type u → Type v₁} {m₂ : Type u → Type v₂} {l : Type u}
variable [Monad m₁] [Monad m₂] [CompleteLattice l] [MAlgRelOrdered m₁ m₂ l]
variable [WPMonad m₁ l EStack⟨⟩] [WPMonad m₂ l EStack⟨⟩] [Anchored m₁ m₂ l]
variable {α β ε₁ ε₂ : Type u}

/-- Anchoring collapses `rwpExc` to the unary `wp` of the right side's run when the left side
succeeds purely. This is the "two unary triples plus a relational triple" pattern: once one side
is a Dirac, relational reasoning about exceptions becomes unary reasoning about them. -/
@[simp] theorem rwpExc_pure_left (a : α) (y : ExceptT ε₂ m₂ β)
    (post : Except ε₁ α → Except ε₂ β → l) :
    rwpExc (pure a : ExceptT ε₁ m₁ α) y post =
      wp y.run (post (Except.ok a)) Lean.Order.bot := by
  rw [rwpExc_def, ExceptT.run_pure, Anchored.rwp_pure_left]

/-- Anchoring on the right, symmetrically. -/
@[simp] theorem rwpExc_pure_right (x : ExceptT ε₁ m₁ α) (b : β)
    (post : Except ε₁ α → Except ε₂ β → l) :
    rwpExc x (pure b : ExceptT ε₂ m₂ β) post =
      wp x.run (fun ea => post ea (Except.ok b)) Lean.Order.bot := by
  rw [rwpExc_def, ExceptT.run_pure, Anchored.rwp_pure_right]

/-- Anchoring also collapses `rwpExc` when the left side throws immediately. -/
@[simp] theorem rwpExc_throw_left (e : ε₁) (y : ExceptT ε₂ m₂ β)
    (post : Except ε₁ α → Except ε₂ β → l) :
    rwpExc (ExceptT.mk (pure (Except.error e)) : ExceptT ε₁ m₁ α) y post =
      wp y.run (post (Except.error e)) Lean.Order.bot := by
  change MAlgRelOrdered.rwp (pure (Except.error e) : m₁ (Except ε₁ α)) y.run post = _
  rw [Anchored.rwp_pure_left]

/-- Anchoring also collapses `rwpExc` when the right side throws immediately. -/
@[simp] theorem rwpExc_throw_right (x : ExceptT ε₁ m₁ α) (e : ε₂)
    (post : Except ε₁ α → Except ε₂ β → l) :
    rwpExc x (ExceptT.mk (pure (Except.error e)) : ExceptT ε₂ m₂ β) post =
      wp x.run (fun ea => post ea (Except.error e)) Lean.Order.bot := by
  change MAlgRelOrdered.rwp x.run (pure (Except.error e) : m₂ (Except ε₂ β)) post = _
  rw [Anchored.rwp_pure_right]

end AnchoredExc

end MAlgRelOrdered
