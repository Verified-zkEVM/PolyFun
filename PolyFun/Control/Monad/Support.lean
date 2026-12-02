/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Mathlib.Data.Set.Functor
public import Mathlib.Control.Monad.Writer

/-!
# Monadic support and exact composition

The support of a computation `x : m α` is the set of values it can return. Lean core's
`MonadAttach` already provides the underlying notion: a predicate `MonadAttach.CanReturn x a`,
meaning that `a` is a possible return value of `x`, together with `attach`, which decorates a
computation's results with proofs of that predicate. `LawfulMonadAttach` pins `CanReturn` down
as *the* strongest postcondition. This file adds a `Set`-valued view of `CanReturn`, optional
introduction laws that make support compute along `pure` and `bind`, and three qualitative
judgments about the outputs of a computation. Safety arguments use these judgments to state that
every possible output is good, and reachability arguments to state that some possible output is.

Related files: `PolyFun/Control/Monad/Support/Instances.lean` gives the instances (`Except`,
`SetM`, the transformers) and transport along monad lifts.
`PolyFun/Control/Monad/Support/Indexed.lean` gives the per-run support of `StateT` and `ReaderT`.
`PolyFun/Control/Monad/Support/Structural.lean` covers branching and the applicative operators
`<*` and `*>`. `PolyFun/Control/Monad/Support/Loops.lean` and
`PolyFun/Control/Monad/Support/IdLoops.lean` give loop rules, and
`PolyFun/Control/Monad/Support/Charged.lean` gives charged monadic folds.
`PolyFun/Control/Monad/Support/WP.lean` gives the judgments as core `WPMonad` interpretations.

## Main definitions

- `ExactMonadAttach`: introduction rules for `CanReturn` at `pure` and `bind`. Together with
  core's elimination rules they give exact support equations.
- `MonadAttach.support`: the `Set`-valued view of `CanReturn`. Membership `a ∈ support x` is
  `CanReturn x a` by `Iff.rfl`.
- `MonadAttach.AllOutputs`, `MonadAttach.SomeOutput`, `MonadAttach.NoOutput`: every, some, or no
  possible output satisfies a predicate. The scoped notations are `x ⊨ₐ p`, `x ⊨ₛ p` and
  `x ⊭ p`.

## Main statements

- `MonadAttach.support_pure`, `MonadAttach.support_bind`, `MonadAttach.support_map`: under
  `ExactMonadAttach`, the support of `pure b` is `{b}`, the support of a bind is the union of the
  continuations' supports over the prefix's support, and the support of a map is an image.
- `MonadAttach.canReturn_bind_iff`: under `ExactMonadAttach`, `x >>= f` can return `b` exactly
  when `x` can return some `a` from which `f a` can return `b`.
- `MonadAttach.allOutputs_bind`, `MonadAttach.someOutput_bind`: the judgments of a bind, in terms
  of the judgments of the continuations on the prefix's support.

## Implementation notes

`ExactMonadAttach` is a proof-only extension of `LawfulMonadAttach` over the existing
attachment data. Its laws are properties of the monad, not a choice of a more precise return
predicate. For example, the constant monad `fun _ => PUnit` forgets every result and has
canonical empty support, even for `pure`. It is lawful but does not satisfy the extra laws.
Strong lawfulness already identifies the return predicate, while weak lawfulness alone permits
coarse predicates such as `MonadAttach.trivial`. Universal safety reasoning needs only the
strong core laws. Exact composition is needed for the support equations and for introducing
existential reachability through a bind.

The judgments are also core weakest-precondition interpretations at the `Prop` carrier
(`MonadAttach.toWPMonadDemonic` and `MonadAttach.toWPMonadAngelic`, defined in
`PolyFun/Control/Monad/Support/WP.lean`), exact over an `ExactMonadAttach`. Both are named
constructions rather than global instances: a support reading is one interpretation among
several on the same monad.

Support is a *value*-level notion: `CanReturn` does not retain the initial state or state
changes. `StateT σ m` and `ReaderT ρ m` have `MonadAttach` instances, which quantify
existentially over the initial state or environment. Those supports are canonical, and the
elimination theory applies to them. They do not admit a general `ExactMonadAttach` instance, because
flattened premises may choose unrelated indices on the two sides of a `bind`. For `StateT` this
can let the continuation observe a state the prefix did not produce. For `ReaderT` the premises
can use different environments. For a fixed initial state or environment, use
`MonadAttach.StateT.supportFrom` or `MonadAttach.ReaderT.supportAt`. The lemmas
`MonadAttach.mem_support_stateT_iff` and `MonadAttach.mem_support_readerT_iff` describe ordinary
support by quantifying over the initial index. Supports relative to an oracle or a state belong
at the specification layer (`PolyFun/PFunctor/Free/WP.lean`), which indexes the notion by a
per-operation answer assignment.

A second limitation comes from `MonadAttach`: an instance must supply `attach`. Informative
computable attachment is not generally available for continuation-passing encodings. Core
therefore uses trivial, weakly lawful attachment for `StateCpsT` and `ExceptCpsT`. Those
instances do not supply the strong laws required here.
-/

@[expose] public section

universe u v w

/-- Exact pure and bind composition for the existing lawful attachment predicate.

The two introduction rules complement core's elimination rules to give support equations.
This class carries proofs only: `LawfulMonadAttach` already fixes the return predicate,
while these additional laws need not hold for every lawful monad. -/
class ExactMonadAttach (m : Type u → Type v) [Monad m] [MonadAttach m]
    extends LawfulMonadAttach m where
  /-- A pure computation can return its own value. -/
  canReturn_pure {α : Type u} (a : α) : MonadAttach.CanReturn (pure a : m α) a
  /-- Possible outputs compose along `bind`. -/
  canReturn_bind {α β : Type u} {x : m α} {f : α → m β} {a : α} {b : β} :
    MonadAttach.CanReturn x a → MonadAttach.CanReturn (f a) b →
      MonadAttach.CanReturn (x >>= f) b

namespace MonadAttach

variable {m : Type u → Type v} {α β : Type u}

/-- The set of values satisfying `CanReturn x`. Any `MonadAttach` supplies this predicate.
For a lawful monad with `ExactMonadAttach`, `support_pure`, `support_bind` and `support_map`
compute the support from the structure of the computation. -/
def support [MonadAttach m] (x : m α) : Set α :=
  {a | CanReturn x a}

/-- Membership in `support` is `CanReturn`, definitionally.

Stated as a simp lemma because `Set.ofPred` and `Set.Mem` are `implicit_reducible`: `rfl`
and `exact` see through them, but `simp`'s reducible-transparency discharge does not. -/
@[simp, grind =]
theorem mem_support [MonadAttach m] {x : m α} {a : α} :
    a ∈ support x ↔ CanReturn x a :=
  Iff.rfl

/-! ### Automation contract

For a membership goal, `simp` rewrites `a ∈ support x` to `CanReturn x a` using
`mem_support`. Under the exact composition laws, `canReturn_pure_iff`, `canReturn_bind_iff`
and `canReturn_map_iff` then describe which values can be returned. All four lemmas are also
registered with `grind`. For a set equality, `simp` uses `support_pure`, `support_bind` and
`support_map` to express the support as a singleton, a union or an image.

Use `rw [support_eq_empty_iff]` or `rw [support_nonempty_iff]` to expose the quantifier
over possible returns. The output judgments also have explicit quantifier lemmas, such as
`allOutputs_iff_forall_support`. Keeping these expansions opt-in lets structural rules
act on the judgments and avoids introducing quantified witnesses during proof search.
For example, `grind [allOutputs_iff_forall_support]` uses a hypothesis about every member
of the support to prove an `AllOutputs` goal.

### Emptiness and branching

These need no exactness: they are about the shape of the `Set`, not about how the
monad's operations act on it. -/

theorem support_eq_empty_iff [MonadAttach m] {x : m α} :
    support x = ∅ ↔ ∀ a, ¬ CanReturn x a := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact Iff.rfl

theorem support_nonempty_iff [MonadAttach m] {x : m α} :
    (support x).Nonempty ↔ ∃ a, CanReturn x a :=
  Iff.rfl

theorem not_mem_support_iff [MonadAttach m] {x : m α} {a : α} :
    a ∉ support x ↔ ¬ CanReturn x a :=
  Iff.rfl

/-- Continuations agreeing on possible returns produce the same computation. -/
theorem bind_congr_of_canReturn [Monad m] [LawfulMonad m] [MonadAttach m]
    [WeaklyLawfulMonadAttach m] (x : m α) {f g : α → m β}
    (h : ∀ a, CanReturn x a → f a = g a) : x >>= f = x >>= g := by
  rw [← WeaklyLawfulMonadAttach.attach_bind_val (x := x) (f := f),
    ← WeaklyLawfulMonadAttach.attach_bind_val (x := x) (f := g)]
  exact bind_congr fun a ↦ h a.1 a.2

/-- Continuations agreeing on the support produce the same computation. -/
theorem bind_congr_of_forall_mem_support [Monad m] [LawfulMonad m] [MonadAttach m]
    [WeaklyLawfulMonadAttach m] (x : m α) {f g : α → m β}
    (h : ∀ a ∈ support x, f a = g a) : x >>= f = x >>= g :=
  bind_congr_of_canReturn x h

@[simp]
theorem support_ite [MonadAttach m] (c : Prop) [Decidable c] (x y : m α) :
    support (if c then x else y) = if c then support x else support y := by
  split <;> rfl

@[simp]
theorem support_dite [MonadAttach m] (c : Prop) [Decidable c] (x : c → m α) (y : ¬ c → m α) :
    support (if h : c then x h else y h) = if h : c then support (x h) else support (y h) := by
  split <;> rfl

section Laws

variable [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]

/-- Under exact composition, the support of `pure b` is `{b}`. -/
@[simp]
theorem support_pure (b : α) : support (pure b : m α) = {b} := by
  ext c
  refine ⟨fun h => (LawfulMonadAttach.eq_of_canReturn_pure h).symm, fun h => ?_⟩
  rw [Set.mem_singleton_iff] at h
  subst h
  exact ExactMonadAttach.canReturn_pure c

/-- Under exact composition, the support of `x >>= f` is the union of the supports of `f a` over
the possible outputs `a` of `x`. -/
@[simp]
theorem support_bind (x : m α) (f : α → m β) :
    support (x >>= f) = ⋃ a ∈ support x, support (f a) := by
  ext b
  simp only [Set.mem_iUnion]
  refine ⟨fun h => ?_, fun ⟨a, ha, hb⟩ => ExactMonadAttach.canReturn_bind ha hb⟩
  obtain ⟨a, ha, hb⟩ := LawfulMonadAttach.canReturn_bind_imp' h
  exact ⟨a, ha, hb⟩

theorem mem_support_pure {a b : α} : a ∈ support (pure b : m α) ↔ a = b := by
  simp

/-! #### The structural laws on `CanReturn`

Core's elimination rules explain where a returned value came from. For example, a return from
`x >>= f` must come from `f a` for some possible return `a` of `x`. The introduction laws of
`ExactMonadAttach` give the converse for `pure` and `bind`. Writing `map` as a bind with a pure
continuation gives the introduction direction for `map` as well. -/

/-- Under exact composition, `pure b` can return exactly `b`. -/
@[simp, grind =]
theorem canReturn_pure_iff {a b : α} : CanReturn (pure b : m α) a ↔ a = b :=
  ⟨fun h => (LawfulMonadAttach.eq_of_canReturn_pure h).symm,
    fun h => by subst h; exact ExactMonadAttach.canReturn_pure _⟩

/-- Under exact composition, `x >>= f` can return `b` exactly when `x` can return some `a` from
which `f a` can return `b`. -/
@[simp, grind =]
theorem canReturn_bind_iff {x : m α} {f : α → m β} {b : β} :
    CanReturn (x >>= f) b ↔ ∃ a, CanReturn x a ∧ CanReturn (f a) b :=
  ⟨LawfulMonadAttach.canReturn_bind_imp',
    fun ⟨_, ha, hb⟩ => ExactMonadAttach.canReturn_bind ha hb⟩

/-- Under exact composition, `g <$> x` can return `b` exactly when `x` can return some `a` with
`g a = b`. -/
@[simp, grind =]
theorem canReturn_map_iff {g : α → β} {x : m α} {b : β} :
    CanReturn (g <$> x) b ↔ ∃ a, CanReturn x a ∧ g a = b :=
  ⟨LawfulMonadAttach.canReturn_map_imp',
    fun ⟨a, ha, hab⟩ => hab ▸ by
      rw [← bind_pure_comp]
      exact ExactMonadAttach.canReturn_bind ha (ExactMonadAttach.canReturn_pure _)⟩

theorem mem_support_bind {x : m α} {f : α → m β} {b : β} :
    b ∈ support (x >>= f) ↔ ∃ a ∈ support x, b ∈ support (f a) := by
  simp

/-- Under exact composition, the support of `g <$> x` is the image of the support of `x`. -/
@[simp]
theorem support_map (g : α → β) (x : m α) : support (g <$> x) = g '' support x := by
  grind

/-- Under exact composition, the support of `f <*> x` is the union, over the possible functions
`g` of `f`, of the images of the support of `x` under `g`. -/
@[simp]
theorem support_seq (f : m (α → β)) (x : m α) :
    support (f <*> x) = ⋃ g ∈ support f, g '' support x := by
  rw [seq_eq_bind_map, support_bind]
  simp only [support_map]


end Laws

/-! ## Always / some / never output judgments -/

/-- The "always" judgment: every possible output of `x` satisfies `p`.

It is stated over `CanReturn` rather than as a bounded quantifier over `support`, because the
judgment does not need to expose a `Set` in its interface. The same shape is then easy to index
when a flattened set of values is too coarse, as for `StateT`, where the indexed carrier is the
set of reachable value and final-state pairs. The two unindexed forms are definitionally
interchangeable: `allOutputs_iff_forall_support` and `allOutputs_iff_forall_canReturn` are both
`Iff.rfl`. -/
def AllOutputs [MonadAttach m] (p : α → Prop) (x : m α) : Prop :=
  ∀ a, CanReturn x a → p a

/-- Some possible output of `x` satisfies `p`. The angelic half of the pair; see
`AllOutputs` for why it is stated over `CanReturn`. -/
def SomeOutput [MonadAttach m] (p : α → Prop) (x : m α) : Prop :=
  ∃ a, CanReturn x a ∧ p a

/-- The "never" judgment: no possible output of `x` satisfies `p`. -/
def NoOutput [MonadAttach m] (p : α → Prop) (x : m α) : Prop :=
  AllOutputs (fun a => ¬ p a) x

@[inherit_doc AllOutputs]
scoped notation:50 x:51 " ⊨ₐ " p:51 => MonadAttach.AllOutputs p x

@[inherit_doc SomeOutput]
scoped notation:50 x:51 " ⊨ₛ " p:51 => MonadAttach.SomeOutput p x

@[inherit_doc NoOutput]
scoped notation:50 x:51 " ⊭ " p:51 => MonadAttach.NoOutput p x

section Judgments

variable [MonadAttach m]

theorem allOutputs_iff_forall_support (p : α → Prop) (x : m α) :
    AllOutputs p x ↔ ∀ a ∈ support x, p a :=
  Iff.rfl

theorem someOutput_iff_exists_support (p : α → Prop) (x : m α) :
    SomeOutput p x ↔ ∃ a ∈ support x, p a :=
  Iff.rfl

theorem noOutput_iff_forall_support (p : α → Prop) (x : m α) :
    NoOutput p x ↔ ∀ a ∈ support x, ¬ p a :=
  Iff.rfl

theorem allOutputs_iff_forall_canReturn (p : α → Prop) (x : m α) :
    AllOutputs p x ↔ ∀ a, CanReturn x a → p a :=
  Iff.rfl

/-- The support of `x` consists of the values `a` for which `x` can return an output equal to
`a`. This recovers the set of possible outputs from angelic postconditions alone.
`StateT.supportFrom_eq_setOf_someOutputFrom` in `PolyFun.Control.Monad.Support.Indexed` uses
the same construction to recover reachable (value, final state) pairs at a fixed initial state. -/
theorem support_eq_setOf_someOutput (x : m α) :
    support x = {a | SomeOutput (· = a) x} :=
  Set.ext fun a => ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨_, hb, hba⟩ => hba ▸ hb⟩

/-- The angelic judgment at an equality predicate is membership in the support. The
pointwise form of `support_eq_setOf_someOutput`. -/
theorem someOutput_eq_iff_mem_support (x : m α) (a : α) :
    SomeOutput (· = a) x ↔ a ∈ support x :=
  ⟨fun ⟨_, hb, hba⟩ => hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩

theorem not_someOutput_iff_noOutput (p : α → Prop) (x : m α) :
    ¬ SomeOutput p x ↔ NoOutput p x := by
  simp [SomeOutput, NoOutput, AllOutputs]

theorem allOutputs_and (p q : α → Prop) (x : m α) :
    AllOutputs (fun a => p a ∧ q a) x ↔ AllOutputs p x ∧ AllOutputs q x :=
  ⟨fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩,
    fun ⟨hp, hq⟩ a ha => ⟨hp a ha, hq a ha⟩⟩

theorem allOutputs_mono {p q : α → Prop} (h : ∀ a, p a → q a) {x : m α}
    (hx : AllOutputs p x) : AllOutputs q x :=
  fun a ha => h a (hx a ha)

theorem someOutput_mono {p q : α → Prop} (h : ∀ a, p a → q a) {x : m α}
    (hx : SomeOutput p x) : SomeOutput q x :=
  hx.imp fun a ⟨ha, hpa⟩ => ⟨ha, h a hpa⟩

theorem noOutput_mono {p q : α → Prop} (h : ∀ a, q a → p a) {x : m α}
    (hx : NoOutput p x) : NoOutput q x :=
  fun a ha hqa => hx a ha (h a hqa)

/-! #### Negation

A counterexample to an all-outputs assertion is a possible output violating its predicate.
Classically, `not_allOutputs_iff` and `not_noOutput_iff` express these negated universal
assertions as existential judgments. -/

theorem not_allOutputs_iff (p : α → Prop) (x : m α) :
    ¬ AllOutputs p x ↔ SomeOutput (fun a => ¬ p a) x := by
  simp only [AllOutputs, SomeOutput, not_forall]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, by simpa using ha⟩, fun ⟨a, ha, hna⟩ => ⟨a, by simp [ha, hna]⟩⟩

theorem not_noOutput_iff (p : α → Prop) (x : m α) :
    ¬ NoOutput p x ↔ SomeOutput p x := by
  rw [NoOutput, not_allOutputs_iff]
  exact ⟨fun h => h.imp fun _ ⟨ha, hp⟩ => ⟨ha, not_not.mp hp⟩,
    fun h => h.imp fun _ ⟨ha, hp⟩ => ⟨ha, not_not.mpr hp⟩⟩

theorem someOutput_iff_not_noOutput (p : α → Prop) (x : m α) :
    SomeOutput p x ↔ ¬ NoOutput p x :=
  (not_noOutput_iff p x).symm

theorem noOutput_iff_allOutputs_not (p : α → Prop) (x : m α) :
    NoOutput p x ↔ AllOutputs (fun a => ¬ p a) x :=
  Iff.rfl

/-! #### Disjunction, conjunction, and monotonicity in the computation

`AllOutputs` distributes over conjunction and `SomeOutput` over disjunction. Two existential
assertions can have different witnesses. Likewise, every output can satisfy a disjunction
even when neither disjunct holds for every output. -/

theorem someOutput_or (p q : α → Prop) (x : m α) :
    SomeOutput (fun a => p a ∨ q a) x ↔ SomeOutput p x ∨ SomeOutput q x := by
  constructor
  · rintro ⟨a, ha, hp | hq⟩
    · exact Or.inl ⟨a, ha, hp⟩
    · exact Or.inr ⟨a, ha, hq⟩
  · rintro (⟨a, ha, hp⟩ | ⟨a, ha, hq⟩)
    · exact ⟨a, ha, Or.inl hp⟩
    · exact ⟨a, ha, Or.inr hq⟩

theorem allOutputs_or_of_left {p q : α → Prop} {x : m α} (h : AllOutputs p x) :
    AllOutputs (fun a => p a ∨ q a) x :=
  fun a ha => Or.inl (h a ha)

theorem someOutput_and_left {p q : α → Prop} {x : m α}
    (h : SomeOutput (fun a => p a ∧ q a) x) : SomeOutput p x :=
  h.imp fun _ ⟨ha, hpq⟩ => ⟨ha, hpq.1⟩

/-- Monotonicity in the *computation*, not the predicate: a demonic obligation
transfers to anything with a smaller support. `allOutputs_mono` varies only the
predicate. -/
theorem allOutputs_of_support_subset {p : α → Prop} {x y : m α}
    (hsub : support x ⊆ support y) (h : AllOutputs p y) : AllOutputs p x :=
  fun a ha => h a (hsub ha)

theorem someOutput_of_support_subset {p : α → Prop} {x y : m α}
    (hsub : support x ⊆ support y) (h : SomeOutput p x) : SomeOutput p y :=
  h.imp fun _ ⟨ha, hp⟩ => ⟨hsub ha, hp⟩

@[simp]
theorem allOutputs_true (x : m α) : AllOutputs (fun _ => True) x :=
  fun _ _ => trivial

@[simp]
theorem someOutput_false_iff (x : m α) : SomeOutput (fun _ => False) x ↔ False := by
  simp [SomeOutput]

theorem allOutputs_congr {p q : α → Prop} (h : ∀ a, p a ↔ q a) (x : m α) :
    AllOutputs p x ↔ AllOutputs q x :=
  ⟨allOutputs_mono fun a => (h a).mp, allOutputs_mono fun a => (h a).mpr⟩

theorem someOutput_congr {p q : α → Prop} (h : ∀ a, p a ↔ q a) (x : m α) :
    SomeOutput p x ↔ SomeOutput q x :=
  ⟨someOutput_mono fun a => (h a).mp, someOutput_mono fun a => (h a).mpr⟩

end Judgments

section JudgmentLaws

variable [Monad m] [LawfulMonad m] [MonadAttach m] [ExactMonadAttach m]

/-- Under exact composition, every output of `pure a` satisfies `p` exactly when `p a` holds. -/
@[simp]
theorem allOutputs_pure (p : α → Prop) (a : α) :
    AllOutputs p (pure a : m α) ↔ p a := by
  simp [AllOutputs]

/-- Under exact composition, every output of `x >>= f` satisfies `p` exactly when, for every
possible output `a` of `x`, every output of `f a` satisfies `p`. -/
@[simp]
theorem allOutputs_bind (p : β → Prop) (x : m α) (f : α → m β) :
    AllOutputs p (x >>= f) ↔ ∀ a ∈ support x, AllOutputs p (f a) := by
  constructor
  · intro h a ha b hb
    exact h b (mem_support_bind.mpr ⟨a, ha, hb⟩)
  · intro h b hb
    obtain ⟨a, ha, hb⟩ := mem_support_bind.mp hb
    exact h a ha b hb

/-- Mapping the returned value pulls an output assertion back along that map. -/
@[simp]
theorem allOutputs_map (p : β → Prop) (f : α → β) (x : m α) :
    AllOutputs p (f <$> x) ↔ AllOutputs (p ∘ f) x := by
  change (∀ a ∈ support (f <$> x), p a) ↔ ∀ a ∈ support x, p (f a)
  simp only [support_map, Set.forall_mem_image]

/-- Under exact composition, some output of `pure a` satisfies `p` exactly when `p a` holds. -/
@[simp]
theorem someOutput_pure (p : α → Prop) (a : α) :
    SomeOutput p (pure a : m α) ↔ p a := by
  simp [SomeOutput]

/-- Under exact composition, some output of `x >>= f` satisfies `p` exactly when some possible
output `a` of `x` has a continuation `f a` with some output satisfying `p`. -/
@[simp]
theorem someOutput_bind (p : β → Prop) (x : m α) (f : α → m β) :
    SomeOutput p (x >>= f) ↔ ∃ a ∈ support x, SomeOutput p (f a) := by
  constructor
  · rintro ⟨b, hb, hp⟩
    obtain ⟨a, ha, hb⟩ := mem_support_bind.mp hb
    exact ⟨a, ha, b, hb, hp⟩
  · rintro ⟨a, ha, b, hb, hp⟩
    exact ⟨b, mem_support_bind.mpr ⟨a, ha, hb⟩, hp⟩

/-- Under exact composition, no output of `pure a` satisfies `p` exactly when `p a` fails. -/
@[simp]
theorem noOutput_pure (p : α → Prop) (a : α) :
    NoOutput p (pure a : m α) ↔ ¬ p a := by
  simp [NoOutput]

/-- Under exact composition, no output of `x >>= f` satisfies `p` exactly when, for every possible
output `a` of `x`, no output of `f a` satisfies `p`. -/
@[simp]
theorem noOutput_bind (p : β → Prop) (x : m α) (f : α → m β) :
    NoOutput p (x >>= f) ↔ ∀ a ∈ support x, NoOutput p (f a) := by
  simp [NoOutput]

end JudgmentLaws

end MonadAttach
