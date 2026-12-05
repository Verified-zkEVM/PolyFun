/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Control.Monad.Support.Instances

/-!
# Per-run support for `StateT` and `ReaderT`

`StateT.supportFrom s x` records the pairs of returned values and final states reachable from
`s`. `ReaderT.supportAt r x` records the values reachable in environment `r`. For a lawful
base monad `m` with `ExactMonadAttach m`, these supports have exact `pure`, `bind` and `map` laws.

For state-dependent postconditions, the judgments `⊨ₐ[s]`, `⊨ₛ[s]` and `⊭[s]` quantify over
the pairs returned from `s`. For a postcondition on the value alone,
`StateT.allOutputs_iff_forall_allOutputsFrom` relates the ordinary all-outputs judgment to
the indexed judgment at every initial state.

Ordinary support for these transformers quantifies over the initial state or environment. Two
membership proofs, one for a prefix and one for its continuation, can then use unrelated
initial states, which is why these transformers have no general `ExactMonadAttach` instance.
The indexed support starts the continuation in the final state that the prefix produced.

## Main definitions

- `MonadAttach.StateT.supportFrom`: the pairs of returned values and final states reachable from
  an initial state.
- `MonadAttach.ReaderT.supportAt`: the values reachable in an environment.
- `MonadAttach.StateT.AllOutputsFrom`, `MonadAttach.StateT.SomeOutputFrom`,
  `MonadAttach.StateT.NoOutputFrom`: every, some, or no outcome reachable from an initial state
  satisfies a predicate on the value and the final state.

## Main statements

- `MonadAttach.mem_support_stateT_iff`, `MonadAttach.mem_support_readerT_iff`: ordinary support
  quantifies over the initial state or environment.
- `MonadAttach.StateT.supportFrom_bind`, `MonadAttach.ReaderT.supportAt_bind`: the exact bind
  laws of the indexed supports.
- `MonadAttach.StateT.allOutputsFrom_bind`, `MonadAttach.StateT.someOutputFrom_bind`: the bind
  rules of the indexed judgments.
- `MonadAttach.StateT.allOutputs_iff_forall_allOutputsFrom`: for a postcondition on the value
  alone, the ordinary all-outputs judgment is the indexed one at every initial state.
-/

@[expose] public section

universe u v w

namespace MonadAttach

variable {m : Type u → Type v} {α β : Type u}

section Indexed

variable [MonadAttach m]

/-! ### Ordinary support

Core's attachment instances give both transformers a support on returned values. A value is
possible if some run can return it. For `StateT`, membership also quantifies over the final
state paired with that value. -/

/-- A value is in the ordinary support of a `StateT` computation exactly when some initial
state gives a possible run result pairing that value with a final state. -/
theorem mem_support_stateT_iff [Monad m] {σ : Type u} {x : StateT σ m α} {a : α} :
    a ∈ support x ↔ ∃ s s', (a, s') ∈ support (x.run s) :=
  Iff.rfl

/-- A value is in the ordinary support of a `ReaderT` computation exactly when the run in
some environment can return it. -/
theorem mem_support_readerT_iff [Monad m] {ρ : Type u} {x : ReaderT ρ m α} {a : α} :
    a ∈ support x ↔ ∃ r, a ∈ support (x.run r) :=
  Iff.rfl

theorem mem_support_of_run_stateT [Monad m] {σ : Type u} {x : StateT σ m α} {a : α} {s s' : σ}
    (h : (a, s') ∈ support (x.run s)) : a ∈ support x :=
  ⟨s, s', h⟩

theorem mem_support_of_run_readerT [Monad m] {ρ : Type u} {x : ReaderT ρ m α} {a : α} {r : ρ}
    (h : a ∈ support (x.run r)) : a ∈ support x :=
  ⟨r, h⟩

/-! #### Indexed support

Separate membership proofs for a prefix and its continuation can use different initial states.
In `StateT Bool Id`, for example, `false` belongs to the ordinary support of `get`. After
`set true`, the same `get` can return only `true`.
The indexed bind rule starts the continuation in the final state that the prefix produced.
For `ReaderT`, the same environment is used on both sides.

The probabilistic analogue is `PFunctor.FreeM.runKernel`. Its kernel assigns each initial state a
measure on (value, final state) pairs. This keeps the choice of initial state explicit. -/

/-- The result/final-state pairs reachable by running `x` from the initial state `s`. -/
def StateT.supportFrom {σ : Type u} (s : σ) (x : StateT σ m α) : Set (α × σ) :=
  support (x.run s)

/-- The outputs reachable by running `x` in the environment `r`. -/
def ReaderT.supportAt {ρ : Type u} (r : ρ) (x : ReaderT ρ m α) : Set α :=
  support (x.run r)

theorem StateT.mem_supportFrom_iff {σ : Type u} {s : σ} {x : StateT σ m α} {p : α × σ} :
    p ∈ StateT.supportFrom s x ↔ p ∈ support (x.run s) :=
  Iff.rfl

theorem ReaderT.mem_supportAt_iff {ρ : Type u} {r : ρ} {x : ReaderT ρ m α} {a : α} :
    a ∈ ReaderT.supportAt r x ↔ a ∈ support (x.run r) :=
  Iff.rfl

/-- Project the pairs in each `StateT.supportFrom s x` to their returned values and take the
union over initial states `s` to recover `support x`. -/
theorem StateT.mem_support_iff_exists_supportFrom [Monad m] {σ : Type u}
    {x : StateT σ m α} {a : α} :
    a ∈ support x ↔ ∃ s s', (a, s') ∈ StateT.supportFrom s x :=
  Iff.rfl

/-- The ordinary support is the union of `ReaderT.supportAt r x` over environments `r`. -/
theorem ReaderT.mem_support_iff_exists_supportAt [Monad m] {ρ : Type u}
    {x : ReaderT ρ m α} {a : α} :
    a ∈ support x ↔ ∃ r, a ∈ ReaderT.supportAt r x :=
  Iff.rfl

section

variable [Monad m] [LawfulMonad m] [ExactMonadAttach m]

/-- From `s`, `pure a` reaches only the pair `(a, s)`. -/
@[simp, grind =]
theorem StateT.supportFrom_pure {σ : Type u} (s : σ) (a : α) :
    StateT.supportFrom s (pure a : StateT σ m α) = {(a, s)} := by
  rw [StateT.supportFrom, StateT.run_pure, support_pure]

/-- In any environment, `pure a` reaches only `a`. -/
@[simp, grind =]
theorem ReaderT.supportAt_pure {ρ : Type u} (r : ρ) (a : α) :
    ReaderT.supportAt r (pure a : ReaderT ρ m α) = {a} := by
  rw [ReaderT.supportAt, ReaderT.run_pure, support_pure]

/-- Each reachable pair `(a, s')` supplies both arguments for the rest of the run. The
continuation `f a` starts in `s'`. Taking the union of its outcomes gives the exact bind law
from exact support in the base monad. -/
@[simp]
theorem StateT.supportFrom_bind {σ : Type u} (s : σ) (x : StateT σ m α)
    (f : α → StateT σ m β) :
    StateT.supportFrom s (x >>= f)
      = ⋃ p ∈ StateT.supportFrom s x, StateT.supportFrom p.2 (f p.1) := by
  rw [StateT.supportFrom, StateT.run_bind, support_bind]
  rfl

/-- The environment version, where the same `r` is threaded to both sides. -/
@[simp]
theorem ReaderT.supportAt_bind {ρ : Type u} (r : ρ) (x : ReaderT ρ m α)
    (f : α → ReaderT ρ m β) :
    ReaderT.supportAt r (x >>= f)
      = ⋃ a ∈ ReaderT.supportAt r x, ReaderT.supportAt r (f a) := by
  rw [ReaderT.supportAt, ReaderT.run_bind, support_bind]
  rfl

/-- Mapping the value maps the first component of each reachable pair and keeps the final
state. -/
@[simp]
theorem StateT.supportFrom_map {σ : Type u} (s : σ) (g : α → β) (x : StateT σ m α) :
    StateT.supportFrom s (g <$> x)
      = (fun p => (g p.1, p.2)) '' StateT.supportFrom s x := by
  rw [StateT.supportFrom, StateT.run_map, support_map]
  rfl

@[simp]
theorem ReaderT.supportAt_map {ρ : Type u} (r : ρ) (g : α → β) (x : ReaderT ρ m α) :
    ReaderT.supportAt r (g <$> x) = g '' ReaderT.supportAt r x := by
  rw [ReaderT.supportAt, ReaderT.run_map, support_map]
  rfl

end

/-! #### Indexed judgments

The modal pair, indexed. These are the primary indexed notions and `supportFrom` is
their equality instance, exactly as `support` is `SomeOutput`'s in the unindexed case
(`support_eq_setOf_someOutput`). The state-indexed predicate ranges over the *pair*: a
`StateT` computation's outcome is a value together with a final state, and forgetting
the state is what makes the flattened judgments fail to compose. -/

/-- Every outcome reachable from `s` satisfies `p`. -/
def StateT.AllOutputsFrom {σ : Type u} (s : σ) (p : α → σ → Prop) (x : StateT σ m α) : Prop :=
  ∀ q ∈ StateT.supportFrom s x, p q.1 q.2

/-- Some outcome reachable from `s` satisfies `p`. -/
def StateT.SomeOutputFrom {σ : Type u} (s : σ) (p : α → σ → Prop) (x : StateT σ m α) : Prop :=
  ∃ q ∈ StateT.supportFrom s x, p q.1 q.2

/-- No outcome reachable from `s` satisfies `p`. -/
def StateT.NoOutputFrom {σ : Type u} (s : σ) (p : α → σ → Prop) (x : StateT σ m α) : Prop :=
  StateT.AllOutputsFrom s (fun a s' => ¬ p a s') x

@[inherit_doc StateT.AllOutputsFrom]
scoped notation:50 x:51 " ⊨ₐ[" s "] " p:51 => MonadAttach.StateT.AllOutputsFrom s p x

@[inherit_doc StateT.SomeOutputFrom]
scoped notation:50 x:51 " ⊨ₛ[" s "] " p:51 => MonadAttach.StateT.SomeOutputFrom s p x

@[inherit_doc StateT.NoOutputFrom]
scoped notation:50 x:51 " ⊭[" s "] " p:51 => MonadAttach.StateT.NoOutputFrom s p x

/-- `supportFrom` is the equality instance of the indexed angelic judgment. This is the indexed
counterpart of `support_eq_setOf_someOutput`. -/
theorem StateT.supportFrom_eq_setOf_someOutputFrom {σ : Type u} (s : σ) (x : StateT σ m α) :
    StateT.supportFrom s x = {q | StateT.SomeOutputFrom s (fun a s' => (a, s') = q) x} :=
  Set.ext fun q => ⟨fun hq => ⟨q, hq, rfl⟩, fun ⟨_, hb, hbq⟩ => hbq ▸ hb⟩

section

variable [Monad m] [LawfulMonad m] [ExactMonadAttach m]

/-- Every outcome of `pure a` from `s` satisfies `p` exactly when `p a s` holds. -/
@[simp]
theorem StateT.allOutputsFrom_pure {σ : Type u} (s : σ) (p : α → σ → Prop) (a : α) :
    StateT.AllOutputsFrom s p (pure a : StateT σ m α) ↔ p a s := by
  simp [StateT.AllOutputsFrom]

/-- Some outcome of `pure a` from `s` satisfies `p` exactly when `p a s` holds. -/
@[simp]
theorem StateT.someOutputFrom_pure {σ : Type u} (s : σ) (p : α → σ → Prop) (a : α) :
    StateT.SomeOutputFrom s p (pure a : StateT σ m α) ↔ p a s := by
  simp [StateT.SomeOutputFrom]

/-- The indexed demonic bind rule. This is the judgment-level form of
`StateT.supportFrom_bind`, and like it needs no exactness on the transformer. -/
@[simp]
theorem StateT.allOutputsFrom_bind {σ : Type u} (s : σ) (p : β → σ → Prop)
    (x : StateT σ m α) (f : α → StateT σ m β) :
    StateT.AllOutputsFrom s p (x >>= f)
      ↔ ∀ q ∈ StateT.supportFrom s x, StateT.AllOutputsFrom q.2 p (f q.1) := by
  constructor
  · intro h q hq a ha
    exact h a (by rw [StateT.supportFrom_bind]; exact Set.mem_biUnion hq ha)
  · intro h a ha
    rw [StateT.supportFrom_bind] at ha
    obtain ⟨q, hq, ha'⟩ := Set.mem_iUnion₂.mp ha
    exact h q hq a ha'

/-- The indexed angelic bind rule. -/
@[simp]
theorem StateT.someOutputFrom_bind {σ : Type u} (s : σ) (p : β → σ → Prop)
    (x : StateT σ m α) (f : α → StateT σ m β) :
    StateT.SomeOutputFrom s p (x >>= f)
      ↔ ∃ q ∈ StateT.supportFrom s x, StateT.SomeOutputFrom q.2 p (f q.1) := by
  simp only [StateT.SomeOutputFrom, StateT.supportFrom_bind, Set.mem_iUnion, exists_prop]
  tauto

end

theorem StateT.not_someOutputFrom_iff_noOutputFrom {σ : Type u} (s : σ) (p : α → σ → Prop)
    (x : StateT σ m α) :
    ¬ StateT.SomeOutputFrom s p x ↔ StateT.NoOutputFrom s p x := by
  simp [StateT.SomeOutputFrom, StateT.NoOutputFrom, StateT.AllOutputsFrom]

theorem StateT.allOutputsFrom_mono {σ : Type u} {s : σ} {p q : α → σ → Prop}
    (h : ∀ a s', p a s' → q a s') {x : StateT σ m α}
    (hx : StateT.AllOutputsFrom s p x) : StateT.AllOutputsFrom s q x :=
  fun r hr => h r.1 r.2 (hx r hr)

/-- Indexed demonic implies flattened demonic: if a value-only `p` holds of every outcome
from every initial state, it holds of every possible output. -/
theorem StateT.allOutputs_of_allOutputsFrom [Monad m] {σ : Type u} {p : α → Prop} {x : StateT σ m α}
    (h : ∀ s, StateT.AllOutputsFrom s (fun a _ => p a) x) : AllOutputs p x :=
  fun _ ⟨s, s', hs⟩ => h s (_, s') hs

/-- If every possible return satisfies `p`, then the value in each outcome reachable from a
given initial state `s` satisfies `p`. -/
theorem StateT.allOutputsFrom_of_allOutputs [Monad m] {σ : Type u} {p : α → Prop} {x : StateT σ m α}
    (h : AllOutputs p x) (s : σ) : StateT.AllOutputsFrom s (fun a _ => p a) x :=
  fun q hq => h q.1 ⟨s, q.2, hq⟩

/-- For value-only postconditions, flattened demonic support is exactly the universal
closure of the indexed judgment. -/
theorem StateT.allOutputs_iff_forall_allOutputsFrom [Monad m] {σ : Type u} {p : α → Prop}
    {x : StateT σ m α} :
    AllOutputs p x ↔ ∀ s, StateT.AllOutputsFrom s (fun a _ => p a) x :=
  ⟨fun h s => StateT.allOutputsFrom_of_allOutputs h s, StateT.allOutputs_of_allOutputsFrom⟩

end Indexed

end MonadAttach
