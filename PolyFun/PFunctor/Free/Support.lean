/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Control.Monad.Support.Instances
public import PolyFun.PFunctor.Free.Path.Execution
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Exact support of the free monad

The support of a free program is the set of values it can return when every answer of every
operation is possible. This file defines it through a `MonadAttach` instance on `FreeM P`. Its
return predicate `FreeM.CanReturn` is inductive: a leaf returns its value, and an operation node
returns whatever one of its children returns.

* `CanReturn (pure x) x`,
* `CanReturn (r b) a → CanReturn (liftBind op r) a`.

The two constructors give the introduction rules for a leaf and a call. The instance implements
`attach` by decorating each leaf with a derivation of `CanReturn`, by structural recursion.
Both the return predicate and the attachment use no axioms, and attachment is computable.
Use `MonadAttach.pbind` to retain evidence about the possible return in well-founded recursion.

Membership `a ∈ support x` reduces to the inductive proposition `CanReturn x a`. Comparing
these propositions uses the program and value as indices without computing a set of outputs.
The structural equations
`support (pure x) = {x}` and `support (liftBind a r) = ⋃ b, support (r b)` are theorems, and the
judgments `AllOutputs`/`SomeOutput`/`NoOutput` recurse over trees through them.

Two coherence results connect this to the rest of the library:
`support_eq_range_output` identifies the support with the range of `FreeM.output` over the
canonical `FreeM.Path` type, and `support_eq_liftM_univ` identifies it with the fold of the
"every response possible" handler into the powerset monad.

## Main definitions

* `PFunctor.FreeM.CanReturn`: the inductive return predicate of a free program.
* `PFunctor.FreeM.attachSupp`: decorates each leaf with a derivation of `CanReturn`.
* `PFunctor.FreeM.instMonadAttach`, `PFunctor.FreeM.instExactMonadAttach`: the exact
  `MonadAttach` structure of `FreeM P`.

## Main statements

* `PFunctor.FreeM.support_liftBind`: the support of an operation node is the union of the
  supports of its children.
* `PFunctor.FreeM.support_eq_range_output`: the support is the set of outputs of the paths.
* `PFunctor.FreeM.support_eq_liftM_univ`: the support is the fold of the handler that allows
  every answer into the powerset monad.
* `PFunctor.FreeM.allOutputs_iff_forall_path`, `PFunctor.FreeM.someOutput_iff_exists_path`:
  `AllOutputs` and `SomeOutput` read through paths.
-/

@[expose] public section

universe uA uB v w

namespace PFunctor.FreeM

open MonadAttach

variable {P : PFunctor.{uA, uB}} {α β : Type v}

/-- `CanReturn x a`: some root-to-leaf path of `x` ends in a leaf with value `a`, where every
direction of every operation node is available. -/
inductive CanReturn : FreeM P α → α → Prop where
  /-- A leaf returns its value. -/
  | pure (a : α) : CanReturn (FreeM.pure a) a
  /-- An operation node returns what one of its children returns. -/
  | liftBind {op : P.A} {r : P.B op → FreeM P α} {a : α} (b : P.B op) :
      CanReturn (r b) a → CanReturn (FreeM.liftBind op r) a

theorem canReturn_pure_iff {a b : α} : FreeM.CanReturn (FreeM.pure a : FreeM P α) b ↔ b = a :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .pure a⟩

theorem canReturn_liftBind_iff {op : P.A} {r : P.B op → FreeM P α} {a : α} :
    FreeM.CanReturn (FreeM.liftBind op r) a ↔ ∃ b, FreeM.CanReturn (r b) a :=
  ⟨fun h => by cases h with | liftBind b h => exact ⟨b, h⟩, fun ⟨b, h⟩ => .liftBind b h⟩

/-- Attach a derivation of `CanReturn` to every leaf, by structural recursion. -/
def attachSupp : (x : FreeM P α) → FreeM P {a : α // FreeM.CanReturn x a}
  | .pure a => .pure ⟨a, .pure a⟩
  | .liftBind op r => .liftBind op fun b =>
      FreeM.map (fun z => ⟨z.val, .liftBind b z.property⟩) (attachSupp (r b))

/-- The `MonadAttach` structure of `FreeM P`: `CanReturn` is the return predicate and
`attachSupp` the attachment. -/
instance instMonadAttach : MonadAttach (FreeM P) where
  CanReturn := FreeM.CanReturn
  attach := attachSupp

/-- `CanReturn` is the strongest postcondition: anything a tree of refined values returns
satisfies the refinement. -/
theorem canReturn_map_val_imp {Q : α → Prop} (x : FreeM P {a : α // Q a}) {b : α} :
    FreeM.CanReturn (Subtype.val <$> x) b → Q b := by
  induction x with
  | pure a => intro h; cases h; exact a.property
  | lift_bind op r ih =>
      intro h
      change FreeM.CanReturn (FreeM.liftBind op fun c => Subtype.val <$> r c) b at h
      obtain ⟨c, hc⟩ := canReturn_liftBind_iff.mp h
      exact ih c hc

theorem map_attachSupp (x : FreeM P α) : Subtype.val <$> attachSupp x = x := by
  induction x with
  | pure a => rfl
  | lift_bind op r ih =>
      refine congrArg (FreeM.liftBind op) (funext fun b => ?_)
      exact (FreeM.comp_map _ _ _).symm.trans (ih b)

/-- Forgetting the attached derivations recovers the program. If a program returns a subtype,
every possible return after forgetting the proof satisfies the subtype predicate. `CanReturn`
also satisfies the introduction rules for `pure` and `bind`. -/
instance instExactMonadAttach : ExactMonadAttach (FreeM P) where
  map_attach := map_attachSupp _
  canReturn_map_imp h := canReturn_map_val_imp _ h
  canReturn_pure a := FreeM.CanReturn.pure a
  canReturn_bind {_ _ x _ _ _} ha hb := by
    induction x with
    | pure c => cases ha; exact hb
    | lift_bind op r ih =>
        obtain ⟨c, hc⟩ := canReturn_liftBind_iff.mp ha
        exact FreeM.CanReturn.liftBind c (ih c hc)

/-! ## Structural equations -/

/-- The support of a leaf is the singleton of its value. The generic `MonadAttach.support_pure`
is the `simp` form. -/
protected theorem support_pure (a : α) : support (pure a : FreeM P α) = {a} :=
  Set.ext fun _ => canReturn_pure_iff

theorem mem_support_liftBind {a : P.A} {r : P.B a → FreeM P α} {c : α} :
    c ∈ support (FreeM.liftBind a r) ↔ ∃ b, c ∈ support (r b) :=
  canReturn_liftBind_iff

@[freeM_unfold]
theorem support_liftBind (a : P.A) (r : P.B a → FreeM P α) :
    support (FreeM.liftBind a r) = ⋃ b, support (r b) :=
  Set.ext fun _ => mem_support_liftBind.trans Set.mem_iUnion.symm

@[simp]
theorem support_lift (a : P.A) :
    support (α := no_index (P.B a)) (FreeM.lift (P := P) a) = Set.univ :=
  Set.eq_univ_of_forall fun c => FreeM.CanReturn.liftBind c (FreeM.CanReturn.pure c)

/-- A primitive operation followed by a continuation can return any child output. -/
@[simp, freeM_unfold]
theorem support_lift_bind (a : P.A) (r : P.B a → FreeM P α) :
    support ((FreeM.lift a).bind (α := no_index (P.B a)) r) = ⋃ b, support (r b) :=
  support_liftBind a r

/-- Mapping a free tree maps its reachable leaves, independently of result universes. -/
@[simp]
theorem support_map {γ : Type v} {δ : Type w} (f : γ → δ) (program : FreeM P γ) :
    support (FreeM.map f program) = f '' support program := by
  induction program with
  | pure value => simp
  | lift_bind position next ih =>
    simp only [map_bind, support_lift_bind, ih, Set.image_iUnion]

/-- Sequencing free trees joins the reachable leaves of the continuations, independently of result
universes. -/
theorem support_bind {γ : Type v} {δ : Type w} (program : FreeM P γ) (f : γ → FreeM P δ) :
    support (FreeM.bind program f) = ⋃ x ∈ support program, support (f x) := by
  induction program with
  | pure value => simp
  | lift_bind position next ih =>
    change support (FreeM.liftBind position fun b => FreeM.bind (next b) f) =
      ⋃ x ∈ support (FreeM.liftBind position next), support (f x)
    simp only [support_liftBind, ih, Set.biUnion_iUnion]

/-- An operation object can return exactly the outputs of its continuation. -/
-- Prefer the public projection over unfolding `liftObj` through the generic map equation.
@[simp 1100]
theorem support_liftObj (object : P.Obj α) :
    support (FreeM.liftObj object) = Set.range (PFunctor.Obj.snd object) := by
  cases object using PFunctor.Obj.rec
  simp [FreeM.liftObj, support_map, PFunctor.Obj.snd]

/-- A free program has a possible return when every operation has an answer. -/
theorem support_nonempty [∀ a, Nonempty (P.B a)] (program : FreeM P α) :
    (support program).Nonempty := by
  classical
  induction program with
  | pure value => exact ⟨value, by simp⟩
  | lift_bind position next ih =>
    obtain ⟨value, hvalue⟩ := ih (Classical.ofNonempty : P.B position)
    exact ⟨value, mem_support_liftBind.mpr ⟨Classical.ofNonempty, hvalue⟩⟩

/-- A free program has finitely many possible returns when every answer type is finite. -/
@[simp]
theorem support_finite [∀ a, Finite (P.B a)] (program : FreeM P α) :
    (support program).Finite := by
  induction program with
  | pure value => simp
  | lift_bind position next ih =>
    rw [support_lift_bind]
    exact Set.finite_iUnion ih

/-! ## Structural recursion for the satisfaction judgments -/

@[freeM_unfold]
theorem allOutputs_liftBind (p : α → Prop) (a : P.A) (r : P.B a → FreeM P α) :
    AllOutputs p (FreeM.liftBind a r) ↔ ∀ b, AllOutputs p (r b) := by
  constructor
  · intro h b c hc
    exact h c (mem_support_liftBind.mpr ⟨b, hc⟩)
  · intro h c hc
    obtain ⟨b, hb⟩ := mem_support_liftBind.mp hc
    exact h b c hb

@[freeM_unfold]
theorem someOutput_liftBind (p : α → Prop) (a : P.A) (r : P.B a → FreeM P α) :
    SomeOutput p (FreeM.liftBind a r) ↔ ∃ b, SomeOutput p (r b) := by
  constructor
  · rintro ⟨c, hc, hpc⟩
    obtain ⟨b, hb⟩ := mem_support_liftBind.mp hc
    exact ⟨b, c, hb, hpc⟩
  · rintro ⟨b, c, hc, hpc⟩
    exact ⟨c, mem_support_liftBind.mpr ⟨b, hc⟩, hpc⟩

@[simp]
theorem allOutputs_lift (a : P.A) (p : P.B a → Prop) :
    AllOutputs p (FreeM.lift (P := P) a) ↔ ∀ b, p b :=
  ⟨fun h b => h b (by rw [← mem_support, support_lift]; exact Set.mem_univ b), fun h c _ => h c⟩

@[simp]
theorem someOutput_lift (a : P.A) (p : P.B a → Prop) :
    SomeOutput p (FreeM.lift (P := P) a) ↔ ∃ b, p b :=
  ⟨fun ⟨c, _, hc⟩ => ⟨c, hc⟩,
    fun ⟨b, hb⟩ => ⟨b, by rw [← mem_support, support_lift]; exact Set.mem_univ b, hb⟩⟩

@[freeM_unfold]
theorem noOutput_liftBind (p : α → Prop) (a : P.A) (r : P.B a → FreeM P α) :
    NoOutput p (FreeM.liftBind a r) ↔ ∀ b, NoOutput p (r b) :=
  allOutputs_liftBind (fun a => ¬ p a) a r

/-! ## Coherence with paths and with the powerset fold -/

/-- The support is exactly the set of leaf payloads reachable along a canonical
root-to-leaf path. -/
theorem support_eq_range_output (s : FreeM P α) :
    support s = Set.range (FreeM.output s) := by
  induction s with
  | pure x =>
      ext c
      simp only [FreeM.support_pure, Set.mem_singleton_iff, Set.mem_range]
      exact ⟨fun h => ⟨⟨⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | lift_bind a r ih =>
      change support (FreeM.liftBind a r) =
        Set.range (FreeM.output (FreeM.liftBind a r))
      rw [support_liftBind]
      ext c
      simp only [Set.mem_iUnion, Set.mem_range]
      constructor
      · rintro ⟨b, hb⟩
        rw [ih b, Set.mem_range] at hb
        obtain ⟨path, hpath⟩ := hb
        exact ⟨⟨b, path⟩, hpath⟩
      · rintro ⟨⟨b, path⟩, hpath⟩
        refine ⟨b, ?_⟩
        rw [ih b]
        exact ⟨path, hpath⟩

/-- Every path of a program is a possible output of `withPath`. -/
theorem mem_support_withPath : (s : FreeM P α) → (path : Path s) → path ∈ support (withPath s)
  | .pure _, _ => FreeM.CanReturn.pure PUnit.unit
  | .liftBind a r, ⟨b, path⟩ =>
    FreeM.CanReturn.liftBind b <| by
      change _ ∈ support (FreeM.map _ (withPath (r b)))
      rw [support_map]
      exact ⟨path, mem_support_withPath (r b) path, rfl⟩

/-- The possible outputs of `withPath` are all the paths of the program. -/
@[simp]
theorem support_withPath (s : FreeM P α) : support (withPath s) = Set.univ :=
  Set.eq_univ_of_forall (mem_support_withPath s)

/-- The support is the interpretation of the program in the powerset monad `SetM` under the
handler that allows every answer (`Set.univ`). This presents the support as a fold over the
program. -/
theorem support_eq_liftM_univ {γ : Type uB} (x : FreeM P γ) :
    support x = SetM.run (x.liftM (fun _ => (Set.univ : SetM _))) := by
  induction x with
  | pure a => exact FreeM.support_pure a
  | lift_bind op r ih =>
      rw [support_lift_bind]
      change _ = ⋃ b ∈ (Set.univ : Set (P.B op)), SetM.run ((r b).liftM _)
      simp only [Set.mem_univ, Set.iUnion_true]
      exact iSup_congr ih

/-- Every possible output satisfies `p` iff the output of every root-to-leaf path satisfies `p`. -/
theorem allOutputs_iff_forall_path (p : α → Prop) (s : FreeM P α) :
    AllOutputs p s ↔ ∀ path : FreeM.Path s, p (FreeM.output s path) := by
  rw [allOutputs_iff_forall_support, support_eq_range_output]
  simp

/-- Some possible output satisfies `p` iff the output of some root-to-leaf path satisfies `p`. -/
theorem someOutput_iff_exists_path (p : α → Prop) (s : FreeM P α) :
    SomeOutput p s ↔ ∃ path : FreeM.Path s, p (FreeM.output s path) := by
  rw [someOutput_iff_exists_support, support_eq_range_output]
  simp

end PFunctor.FreeM
