/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Support
public import PolyFun.PFunctor.Handler
public import PolyFun.Control.Monad.Algebra

/-!
# Weakest preconditions over the free monad

This file reasons about a free program `x : FreeM P α` without fixing a handler for its
operations. A specification states what one call to each operation guarantees, and folding it
over the program tree gives the weakest precondition of a postcondition. The file has two
connected layers:

* **Syntactic wp.** An `OpSpec P l` assigns each operation `a : P.A` a predicate
  transformer `(P.B a → l) → l` over an ordered carrier `l`, saying what one call
  to `a` guarantees. `FreeM.wpFold Φ` folds these per-operation specs over a free
  tree, leaving the operations uninterpreted. It is CSLib's fold `FreeM.foldFreeM` with the
  postcondition handling values (`wpFold_eq_foldFreeM`). A spec below a monotone spec at every
  call folds below it (`wpFold_le_wpFold_of_le`). The fold reads the postcondition only at the
  possible outputs: postconditions that agree there have the same fold
  (`wpFold_congr_of_forall_mem_support`), and postconditions that are ordered there have ordered
  folds for a monotone spec (`wpFold_mono_of_forall_mem_support`). A map between carriers that
  relates two specs at
  every call relates their folds in the same way (`wpFold_fusion`). The fold of a product spec
  `OpSpec.prod` is the pair of folds (`wpFold_prod`). By fusion, laws of one call pass to the fold:
  constants (`wpFold_const`, `wpFold_const_add`), additivity (`wpFold_add`, with the inequalities
  `le_wpFold_add` and `wpFold_add_le`) and homogeneity (`wpFold_smul`).
  `PolyFun.PFunctor.Free.WP.Upstream` builds from the fold the exact core interpretation
  `OpSpec.toWPMonad`. Every monotone spec also induces an ordered monad algebra
  `OpSpec.toMAlgOrdered`, whose image of a program with a mapped output is the fold
  (`toMAlgOrdered_μ_bind_pure`). The algebra's carrier shares the universe of the program's values.
  `OpSpec.ulift` reads a spec over `ULift l` (`wpFold_ulift`). In this way a reading valued in a
  small universe induces an algebra at every result universe.

* **Semantic wp.** The weakest precondition of the program *interpreted* through a handler
  `s : Handler m P` is core's `wp` of `x.liftM s`; `PolyFun.PFunctor.Free.WP.Upstream` states the
  soundness of per-operation specs against it (`wpFold_le_wp_liftM`, `wpFold_eq_wp_liftM`) and
  its support consequences for the interpreted program.

* **Substitution.** A handler implementing each operation of `P` by a free `Q`-program pulls a
  `Q`-spec back to a `P`-spec (`OpSpec.pullback`), and folding over the substituted program is
  folding the pullback over the original (`wpFold_liftM`). Relabelling along a lens is the special
  case in which each operation is one call: folding over `x.mapLens f` is folding the spec read
  through `f` over `x` (`wpFold_mapLens`). A handler of `P + Q` that keeps the calls to `P` and
  answers each call to `Q`, which has one answer, at once turns folds and reachable results along
  the answers of `allowsLeft allows`, restricted on `P` and free on `Q`, into those along `allows`
  (`wpFold_demonicUnder_allowsLeft`, `reachableUnder_allowsLeft`).

The canonical `Prop`-carrier specs `OpSpec.demonic` ("every response") and
`OpSpec.angelic` ("some response") recover the support-based judgments of
`PolyFun.PFunctor.Free.Support`: `wpFold_demonic_iff_allOutputs` and
`wpFold_angelic_iff_someOutput` identify their folds with `AllOutputs` and
`SomeOutput`. These are the "always" and "sometimes" judgments of the support. In a demonic
triple with a trivial precondition, use the negated result predicate to express "never".

## Main definitions

* `PFunctor.OpSpec P l`: a specification of each operation of `P` as a predicate transformer
  over the carrier `l`.
* `PFunctor.OpSpec.demonic`, `PFunctor.OpSpec.angelic`: the specs on `Prop` that ask the
  continuation to hold at every answer, or at some answer.
* `PFunctor.FreeM.wpFold Φ`: the fold of the spec `Φ` over a program, its weakest precondition.
* `PFunctor.FreeM.reachableUnder`, `PFunctor.FreeM.LeavesSatisfyUnder`: the outputs reachable
  through admitted answers, and the predicate that all of them satisfy a condition.
* `PFunctor.allowsLeft`: the answers of a sum interface restricted on the left summand and free on
  the right.
* `PFunctor.OpSpec.prod`: the product of two specs, over the product of their carriers.
* `PFunctor.OpSpec.pullback`: the spec of `P` obtained from a spec of `Q` through a handler that
  implements each operation of `P` by a free `Q`-program.
* `PFunctor.OpSpec.toMAlgOrdered`: the ordered monad algebra of a monotone spec.

## Main statements

* `PFunctor.FreeM.wpFold_eq_foldFreeM`: `wpFold` is CSLib's fold `FreeM.foldFreeM`.
* `PFunctor.FreeM.wpFold_le_wpFold_of_le`: a spec below a monotone spec folds below it.
* `PFunctor.FreeM.wpFold_congr_of_forall_mem_support`,
  `PFunctor.FreeM.wpFold_mono_of_forall_mem_support`: the fold depends on the postcondition only
  at the possible outputs.
* `PFunctor.FreeM.wpFold_fusion`, `PFunctor.FreeM.apply_wpFold_le_wpFold`,
  `PFunctor.FreeM.wpFold_le_apply_wpFold`: a map between carriers that commutes with two specs at
  every call, or bounds one by the other, does the same for their folds.
* `PFunctor.FreeM.wpFold_prod`: the fold of a product spec is the pair of folds.
* `PFunctor.FreeM.wpFold_const`, `PFunctor.FreeM.wpFold_const_add`, `PFunctor.FreeM.wpFold_add`,
  `PFunctor.FreeM.wpFold_smul`: a spec whose every call keeps a constant, commutes with adding a
  constant, splits on sums or commutes with scaling has a fold with the same property.
  `PFunctor.FreeM.wpFold_const_le`, `PFunctor.FreeM.le_wpFold_add` and
  `PFunctor.FreeM.wpFold_add_le` are the inequalities that one-call inequalities give.
* `PFunctor.FreeM.wpFold_liftM`: folding over a substituted program is folding the pullback.
* `PFunctor.FreeM.wpFold_mapLens`: folding over a program relabelled along a lens is folding
  the spec read through the lens, and `PFunctor.FreeM.reachableUnder_mapLens` reads reachability
  through it.
* `PFunctor.FreeM.wpFold_demonicUnder_allowsLeft`, `PFunctor.FreeM.reachableUnder_allowsLeft`:
  erasing calls with one answer keeps demonic folds and reachable results.
* `PFunctor.FreeM.wpFold_demonic_iff_allOutputs`, `PFunctor.FreeM.wpFold_angelic_iff_someOutput`:
  the demonic and angelic folds are the support judgments `AllOutputs` and `SomeOutput`.
-/

@[expose] public section

universe uA uB uA₂ uB₂ uX uY v w w'

namespace PFunctor

/-! ## Per-operation specifications -/

/-- A per-operation predicate-transformer specification for the interface `P` over
an ordered carrier `l`: at each position `a`, transform a postcondition on the
directions of `a` into a precondition. -/
def OpSpec (P : PFunctor.{uA, uB}) (l : Type w) : Type max uA uB w :=
  (a : P.A) → (P.B a → l) → l

namespace OpSpec

variable {P : PFunctor.{uA, uB}} {l : Type w}

/-- Monotonicity of a per-operation spec in its continuation: at every position `a`, `Φ a` is
`Monotone` for the pointwise order on continuations. -/
protected def Monotone [Preorder l] (Φ : OpSpec P l) : Prop :=
  ∀ (a : P.A) ⦃k k' : P.B a → l⦄, (∀ b, k b ≤ k' b) → Φ a k ≤ Φ a k'

/-- The demonic ("all responses") spec on the `Prop` carrier: a call to `a`
guarantees only that *every* response satisfies the continuation. -/
def demonic (P : PFunctor.{uA, uB}) : OpSpec P Prop :=
  fun _ k => ∀ b, k b

/-- The demonic specification restricted to admitted responses: a call to `a`
guarantees that every response satisfying `allows a` satisfies the continuation.

This specification is intentionally a partial-correctness condition. If no
response is admitted at a position, its obligation is vacuous; progress or
non-vacuity must be supplied separately by an operational layer. -/
def demonicUnder (allows : (a : P.A) → P.B a → Prop) : OpSpec P Prop :=
  fun a k => ∀ b, allows a b → k b

/-- The angelic ("some response") spec on the `Prop` carrier: a call to `a`
guarantees that *some* response satisfies the continuation. -/
def angelic (P : PFunctor.{uA, uB}) : OpSpec P Prop :=
  fun _ k => ∃ b, k b

/-- The angelic specification restricted to admitted responses: a call can continue
along any response satisfying `allows`. -/
def angelicUnder (allows : (a : P.A) → P.B a → Prop) : OpSpec P Prop :=
  fun a k => ∃ b, allows a b ∧ k b

theorem demonic_mono : (demonic P).Monotone :=
  fun _ _ _ h hk b => h b (hk b)

theorem demonicUnder_mono (allows : (a : P.A) → P.B a → Prop) :
    (demonicUnder allows).Monotone :=
  fun _ _ _ h hk b hb => h b (hk b hb)

theorem angelic_mono : (angelic P).Monotone :=
  fun _ _ _ h => fun ⟨b, hb⟩ => ⟨b, h b hb⟩

theorem angelicUnder_mono (allows : (a : P.A) → P.B a → Prop) :
    (angelicUnder allows).Monotone :=
  fun _ _ _ h => fun ⟨b, hb, hk⟩ => ⟨b, hb, h b hk⟩

/-! ### Lifting the carrier -/

/-- A spec over `l`, read over `ULift l`: a call reads its continuation through `ULift.down` and
lifts the result. A reading valued in a small universe, such as `Prop` or `ℝ≥0∞`, reaches carriers
in a larger universe this way (`FreeM.wpFold_ulift`). -/
def ulift (Φ : OpSpec P l) : OpSpec P (ULift.{w'} l) :=
  fun a k => ⟨Φ a fun b => (k b).down⟩

@[simp]
theorem ulift_apply (Φ : OpSpec P l) (a : P.A) (k : P.B a → ULift.{w'} l) :
    Φ.ulift a k = ⟨Φ a fun b => (k b).down⟩ :=
  rfl

/-- Lifting the carrier keeps a spec monotone. -/
theorem Monotone.ulift [Preorder l] {Φ : OpSpec P l} (hΦ : Φ.Monotone) :
    (Φ.ulift : OpSpec P (ULift.{w'} l)).Monotone :=
  fun a _ _ hk => hΦ a hk

/-! ### Products -/

/-- The product of two specs, over the product carrier: a call reads the first component of its
continuation by `Φ` and the second by `Ψ`. Its fold is the pair of the two folds
(`FreeM.wpFold_prod`). -/
def prod {l' : Type w'} (Φ : OpSpec P l) (Ψ : OpSpec P l') : OpSpec P (l × l') :=
  fun a k => (Φ a fun b => (k b).1, Ψ a fun b => (k b).2)

@[simp]
theorem prod_apply {l' : Type w'} (Φ : OpSpec P l) (Ψ : OpSpec P l') (a : P.A)
    (k : P.B a → l × l') :
    Φ.prod Ψ a k = (Φ a fun b => (k b).1, Ψ a fun b => (k b).2) :=
  rfl

/-- The product of monotone specs is monotone. -/
theorem Monotone.prod {l' : Type w'} [Preorder l] [Preorder l'] {Φ : OpSpec P l}
    {Ψ : OpSpec P l'} (hΦ : Φ.Monotone) (hΨ : Ψ.Monotone) : (Φ.prod Ψ).Monotone :=
  fun a _ _ hk => ⟨hΦ a fun b => (hk b).1, hΨ a fun b => (hk b).2⟩

end OpSpec

/-- The answers of `P + Q` that `allows` admits at a call to `P`, with every answer allowed at a
call to `Q`. -/
def allowsLeft {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB}}
    (allows : (a : P.A) → P.B a → Prop) : (a : (P + Q).A) → (P + Q).B a → Prop
  | .inl a, b => allows a b
  | .inr _, _ => True

@[simp] theorem allowsLeft_inl {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB}}
    (allows : (a : P.A) → P.B a → Prop) (a : P.A) (b : P.B a) :
    allowsLeft (Q := Q) allows (.inl a) b ↔ allows a b := Iff.rfl

@[simp] theorem allowsLeft_inr {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB}}
    (allows : (a : P.A) → P.B a → Prop) (a : Q.A) (b : Q.B a) :
    allowsLeft (P := P) allows (.inr a) b := trivial

namespace FreeM

variable {P : PFunctor.{uA, uB}} {l : Type w} {α β : Type v}

/-! ## Syntactic weakest precondition -/

/-- Fold a per-operation spec over a free tree: the syntactic weakest
precondition of `x` for postcondition `post`, with operations uninterpreted. -/
def wpFold (Φ : OpSpec P l) : FreeM P α → (α → l) → l
  | .pure x, post => post x
  | .liftBind a r, post => Φ a fun b => (r b).wpFold Φ post

/-- `wpFold` is CSLib's fold `FreeM.foldFreeM`, with the postcondition handling values and the
spec handling operations. The fold's universal property and substitution laws
(`foldFreeM_unique`, `foldFreeM_bind`) therefore apply to `wpFold`. -/
theorem wpFold_eq_foldFreeM (Φ : OpSpec P l) (x : FreeM P α) (post : α → l) :
    wpFold Φ x post = foldFreeM post Φ x := by
  induction x with
  | pure x => rfl
  | lift_bind a r ih => exact congrArg (Φ a) (funext ih)

@[simp, freeM_unfold]
theorem wpFold_pure (Φ : OpSpec P l) (x : α) (post : α → l) :
    wpFold Φ (pure x : FreeM P α) post = post x :=
  rfl

@[freeM_unfold]
theorem wpFold_liftBind (Φ : OpSpec P l) (a : P.A) (r : P.B a → FreeM P α)
    (post : α → l) :
    wpFold Φ (FreeM.liftBind a r) post = Φ a fun b => wpFold Φ (r b) post :=
  rfl

@[simp]
theorem wpFold_lift (Φ : OpSpec P l) (a : P.A) (post : P.B a → l) :
    wpFold (α := no_index (P.B a)) Φ (FreeM.lift (P := P) a) post = Φ a post :=
  rfl

/-- A lifted object, the form in which `MonadLift P (FreeM P)` issues a call, folds as one call
followed by its continuation. -/
@[simp]
theorem wpFold_liftObj (Φ : OpSpec P l) (x : P.Obj α) (post : α → l) :
    wpFold Φ (FreeM.liftObj x) post = Φ x.1 fun b => post (x.2 b) :=
  rfl

/-- Weakest preconditions compose through sequencing across result universes. -/
theorem wpFold_bind' {X : Type uX} {Y : Type uY} (Φ : OpSpec P l)
    (x : FreeM P X) (f : X → FreeM P Y) (post : Y → l) :
    wpFold Φ (x.bind f) post = wpFold Φ x fun a => wpFold Φ (f a) post := by
  induction x with
  | pure x => rfl
  | lift_bind a r ih => exact congrArg (Φ a) (funext fun b => ih b)

theorem wpFold_bind (Φ : OpSpec P l) (x : FreeM P α) (f : α → FreeM P β)
    (post : β → l) :
    wpFold Φ (x >>= f) post = wpFold Φ x fun a => wpFold Φ (f a) post :=
  wpFold_bind' Φ x f post

/-- The fold of a mapped program, across result universes. `wpFold_map` is the statement for
`f <$> x`. -/
theorem wpFold_map' {X : Type uX} {Y : Type uY} (Φ : OpSpec P l) (f : X → Y) (x : FreeM P X)
    (post : Y → l) : wpFold Φ (FreeM.map f x) post = wpFold Φ x fun a => post (f a) := by
  induction x with
  | pure a => rfl
  | lift_bind a r ih => exact congrArg (Φ a) (funext fun b => ih b)
/-! ### The rest of the `do` fragment

`wpFold` is a fold, so every combinator `do`-notation elaborates to reduces to `wpFold_bind` and
`wpFold_pure`; the equations below state the results directly so `simp` need not rediscover
them. -/

@[simp]
theorem wpFold_map (Φ : OpSpec P l) (f : α → β) (x : FreeM P α) (post : β → l) :
    wpFold Φ (f <$> x) post = wpFold Φ x fun a => post (f a) := by
  induction x with
  | pure a => rfl
  | lift_bind a r ih => exact congrArg (Φ a) (funext fun b => ih b)

@[simp]
theorem wpFold_seq (Φ : OpSpec P l) (f : FreeM P (α → β)) (x : FreeM P α) (post : β → l) :
    wpFold Φ (f <*> x) post = wpFold Φ f fun g => wpFold Φ x fun a => post (g a) := by
  induction f with
  | pure g => exact wpFold_map Φ g x post
  | lift_bind a r ih => exact congrArg (Φ a) (funext fun b => ih b)

@[simp]
theorem wpFold_seqLeft (Φ : OpSpec P l) (x : FreeM P α) (y : FreeM P β) (post : α → l) :
    wpFold Φ (x <* y) post = wpFold Φ x fun a => wpFold Φ y fun _ => post a := by
  rw [seqLeft_eq_bind, wpFold_bind]
  simp only [wpFold_bind, wpFold_pure]

@[simp]
theorem wpFold_seqRight (Φ : OpSpec P l) (x : FreeM P α) (y : FreeM P β) (post : β → l) :
    wpFold Φ (x *> y) post = wpFold Φ x fun _ => wpFold Φ y post := by
  rw [seqRight_eq_bind, wpFold_bind]

@[simp]
theorem wpFold_ite (Φ : OpSpec P l) (c : Prop) [Decidable c] (x y : FreeM P α) (post : α → l) :
    wpFold Φ (if c then x else y) post = if c then wpFold Φ x post else wpFold Φ y post := by
  split <;> rfl

@[simp]
theorem wpFold_dite (Φ : OpSpec P l) (c : Prop) [Decidable c] (x : c → FreeM P α)
    (y : ¬ c → FreeM P α) (post : α → l) :
    wpFold Φ (if h : c then x h else y h) post =
      if h : c then wpFold Φ (x h) post else wpFold Φ (y h) post := by
  split <;> rfl

@[simp]
theorem wpFold_option_elim {γ : Type uX} (Φ : OpSpec P l) (o : Option γ) (x : FreeM P α)
    (f : γ → FreeM P α) (post : α → l) :
    wpFold Φ (o.elim x f) post = o.elim (wpFold Φ x post) fun c => wpFold Φ (f c) post := by
  cases o <;> rfl

@[simp]
theorem wpFold_sum_elim {γ : Type uX} {δ : Type uY} (Φ : OpSpec P l) (s : γ ⊕ δ)
    (f : γ → FreeM P α) (g : δ → FreeM P α) (post : α → l) :
    wpFold Φ (s.elim f g) post =
      s.elim (fun c => wpFold Φ (f c) post) fun d => wpFold Φ (g d) post := by
  cases s <;> rfl

/-- Postconditions that agree at every possible output have the same fold, for every spec. -/
theorem wpFold_congr_of_forall_mem_support (Φ : OpSpec P l) {x : FreeM P α} {post post' : α → l}
    (h : ∀ a ∈ MonadAttach.support x, post a = post' a) : wpFold Φ x post = wpFold Φ x post' := by
  induction x with
  | pure x => exact h x (canReturn_pure_iff.2 rfl)
  | lift_bind a r ih =>
    exact congrArg (Φ a) (funext fun b =>
      ih b fun c hc => h c (mem_support_liftBind.2 ⟨b, hc⟩))

/-- Postconditions that are ordered at every possible output have ordered folds, for a monotone
spec. -/
theorem wpFold_mono_of_forall_mem_support [Preorder l] {Φ : OpSpec P l} (hΦ : Φ.Monotone)
    {x : FreeM P α} {post post' : α → l}
    (h : ∀ a ∈ MonadAttach.support x, post a ≤ post' a) :
    wpFold Φ x post ≤ wpFold Φ x post' := by
  induction x with
  | pure x => exact h x (canReturn_pure_iff.2 rfl)
  | lift_bind a r ih =>
    exact hΦ a fun b => ih b fun c hc => h c (mem_support_liftBind.2 ⟨b, hc⟩)

theorem wpFold_mono [Preorder l] {Φ : OpSpec P l} (hΦ : Φ.Monotone) (x : FreeM P α)
    {post post' : α → l} (h : ∀ a, post a ≤ post' a) :
    wpFold Φ x post ≤ wpFold Φ x post' :=
  wpFold_mono_of_forall_mem_support hΦ fun a _ => h a

/-- **Comparing specs.** A spec below a monotone spec at every call folds below it, for every
program and postcondition. -/
theorem wpFold_le_wpFold_of_le [Preorder l] {Φ Ψ : OpSpec P l} (hΨ : Ψ.Monotone)
    (h : ∀ a k, Φ a k ≤ Ψ a k) (x : FreeM P α) (post : α → l) :
    wpFold Φ x post ≤ wpFold Ψ x post := by
  induction x with
  | pure x => exact le_rfl
  | lift_bind a r ih => exact (h a _).trans (hΨ a ih)

/-- **Comparing specs**, with the smaller spec monotone instead of the larger. -/
theorem wpFold_le_wpFold_of_le_of_monotone_left [Preorder l] {Φ Ψ : OpSpec P l}
    (hΦ : Φ.Monotone) (h : ∀ a k, Φ a k ≤ Ψ a k) (x : FreeM P α) (post : α → l) :
    wpFold Φ x post ≤ wpFold Ψ x post := by
  induction x with
  | pure x => exact le_rfl
  | lift_bind a r ih => exact (hΦ a ih).trans (h a _)

/-! ### Maps between carriers

A map `h : l → l'` relates a spec `Φ` over `l` to a spec `Ψ` over `l'` when, at every call, the
image of `Φ` applied to a continuation is `Ψ` applied to the image of the continuation. Such a map
commutes with the folds (`wpFold_fusion`). When the relation at a call is an inequality and `Ψ` is
monotone, the folds satisfy the same inequality (`apply_wpFold_le_wpFold`,
`wpFold_le_apply_wpFold`). The map need not be monotone. These relate readings over different
carriers, such as a carrier and its lift to another universe, a bounded carrier and the carrier it
embeds into, or a `Prop`-valued reading and a quantitative one. -/

/-- Two readings of a program are related if their leaves are related and each request
preserves the relation on continuations. Neither carrier needs an order. -/
theorem wpFold_rel {l' : Type w'} (R : l → l' → Prop) {Φ : OpSpec P l} {Ψ : OpSpec P l'}
    (H : ∀ a (k : P.B a → l) (k' : P.B a → l'), (∀ b, R (k b) (k' b)) → R (Φ a k) (Ψ a k'))
    (x : FreeM P α) {post : α → l} {post' : α → l'} (h : ∀ y, R (post y) (post' y)) :
    R (wpFold Φ x post) (wpFold Ψ x post') := by
  induction x with
  | pure y => exact h y
  | lift_bind a r ih => exact H a _ _ ih

/-- **Fold fusion.** A map between carriers that commutes with two specs at every call commutes
with their folds. -/
theorem wpFold_fusion {l' : Type w'} (h : l → l') {Φ : OpSpec P l} {Ψ : OpSpec P l'}
    (H : ∀ a k, h (Φ a k) = Ψ a fun b => h (k b)) (x : FreeM P α) (post : α → l) :
    h (wpFold Φ x post) = wpFold Ψ x fun a => h (post a) := by
  exact wpFold_rel (fun u v => h u = v)
    (fun a k _ hk => (H a k).trans (congrArg (Ψ a) (funext hk))) x (fun _ => rfl)

/-- **Fold fusion, lower bound.** If the image of each call of `Φ` lies below the call of the
monotone spec `Ψ` on the image of the continuation, the image of the fold of `Φ` lies below the
fold of `Ψ` on the image of the postcondition. -/
theorem apply_wpFold_le_wpFold {l' : Type w'} [Preorder l'] (h : l → l') {Φ : OpSpec P l}
    {Ψ : OpSpec P l'} (hΨ : Ψ.Monotone) (H : ∀ a k, h (Φ a k) ≤ Ψ a fun b => h (k b))
    (x : FreeM P α) (post : α → l) :
    h (wpFold Φ x post) ≤ wpFold Ψ x fun a => h (post a) := by
  induction x with
  | pure x => exact le_rfl
  | lift_bind a r ih => exact (H a _).trans (hΨ a ih)

/-- **Fold fusion, upper bound.** If the call of the monotone spec `Ψ` on the image of each
continuation lies below the image of the call of `Φ`, the fold of `Ψ` on the image of the
postcondition lies below the image of the fold of `Φ`. -/
theorem wpFold_le_apply_wpFold {l' : Type w'} [Preorder l'] (h : l → l') {Φ : OpSpec P l}
    {Ψ : OpSpec P l'} (hΨ : Ψ.Monotone) (H : ∀ a k, (Ψ a fun b => h (k b)) ≤ h (Φ a k))
    (x : FreeM P α) (post : α → l) :
    wpFold Ψ x (fun a => h (post a)) ≤ h (wpFold Φ x post) := by
  induction x with
  | pure x => exact le_rfl
  | lift_bind a r ih => exact (hΨ a ih).trans (H a _)

/-- Folding a lifted spec is lifting the fold of the original spec, with the postcondition read
through `ULift.down`. -/
@[simp]
theorem wpFold_ulift (Φ : OpSpec P l) (x : FreeM P α) (post : α → ULift.{w'} l) :
    wpFold Φ.ulift x post = ⟨wpFold Φ x fun a => (post a).down⟩ :=
  (wpFold_fusion ULift.up (fun _ _ => rfl) x fun a => (post a).down).symm

/-- The fold of a product spec is the pair of the folds of its components. This is fusion along
`Prod.fst` and along `Prod.snd`. -/
@[simp]
theorem wpFold_prod {l' : Type w'} (Φ : OpSpec P l) (Ψ : OpSpec P l') (x : FreeM P α)
    (post : α → l × l') :
    wpFold (Φ.prod Ψ) x post = (wpFold Φ x fun a => (post a).1, wpFold Ψ x fun a => (post a).2) :=
  Prod.ext (wpFold_fusion Prod.fst (fun _ _ => rfl) x post)
    (wpFold_fusion Prod.snd (fun _ _ => rfl) x post)

/-! ### Laws of a fold from laws of one call

A law that every call of a spec satisfies passes to its fold, by fusion along the map that states
the law.

* Constants: if every call maps the constant continuation `t` to `t`, the fold does too, by
  fusion along `fun _ => t` out of the one-point carrier (`wpFold_const`, `wpFold_const_le`). A
  call that commutes with adding `t` folds the same way, by fusion along `(t + ·)`
  (`wpFold_const_add`).
* Additivity: suppose that a call of `Φ` on a sum of continuations is a call of `Φ₁` plus a call
  of `Φ₂`. Then the fold splits in the same way, by fusion along `fun p => p.1 + p.2` from the
  product spec `Φ₁.prod Φ₂` (`wpFold_add`). With `Φ₁ = Φ₂ = Φ` this is linearity. The specs may
  differ: the expected-charge reading splits into itself and the integration spec. A call that is
  only superadditive or subadditive gives the matching inequality for the fold (`le_wpFold_add`,
  `wpFold_add_le`).
* Homogeneity: a call that commutes with scaling by `c` folds the same way, by fusion along
  `(c • ·)` (`wpFold_smul`). Scaling by an element of the carrier itself is the case
  `c • t = c * t`.

These laws hold over any carrier with the operation they mention. `PFunctor.OpSpec.lintegral`
(in `PolyFun/PFunctor/Free/Measure/Lintegral.lean`) instantiates them: its fold is additive and
homogeneous over discrete answers, and superadditive for all answer measures. -/

section Laws

variable {Φ : OpSpec P l}

/-- A spec whose every call maps the constant continuation `t` to `t` folds the constant
postcondition `t` to `t`. -/
theorem wpFold_const {t : l} (H : ∀ a, (Φ a fun _ => t) = t) (x : FreeM P α) :
    wpFold Φ x (fun _ => t) = t :=
  (wpFold_fusion (fun _ : Unit => t) (Φ := fun _ _ => ()) (fun a _ => (H a).symm) x
    fun _ => ()).symm

/-- A monotone spec whose every call maps the constant continuation `t` below `t` folds the
constant postcondition `t` below `t`. -/
theorem wpFold_const_le [Preorder l] (hΦ : Φ.Monotone) {t : l} (H : ∀ a, (Φ a fun _ => t) ≤ t)
    (x : FreeM P α) : wpFold Φ x (fun _ => t) ≤ t :=
  wpFold_le_apply_wpFold (fun _ : Unit => t) (Φ := fun _ _ => ()) hΦ (fun a _ => H a) x
    fun _ => ()

/-- A constant added to a postcondition passes through the fold of a spec whose every call
commutes with adding it. -/
theorem wpFold_const_add [Add l] {t : l} (H : ∀ a k, (Φ a fun b => t + k b) = t + Φ a k)
    (x : FreeM P α) (post : α → l) :
    wpFold Φ x (fun a => t + post a) = t + wpFold Φ x post :=
  (wpFold_fusion (t + ·) (fun a k => (H a k).symm) x post).symm

/-- **Additivity.** Suppose that every call of `Φ` on a sum of continuations is a call of `Φ₁`
plus a call of `Φ₂`. Then the fold of `Φ` on a sum of postconditions is the fold of `Φ₁` plus the
fold of `Φ₂`. With `Φ₁ = Φ₂ = Φ` this is linearity of the fold. -/
theorem wpFold_add [Add l] {Φ₁ Φ₂ : OpSpec P l}
    (H : ∀ a (f g : P.B a → l), (Φ a fun b => f b + g b) = Φ₁ a f + Φ₂ a g)
    (x : FreeM P α) (f g : α → l) :
    wpFold Φ x (fun a => f a + g a) = wpFold Φ₁ x f + wpFold Φ₂ x g := by
  simpa using (wpFold_fusion (fun p : l × l => p.1 + p.2) (Φ := Φ₁.prod Φ₂)
    (fun a k => (H a _ _).symm) x fun a => (f a, g a)).symm

/-- **Superadditivity.** Let `Φ` be monotone, and let every call of `Φ` on a sum of
continuations be at least a call of `Φ₁` plus a call of `Φ₂`. Then the same holds for the
folds. -/
theorem le_wpFold_add [Add l] [Preorder l] {Φ₁ Φ₂ : OpSpec P l} (hΦ : Φ.Monotone)
    (H : ∀ a (f g : P.B a → l), Φ₁ a f + Φ₂ a g ≤ Φ a fun b => f b + g b)
    (x : FreeM P α) (f g : α → l) :
    wpFold Φ₁ x f + wpFold Φ₂ x g ≤ wpFold Φ x fun a => f a + g a := by
  simpa using apply_wpFold_le_wpFold (fun p : l × l => p.1 + p.2) (Φ := Φ₁.prod Φ₂) hΦ
    (fun a k => H a _ _) x fun a => (f a, g a)

/-- **Subadditivity.** Let `Φ` be monotone, and let every call of `Φ` on a sum of continuations
be at most a call of `Φ₁` plus a call of `Φ₂`. Then the same holds for the folds. -/
theorem wpFold_add_le [Add l] [Preorder l] {Φ₁ Φ₂ : OpSpec P l} (hΦ : Φ.Monotone)
    (H : ∀ a (f g : P.B a → l), (Φ a fun b => f b + g b) ≤ Φ₁ a f + Φ₂ a g)
    (x : FreeM P α) (f g : α → l) :
    wpFold Φ x (fun a => f a + g a) ≤ wpFold Φ₁ x f + wpFold Φ₂ x g := by
  simpa using wpFold_le_apply_wpFold (fun p : l × l => p.1 + p.2) (Φ := Φ₁.prod Φ₂) hΦ
    (fun a k => H a _ _) x fun a => (f a, g a)

/-- **Homogeneity.** Scaling a postcondition by `c` scales the fold of a spec whose every call
commutes with scaling by `c`. -/
theorem wpFold_smul {M : Type*} [SMul M l] {c : M} (H : ∀ a k, (Φ a fun b => c • k b) = c • Φ a k)
    (x : FreeM P α) (post : α → l) :
    wpFold Φ x (fun a => c • post a) = c • wpFold Φ x post :=
  (wpFold_fusion (c • ·) (fun a k => (H a k).symm) x post).symm

end Laws

/-- Folding a spec over a program relabelled along a lens is folding the spec read through the
lens: a call at `a` is read by `Φ` at `f.toFunA a`, with each continuation read through
`f.toFunB a`. -/
theorem wpFold_mapLens {Q : PFunctor.{uA₂, uB₂}} (f : Lens P Q) (Φ : OpSpec Q l) (x : FreeM P α)
    (post : α → l) :
    wpFold Φ (x.mapLens f) post = wpFold (fun a k => Φ (f.toFunA a) (k ∘ f.toFunB a)) x post := by
  induction x with
  | pure a => rfl
  | lift_bind a r ih =>
    change Φ (f.toFunA a) (fun d => wpFold Φ ((r (f.toFunB a d)).mapLens f) post) = _
    simp only [ih]
    rfl

/-- Allowing fewer answers keeps a demonic postcondition. -/
theorem wpFold_demonicUnder_mono_allows {allows allows' : (a : P.A) → P.B a → Prop}
    (hle : ∀ a b, allows' a b → allows a b) {x : FreeM P α} {post : α → Prop}
    (h : wpFold (OpSpec.demonicUnder allows) x post) :
    wpFold (OpSpec.demonicUnder allows') x post := by
  induction x with
  | pure a => exact h
  | lift_bind a r ih => exact fun b hb => ih b (h b (hle a b hb))

/-- A postcondition that holds at every result holds under the demonic fold, whatever answers are
allowed. -/
theorem wpFold_demonicUnder_of_forall (allows : (a : P.A) → P.B a → Prop) {post : α → Prop}
    (h : ∀ r, post r) (x : FreeM P α) : wpFold (OpSpec.demonicUnder allows) x post := by
  induction x with
  | pure r => exact h r
  | lift_bind a r ih => exact fun b _ => ih b

/-- Demonic postconditions over the same program combine by conjunction. -/
theorem wpFold_demonicUnder_and {allows : (a : P.A) → P.B a → Prop} {x : FreeM P α}
    {post post' : α → Prop} :
    wpFold (OpSpec.demonicUnder allows) x (fun a => post a ∧ post' a) ↔
      wpFold (OpSpec.demonicUnder allows) x post ∧ wpFold (OpSpec.demonicUnder allows) x post' := by
  induction x with
  | pure a => exact Iff.rfl
  | lift_bind a r ih =>
    exact ⟨fun h => ⟨fun b hb => ((ih b).1 (h b hb)).1, fun b hb => ((ih b).1 (h b hb)).2⟩,
      fun h b hb => (ih b).2 ⟨h.1 b hb, h.2 b hb⟩⟩

/-! ## Reachable outputs under an operationalization -/

/-- Outputs reachable when each operation may return exactly the responses admitted by
`allows`. This is the set view of the angelic predicate transformer, not a generic
interpretation of `MonadAttach.CanReturn`. -/
def reachableUnder (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α) : Set α :=
  {result | x.wpFold (OpSpec.angelicUnder allows) (· = result)}

/-- Outputs reachable when every operation may return every typed response. -/
def reachable (x : FreeM P α) : Set α :=
  x.reachableUnder (fun _ _ => True)

@[simp]
theorem reachableUnder_pure (allows : (a : P.A) → P.B a → Prop) (result : α) :
    reachableUnder allows (pure result : FreeM P α) = {result} := by
  ext a
  simp [reachableUnder, eq_comm]

theorem reachableUnder_liftBind (allows : (a : P.A) → P.B a → Prop)
    (position : P.A) (next : P.B position → FreeM P α) :
    reachableUnder allows (FreeM.liftBind position next) =
      ⋃ direction ∈ {direction | allows position direction},
        reachableUnder allows (next direction) := by
  ext result
  simp only [reachableUnder, Set.mem_ofPred_eq, wpFold_liftBind,
    OpSpec.angelicUnder, Set.mem_iUnion, exists_prop]

@[simp]
theorem reachableUnder_lift (allows : (a : P.A) → P.B a → Prop)
    (position : P.A) :
    reachableUnder (α := no_index (P.B position)) allows (FreeM.lift position) =
      {direction | allows position direction} := by
  rw [FreeM.lift, reachableUnder_liftBind]
  ext direction
  simp

/-- The angelic fold is existential quantification over reachable outputs. -/
theorem wpFold_angelicUnder_iff_exists_reachable
    (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α) (post : α → Prop) :
    x.wpFold (OpSpec.angelicUnder allows) post ↔
      ∃ result ∈ x.reachableUnder allows, post result := by
  induction x with
  | pure result =>
      simp [reachableUnder]
  | lift_bind position next ih =>
      rw [wpFold_bind', wpFold_lift, ← FreeM.liftBind_eq, reachableUnder_liftBind]
      simp only [OpSpec.angelicUnder, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      grind

@[simp]
theorem reachableUnder_bind (allows : (a : P.A) → P.B a → Prop)
    (x : FreeM P α) (next : α → FreeM P β) :
    (x >>= next).reachableUnder allows =
      ⋃ result ∈ x.reachableUnder allows, (next result).reachableUnder allows := by
  ext result
  change wpFold (OpSpec.angelicUnder allows) (x >>= next) (· = result) ↔ _
  rw [wpFold_bind, wpFold_angelicUnder_iff_exists_reachable]
  simp only [Set.mem_iUnion, exists_prop]
  exact exists_congr fun a => and_congr_right fun _ => Iff.rfl

/-- Reachability through sequencing with independent result universes. -/
@[simp]
theorem reachableUnder_bind' {X : Type uX} {Y : Type uY}
    (allows : (a : P.A) → P.B a → Prop) (program : FreeM P X)
    (next : X → FreeM P Y) :
    (FreeM.bind program next).reachableUnder allows =
      ⋃ result ∈ program.reachableUnder allows, (next result).reachableUnder allows := by
  ext result
  change wpFold (OpSpec.angelicUnder allows) (program.bind next) (· = result) ↔ _
  rw [wpFold_bind', wpFold_angelicUnder_iff_exists_reachable]
  simp only [Set.mem_iUnion, exists_prop]
  exact exists_congr fun a => and_congr_right fun _ => Iff.rfl

theorem reachableUnder_mono {allows₁ allows₂ : (a : P.A) → P.B a → Prop}
    (h : ∀ position direction, allows₁ position direction → allows₂ position direction)
    (x : FreeM P α) : x.reachableUnder allows₁ ⊆ x.reachableUnder allows₂ := by
  intro result hresult
  induction x with
  | pure value => simpa using hresult
  | lift_bind position next ih =>
      rw [← FreeM.liftBind_eq, reachableUnder_liftBind] at hresult ⊢
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hresult ⊢
      obtain ⟨direction, hallowed, hchild⟩ := hresult
      exact ⟨direction, h position direction hallowed, ih direction hchild⟩

/-- Mapping leaf values maps the set of outputs reachable under the same responses. -/
@[simp]
theorem reachableUnder_map {X : Type uX} {Y : Type uY}
    (allows : (a : P.A) → P.B a → Prop) (function : X → Y)
    (program : FreeM P X) :
    (FreeM.map function program).reachableUnder allows =
      function '' program.reachableUnder allows := by
  rw [← FreeM.bind_pure_comp, reachableUnder_bind']
  ext result
  simp [Set.mem_image, eq_comm]

theorem reachableUnder_liftObj {X : Type uX}
    (allows : (a : P.A) → P.B a → Prop) (object : P.Obj X) :
    (FreeM.liftObj object).reachableUnder allows =
      object.2 '' {direction | allows object.1 direction} := by
  simp [FreeM.liftObj]

/-- Functor mapping preserves the admitted response policy and maps reachable results. -/
@[simp]
theorem reachableUnder_functorMap (allows : (a : P.A) → P.B a → Prop)
    (function : α → β) (program : FreeM P α) :
    (function <$> program).reachableUnder allows = function '' program.reachableUnder allows :=
  reachableUnder_map allows function program

/-- The values a relabelled program can return along the answers `allowsQ` of the target are those
the program can return along the answers that some admitted answer of the target is sent to. -/
theorem reachableUnder_mapLens {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q)
    (allowsQ : (a : Q.A) → Q.B a → Prop) (x : FreeM P α) :
    (x.mapLens l).reachableUnder allowsQ =
      x.reachableUnder fun a b => ∃ d, allowsQ (l.toFunA a) d ∧ l.toFunB a d = b := by
  ext result
  change wpFold _ _ _ ↔ wpFold _ _ _
  rw [wpFold_mapLens]
  refine iff_of_eq (congrArg (wpFold · x _) (funext₂ fun a k => propext ?_))
  exact ⟨fun ⟨d, hd, hk⟩ => ⟨_, ⟨d, hd, rfl⟩, hk⟩, fun ⟨_, ⟨d, hd, rfl⟩, hk⟩ => ⟨d, hd, hk⟩⟩

/-- A path is admitted when every direction on it is admitted at its operation. -/
def Path.AllowedUnder (allows : (a : P.A) → P.B a → Prop) :
    (x : FreeM P α) → Path x → Prop
  | .pure _, _ => True
  | .liftBind position next, ⟨direction, path⟩ =>
      allows position direction ∧ AllowedUnder allows (next direction) path

/-- The terminal path has no response constraints. -/
@[simp]
theorem Path.allowedUnder_pure (allows : (a : P.A) → P.B a → Prop)
    (value : α) (path : Path (pure value : FreeM P α)) :
    Path.AllowedUnder allows (pure value) path := trivial

/-- An admitted node path takes an admitted response and an admitted continuation path. -/
theorem Path.allowedUnder_liftBind (allows : (a : P.A) → P.B a → Prop)
    (position : P.A) (next : P.B position → FreeM P α)
    (direction : P.B position) (path : Path (next direction)) :
    Path.AllowedUnder allows (FreeM.liftBind position next) ⟨direction, path⟩ ↔
      allows position direction ∧ Path.AllowedUnder allows (next direction) path := Iff.rfl

/-- Reachability is witnessed by an admitted root-to-leaf path. -/
theorem mem_reachableUnder_iff_exists_path
    (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α) (result : α) :
    result ∈ x.reachableUnder allows ↔
      ∃ path : Path x, Path.AllowedUnder allows x path ∧ x.output path = result := by
  induction x with
  | pure value =>
      change (value = result) ↔
        ∃ path : Path (pure value : FreeM P α),
          Path.AllowedUnder allows (pure value) path ∧ value = result
      constructor
      · intro h
        exact ⟨⟨⟩, trivial, h⟩
      · rintro ⟨_, _, h⟩
        exact h
  | lift_bind position next ih =>
      rw [← FreeM.liftBind_eq, reachableUnder_liftBind]
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨direction, hallowed, hchild⟩
        obtain ⟨path, hpath, hresult⟩ := (ih direction).mp hchild
        exact ⟨⟨direction, path⟩, ⟨hallowed, hpath⟩, hresult⟩
      · rintro ⟨⟨direction, path⟩, ⟨hallowed, hpath⟩, hresult⟩
        exact ⟨direction, hallowed,
          (ih direction).mpr ⟨path, hpath, hresult⟩⟩

/-- Running the powerset handler gives the same reachable outputs. -/
theorem reachableUnder_eq_liftM
    {γ : Type uB} (allows : (a : P.A) → P.B a → Prop) (x : FreeM P γ) :
    x.reachableUnder allows =
      SetM.run (x.liftM (fun position =>
        ({direction | allows position direction} : SetM _))) := by
  induction x with
  | pure result =>
      rw [reachableUnder_pure]
      change {result} = SetM.run (pure result : SetM γ)
      rfl
  | lift_bind position next ih =>
      rw [← FreeM.liftBind_eq, reachableUnder_liftBind]
      change _ = ⋃ direction ∈ {direction | allows position direction},
        SetM.run ((next direction).liftM (fun position =>
          ({direction | allows position direction} : SetM _)))
      exact iSup_congr fun direction => iSup_congr fun _ => ih direction

/-- Full-response reachability agrees with the free tree's attachment predicate. -/
theorem reachable_eq_support (x : FreeM P α) :
    x.reachable = MonadAttach.support x := by
  induction x with
  | pure result => simp [reachable, reachableUnder_pure]
  | lift_bind position next ih =>
      rw [reachable, ← FreeM.liftBind_eq, reachableUnder_liftBind, support_liftBind]
      simp only [Set.ofPred_true, Set.biUnion_univ]
      exact iSup_congr fun direction => ih direction

theorem mem_reachable_iff_canReturn (x : FreeM P α) (result : α) :
    result ∈ x.reachable ↔ MonadAttach.CanReturn x result := by
  rw [reachable_eq_support]
  rfl

/-! ## Admitted-response leaf contracts -/

/-- Every leaf reachable by choosing admitted responses satisfies `accept`.

This is the relation-restricted demonic weakest precondition, not a termination
or progress assertion. In particular, a query with no admitted response
satisfies every leaf contract vacuously. -/
def LeavesSatisfyUnder (allows : (a : P.A) → P.B a → Prop) (accept : α → Prop) :
    FreeM P α → Prop :=
  fun program => wpFold (OpSpec.demonicUnder allows) program accept

@[simp]
theorem leavesSatisfyUnder_pure (allows : (a : P.A) → P.B a → Prop)
    (accept : α → Prop) (result : α) :
    (pure result : FreeM P α).LeavesSatisfyUnder allows accept ↔ accept result :=
  Iff.rfl

theorem leavesSatisfyUnder_liftBind (allows : (a : P.A) → P.B a → Prop)
    (accept : α → Prop) (position : P.A) (next : P.B position → FreeM P α) :
    (FreeM.liftBind position next).LeavesSatisfyUnder allows accept ↔
      ∀ direction, allows position direction →
        (next direction).LeavesSatisfyUnder allows accept :=
  Iff.rfl

/-- Weakening the required leaf predicate preserves whole-tree conformance. -/
theorem LeavesSatisfyUnder.mono {allows : (a : P.A) → P.B a → Prop}
    {accept accept' : α → Prop} (haccept : ∀ result, accept result → accept' result)
    {program : FreeM P α} (h : program.LeavesSatisfyUnder allows accept) :
    program.LeavesSatisfyUnder allows accept' :=
  wpFold_mono (OpSpec.demonicUnder_mono allows) program haccept h

/-- Mapping a function changes only the predicate imposed on returned leaves. -/
theorem leavesSatisfyUnder_map_iff (allows : (a : P.A) → P.B a → Prop)
    {X : Type uX} {Y : Type uY} (accept : Y → Prop) (function : X → Y)
    (program : FreeM P X) :
    (FreeM.map function program).LeavesSatisfyUnder allows accept ↔
      program.LeavesSatisfyUnder allows (accept ∘ function) := by
  induction program with
  | pure result => rfl
  | lift_bind position next ih =>
      change
        (∀ direction, allows position direction →
          (FreeM.map function (next direction)).LeavesSatisfyUnder allows accept) ↔
        ∀ direction, allows position direction →
          (next direction).LeavesSatisfyUnder allows (accept ∘ function)
      exact forall_congr' fun direction =>
        imp_congr_right fun _ => ih direction

/-- Whole-tree result conformance composes through monadic sequencing. -/
theorem leavesSatisfyUnder_bind_iff (allows : (a : P.A) → P.B a → Prop)
    {X : Type uX} {Y : Type uY} (accept : Y → Prop) (program : FreeM P X)
    (next : X → FreeM P Y) :
    (FreeM.bind program next).LeavesSatisfyUnder allows accept ↔
      program.LeavesSatisfyUnder allows
        (fun result => (next result).LeavesSatisfyUnder allows accept) := by
  induction program with
  | pure result => rfl
  | lift_bind position continuation ih =>
      change
        (∀ direction, allows position direction →
          (FreeM.bind (continuation direction) next).LeavesSatisfyUnder allows accept) ↔
        ∀ direction, allows position direction →
          (continuation direction).LeavesSatisfyUnder allows
            (fun result => (next result).LeavesSatisfyUnder allows accept)
      exact forall_congr' fun direction =>
        imp_congr_right fun _ => ih direction

/-- The relation-restricted demonic WP quantifies over the reachable outputs. -/
theorem leavesSatisfyUnder_iff_forall_reachable
    (allows : (a : P.A) → P.B a → Prop) (x : FreeM P α) (post : α → Prop) :
    x.LeavesSatisfyUnder allows post ↔
      ∀ result ∈ x.reachableUnder allows, post result := by
  induction x with
  | pure result =>
      simp [LeavesSatisfyUnder, reachableUnder]
  | lift_bind position next ih =>
      rw [← FreeM.liftBind_eq, leavesSatisfyUnder_liftBind, reachableUnder_liftBind]
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      grind

section FreeHandler

variable {Q : PFunctor.{uA₂, uB₂}} {α : Type uB}

/-- Interpreting a finite free program through leaf-conforming free handlers
preserves its admitted-response leaf contract.

Unlike the map and bind laws above, the program result type shares the source
interface's direction universe. This is exactly the homogeneous result
constraint of CSLib's `FreeM.liftM`; the target interface's position and
direction universes remain independent. -/
theorem leavesSatisfyUnder_liftM
    (handler : (position : P.A) → FreeM Q (P.B position))
    (outerAllows : (position : P.A) → P.B position → Prop)
    (innerAllows : (position : Q.A) → Q.B position → Prop)
    (accept : α → Prop)
    (hhandler : ∀ position,
      (handler position).LeavesSatisfyUnder innerAllows (outerAllows position))
    (program : FreeM P α)
    (hprogram : program.LeavesSatisfyUnder outerAllows accept) :
    (program.liftM handler).LeavesSatisfyUnder innerAllows accept := by
  induction program with
  | pure result => exact hprogram
  | lift_bind position next ih =>
      change
        (handler position >>= fun direction =>
          (next direction).liftM handler).LeavesSatisfyUnder innerAllows accept
      change
        (FreeM.bind (handler position)
          (fun direction => (next direction).liftM handler)).LeavesSatisfyUnder
          innerAllows accept
      rw [leavesSatisfyUnder_bind_iff]
      exact (hhandler position).mono fun direction hdirection =>
        ih direction (hprogram direction hdirection)

/-- A free handler whose admitted outputs respect the source response constraint
cannot introduce new reachable results. This is the operational counterpart of
`leavesSatisfyUnder_liftM`. -/
theorem reachableUnder_liftM_subset
    (handler : (position : P.A) → FreeM Q (P.B position))
    (outerAllows : (position : P.A) → P.B position → Prop)
    (innerAllows : (position : Q.A) → Q.B position → Prop)
    (hhandler : ∀ position,
      (handler position).LeavesSatisfyUnder innerAllows (outerAllows position))
    (program : FreeM P α) :
    (program.liftM handler).reachableUnder innerAllows ⊆
      program.reachableUnder outerAllows := by
  have hprogram : program.LeavesSatisfyUnder outerAllows
      (fun result => result ∈ program.reachableUnder outerAllows) :=
    (leavesSatisfyUnder_iff_forall_reachable outerAllows _ _).mpr
      (fun _ hresult => hresult)
  have hlift := leavesSatisfyUnder_liftM handler outerAllows innerAllows _
    hhandler program hprogram
  exact (leavesSatisfyUnder_iff_forall_reachable innerAllows _ _).mp hlift

/-- Interpreting free operations by free programs cannot create new leaf values. -/
theorem reachable_liftM_subset
    (handler : (position : P.A) → FreeM Q (P.B position))
    (program : FreeM P α) :
    (program.liftM handler).reachable ⊆ program.reachable :=
  reachableUnder_liftM_subset handler (fun _ _ => True) (fun _ _ => True)
    (by
      intro position
      exact (leavesSatisfyUnder_iff_forall_reachable _ _ _).mpr
        (fun _ _ => trivial)) program

/-! ### Folding after substitution -/

/-- Pull a specification of `Q` back along a handler that implements each operation of `P` by a
`Q`-program: a call at `position` is specified by the fold of `Φ` over its implementation. -/
def _root_.PFunctor.OpSpec.pullback (handler : (position : P.A) → FreeM Q (P.B position))
    (Φ : OpSpec Q l) : OpSpec P l :=
  fun position post => wpFold Φ (handler position) post

/-- Folding a specification over a substituted program is folding its pullback over the original
program. -/
theorem wpFold_liftM (handler : (position : P.A) → FreeM Q (P.B position)) (Φ : OpSpec Q l)
    (program : FreeM P α) (post : α → l) :
    wpFold Φ (program.liftM handler) post = wpFold (Φ.pullback handler) program post := by
  induction program with
  | pure result => rfl
  | lift_bind position next ih =>
      change wpFold Φ (handler position >>= fun direction => (next direction).liftM handler)
        post = _
      rw [wpFold_bind]
      exact congrArg (wpFold Φ (handler position)) (funext ih)

/-- **Transfer along a handler.** If, for every continuation, the fold of `Ψ` over each
implementation is below the spec `Φ` of its call, then folding `Ψ` over the substituted program is
below folding `Φ` over the original. Upper-bound readings, such as the worst-case charge, transfer
this way; budgets transfer through `FreeM.IsChargeBound.liftM`. -/
theorem wpFold_liftM_le [Preorder l] (handler : (position : P.A) → FreeM Q (P.B position))
    {Ψ : OpSpec Q l} {Φ : OpSpec P l} (hΦ : Φ.Monotone)
    (h : ∀ position (k : P.B position → l), wpFold Ψ (handler position) k ≤ Φ position k)
    (program : FreeM P α) (post : α → l) :
    wpFold Ψ (program.liftM handler) post ≤ wpFold Φ program post := by
  rw [wpFold_liftM]
  induction program with
  | pure result => exact le_rfl
  | lift_bind position next ih => exact (h position _).trans (hΦ position ih)

/-- **Transfer along a stateful handler.** If, for every continuation and every state, the fold
of `Ψ` over each implementation's run is below the spec `Φ` of its call at that state, then folding
`Ψ` over the run of the substituted program is below folding `Φ` over the program. -/
theorem wpFold_run_liftM_le [Preorder l] {σ : Type uB}
    (handler : (position : P.A) → StateT σ (FreeM Q) (P.B position)) {Ψ : OpSpec Q l}
    {Φ : OpSpec P (σ → l)} (hΨ : Ψ.Monotone)
    (h : ∀ position (k : P.B position → σ → l) state,
      wpFold Ψ ((handler position).run state) (fun z => k z.1 z.2) ≤ Φ position k state)
    (program : FreeM P α) (post : α → σ → l) (state : σ) :
    wpFold Ψ ((program.liftM handler).run state) (fun z => post z.1 z.2) ≤
      wpFold Φ program post state := by
  induction program generalizing state with
  | pure result => exact le_rfl
  | lift_bind position next ih =>
      change wpFold Ψ ((handler position >>= fun b => (next b).liftM handler).run state)
        (fun z => post z.1 z.2) ≤ _
      rw [StateT.run_bind]
      change wpFold Ψ (FreeM.bind ((handler position).run state)
        fun p : P.B position × σ => ((next p.1).liftM handler).run p.2)
        (fun z => post z.1 z.2) ≤ _
      rw [wpFold_bind']
      exact (wpFold_mono hΨ _ fun p : P.B position × σ => ih p.1 p.2).trans
        (h position (fun b s => wpFold Φ (next b) post s) state)

end FreeHandler

/-- Pullback is functorial: pulling back along two handlers in turn is pulling back along the
handler that interprets the first one's programs through the second. -/
theorem _root_.PFunctor.OpSpec.pullback_pullback {Q : PFunctor.{uA₂, uB}}
    {R : PFunctor.{uX, uY}} (first : (position : P.A) → FreeM Q (P.B position))
    (second : (position : Q.A) → FreeM R (Q.B position)) (Φ : OpSpec R l) :
    (Φ.pullback second).pullback first =
      Φ.pullback fun position => (first position).liftM second := by
  funext position post
  exact (wpFold_liftM second Φ (first position) post).symm

/-! ## Erasing calls with one answer -/

section AllowsLeft

variable {Q : PFunctor.{uA₂, uB}} {γ : Type uB}
  (handler : (a : (P + Q).A) → FreeM P ((P + Q).B a))
  (hinl : ∀ a, handler (.inl a) = FreeM.lift a)
  (hinr : ∀ a, ∃ b, handler (.inr a) = pure b ∧ ∀ b', b' = b)
  (allows : (a : P.A) → P.B a → Prop)

include hinl hinr in
/-- A demonic fold over a program over `P + Q`, with the answers of `allowsLeft allows`, is the
demonic fold over its interpretation by a handler that keeps the calls to `P` and answers each call
to `Q`, which has one answer, at once. -/
theorem wpFold_demonicUnder_allowsLeft (x : FreeM (P + Q : PFunctor.{max uA uA₂, uB}) γ)
    (post : γ → Prop) :
    wpFold (OpSpec.demonicUnder (allowsLeft allows)) x post ↔
      wpFold (OpSpec.demonicUnder allows) (x.liftM handler) post := by
  have hspec : OpSpec.pullback handler (OpSpec.demonicUnder allows) =
      OpSpec.demonicUnder (allowsLeft allows) := by
    funext a post
    cases a with
    | inl a =>
      change wpFold _ (handler (.inl a)) post = _
      rw [hinl]
      rfl
    | inr a =>
      obtain ⟨b, hb, hunique⟩ := hinr a
      change wpFold _ (handler (.inr a)) post = _
      rw [hb]
      exact propext ⟨fun h b' _ => by rwa [hunique b'], fun h => h b trivial⟩
  rw [wpFold_liftM, hspec]

include hinl hinr in
/-- The results that a program over `P + Q` can return along the answers of `allowsLeft allows`
are those that its interpretation by a handler that keeps the calls to `P` and answers each call to
`Q`, which has one answer, at once can return along the answers of `allows`. -/
theorem reachableUnder_allowsLeft (x : FreeM (P + Q : PFunctor.{max uA uA₂, uB}) γ) :
    x.reachableUnder (allowsLeft allows) = (x.liftM handler).reachableUnder allows := by
  have hspec : OpSpec.pullback handler (OpSpec.angelicUnder allows) =
      OpSpec.angelicUnder (allowsLeft allows) := by
    funext a post
    cases a with
    | inl a =>
      change wpFold _ (handler (.inl a)) post = _
      rw [hinl]
      rfl
    | inr a =>
      obtain ⟨b, hb, hunique⟩ := hinr a
      change wpFold _ (handler (.inr a)) post = _
      rw [hb]
      exact propext ⟨fun h => ⟨b, trivial, h⟩, fun ⟨b', _, h⟩ => by rwa [hunique b'] at h⟩
  ext result
  change wpFold _ _ _ ↔ wpFold _ _ _
  rw [wpFold_liftM, hspec]

end AllowsLeft

/-! ## The induced ordered monad algebra -/

/-- Every monotone per-operation spec over a complete lattice induces an ordered
monad algebra on `FreeM P`: the fold at the identity postcondition. -/
@[instance_reducible]
def _root_.PFunctor.OpSpec.toMAlgOrdered {l : Type v} [CompleteLattice l]
    (Φ : OpSpec P l) (hΦ : Φ.Monotone) : MAlgOrdered (FreeM P) l where
  μ x := wpFold Φ x id
  μ_pure _ := rfl
  μ_bind_mono f g hfg x := by
    rw [wpFold_bind, wpFold_bind]
    exact wpFold_mono hΦ x hfg

/-- The algebra induced by a per-operation spec sends a program with a mapped output to its
syntactic fold. -/
theorem toMAlgOrdered_μ_bind_pure {l : Type v} [CompleteLattice l]
    (Φ : OpSpec P l) (hΦ : Φ.Monotone) (x : FreeM P α) (post : α → l) :
    letI := Φ.toMAlgOrdered hΦ
    MAlgOrdered.μ (x >>= fun a => pure (post a)) = wpFold Φ x post := by
  change wpFold Φ (x >>= fun a => pure (post a)) id = _
  rw [wpFold_bind]
  rfl

/-! ## Coherence with the canonical support -/

section Support

open MonadAttach

variable {α : Type v}

/-- With every response admitted, the restricted leaf contract is the
canonical all-outputs judgment. -/
theorem leavesSatisfyUnder_all_iff_allOutputs (x : FreeM P α) (post : α → Prop) :
    x.LeavesSatisfyUnder (fun _ _ => True) post ↔ AllOutputs post x := by
  induction x with
  | pure x => simp
  | lift_bind a r ih =>
      rw [← FreeM.liftBind_eq, leavesSatisfyUnder_liftBind, allOutputs_liftBind]
      simp only [true_implies]
      exact forall_congr' fun b => ih b

/-- The demonic fold is the "always" judgment over the canonical support. -/
theorem wpFold_demonic_iff_allOutputs (x : FreeM P α) (post : α → Prop) :
    wpFold (OpSpec.demonic P) x post ↔ AllOutputs post x := by
  induction x with
  | pure x => simp
  | lift_bind a r ih =>
      rw [wpFold_bind', wpFold_lift, ← FreeM.liftBind_eq, allOutputs_liftBind]
      exact forall_congr' fun b => ih b

/-- The angelic fold is the "some output" judgment over the canonical support. -/
theorem wpFold_angelic_iff_someOutput (x : FreeM P α) (post : α → Prop) :
    wpFold (OpSpec.angelic P) x post ↔ SomeOutput post x := by
  induction x with
  | pure x => simp
  | lift_bind a r ih =>
      rw [wpFold_bind', wpFold_lift, ← FreeM.liftBind_eq, someOutput_liftBind]
      exact exists_congr fun b => ih b

/-- The demonic fold of a negated postcondition is the "never" judgment. -/
theorem wpFold_demonic_not_iff_noOutput (x : FreeM P α) (post : α → Prop) :
    wpFold (OpSpec.demonic P) x (fun a => ¬ post a) ↔ NoOutput post x :=
  wpFold_demonic_iff_allOutputs x fun a => ¬ post a

end Support

end FreeM

end PFunctor
