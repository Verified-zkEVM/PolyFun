/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Std.WP

/-!
# Building core interpretations, and core's judgments at an explicit one

Core's `WP` stores an interpretation as a predicate transformer for each program. `WP.ofApply`
builds an interpretation from the function computing each weakest precondition and the proof that
it is monotone, in the shape of core's `PredTrans.apply_mono`. It is the one place where PolyFun
constructs a predicate transformer, and `WP.ofApply_wp` is the only lemma that reads one by
unfolding it. Each interpretation built on it states its own value lemma through `WP.ofApply_wp`,
and proofs about the interpretation rewrite with that value lemma.

Core's `WPMonad` states its soundness laws as structure fields. PolyFun cites them through the
lemmas `WPMonad.le_wp_pure`, `WPMonad.wp_wp_le_wp_bind`, and `WPMonad.wp_le_wp_map`.

Core's `Triple`, `WPConjunctive`, and `LawfulWPMonadAttach` take their interpretation as an
instance-implicit argument, and so do their constructors and projections. Some interpretations
are constructions rather than instances, such as `MAlgOrdered.toWP α` or
`MonadAttach.toWPMonadDemonic`. A proof about one of them cannot build or project these structures
directly: `⟨h⟩` and `h.le_wp` search for the interpretation again, and instance search does not
find a construction. The judgment lemmas here take the interpretation as an explicit argument,
which a goal or a hypothesis determines by unification. Each states its judgment through
`inst.wp`. They are candidates for core and use its namespaces under `Std.WP`.

## Main definitions

* `WP.ofApply`: the interpretation whose weakest precondition is a given monotone function.

## Main statements

* `WP.ofApply_wp`: the value of `WP.ofApply`.
* `WP.ofApply_congr`, `WPMonad.ext`: interpretations with the same values are equal.
* `WPMonad.le_wp_pure`, `WPMonad.wp_wp_le_wp_bind`, `WPMonad.wp_le_wp_map`: core's soundness laws
  for `pure`, `bind`, and `map`.
* `Std.WP.WP.triple_iff`, `Std.WP.WP.triple_of_le_wp`: core's `Triple` at an explicit
  interpretation.
* `Std.WP.WP.wpConjunctive_iff`: conjunctivity at a program.
* `Std.WP.WPMonad.lawfulWPMonadAttach_iff`: soundness with respect to lawful attachment.

## Implementation notes

`WP.ofApply`, `WPMonad.le_wp_pure` and its siblings are PolyFun's own names, in the root
namespace rather than core's `Std.WP`. A change in how core builds a predicate transformer or
states the soundness laws then changes the proofs in this file and leaves their statements, and
the interpretations built on them, as they are.

The body of `WP.ofApply` is exposed, so an importing module can still unfold an interpretation
built on it to its value. Proofs in PolyFun rewrite with the value lemmas instead, which keeps them
independent of how core represents a predicate transformer.
-/

public section

universe u v w w' z

namespace Std.WP

open Lean.Order

namespace WP

variable {Prog : Type u} {Value : Type v} {Pred : Type w} {EPred : Type w'} [Assertion Pred]
  [Assertion EPred]

/-- `Triple.iff` at an explicit interpretation: a triple is an entailment of the weakest
precondition. Upstream candidate. -/
theorem triple_iff (inst : WP Prog Value Pred EPred) {x : Prog} {pre : Pred}
    {post : Value → Pred} {epost : EPred} :
    (letI := inst; Triple x pre post epost) ↔ pre ⊑ inst.wp x post epost :=
  letI := inst
  Triple.iff

/-- `Triple.intro` at an explicit interpretation. Upstream candidate. -/
theorem triple_of_le_wp (inst : WP Prog Value Pred EPred) {x : Prog} {pre : Pred}
    {post : Value → Pred} {epost : EPred} (h : pre ⊑ inst.wp x post epost) :
    letI := inst; Triple x pre post epost :=
  (triple_iff inst).mpr h

/-- Conjunctivity at a program, at an explicit interpretation: the meet of two weakest
preconditions lies below the weakest precondition of the meets. Upstream candidate. -/
theorem wpConjunctive_iff (inst : WP Prog Value Pred EPred) (x : Prog) :
    (letI := inst; WPConjunctive x) ↔
      ∀ (Q₁ Q₂ : Value → Pred) (E₁ E₂ : EPred),
        meet (inst.wp x Q₁ E₁) (inst.wp x Q₂ E₂) ⊑ inst.wp x (meet Q₁ Q₂) (meet E₁ E₂) :=
  letI := inst
  ⟨fun h => h.wp_meet_wp_le, fun h => ⟨h⟩⟩

end WP

namespace WPMonad

variable {m : Type u → Type v} {Pred : Type w} {EPred : Type z} [Monad m] [MonadAttach m]
  [LawfulMonadAttach m] [Assertion Pred] [Assertion EPred]

/-- Soundness with respect to lawful attachment, at an explicit interpretation: a postcondition
that the weakest precondition proves holds at every value the program can return. Upstream
candidate. -/
theorem lawfulWPMonadAttach_iff (inst : WPMonad m Pred EPred) :
    (letI := inst; LawfulWPMonadAttach m Pred EPred) ↔
      ∀ {α : Type u} {x : m α} {P : α → Prop} {a : α}, MonadAttach.CanReturn x a →
        top ⊑ (inst.toWP α).wp x (fun a => ⌜P a⌝) top → P a :=
  letI := inst
  ⟨fun h => h.of_canReturn_wp, fun h => ⟨h⟩⟩

end WPMonad

end Std.WP

/-! ## Building an interpretation from a monotone function -/

namespace WP

open Lean.Order

variable {Prog : Type u} {Value : Type v} {Pred : Type w} {EPred : Type w'}
  [Lean.Order.CompleteLattice Pred] [Lean.Order.CompleteLattice EPred]

/-- The interpretation whose weakest precondition of `x` is `apply x`. The hypothesis
`apply_mono` says that each `apply x` is monotone in both postconditions, in the shape of core's
`PredTrans.apply_mono`. Not an instance. -/
@[expose, instance_reducible]
def ofApply (apply : Prog → (Value → Pred) → EPred → Pred)
    (apply_mono : ∀ (x : Prog) {post post' : Value → Pred} {epost epost' : EPred},
      post ⊑ post' → epost ⊑ epost' → apply x post epost ⊑ apply x post' epost') :
    Std.WP.WP Prog Value Pred EPred where
  trans x := ⟨apply x⟩
  trans_monotone x _ _ _ _ hepost hpost := apply_mono x hpost hepost

/-- The weakest precondition of `WP.ofApply apply apply_mono` is `apply`. Not `@[simp]`: each
interpretation built on `WP.ofApply` states its own value lemma through this one. -/
theorem ofApply_wp (apply : Prog → (Value → Pred) → EPred → Pred)
    (apply_mono : ∀ (x : Prog) {post post' : Value → Pred} {epost epost' : EPred},
      post ⊑ post' → epost ⊑ epost' → apply x post epost ⊑ apply x post' epost')
    (x : Prog) (post : Value → Pred) (epost : EPred) :
    (ofApply apply apply_mono).wp x post epost = apply x post epost :=
  (rfl)

/-- Interpretations built from functions with the same values are equal. -/
theorem ofApply_congr {apply apply' : Prog → (Value → Pred) → EPred → Pred}
    {apply_mono : ∀ (x : Prog) {post post' : Value → Pred} {epost epost' : EPred},
      post ⊑ post' → epost ⊑ epost' → apply x post epost ⊑ apply x post' epost'}
    {apply_mono' : ∀ (x : Prog) {post post' : Value → Pred} {epost epost' : EPred},
      post ⊑ post' → epost ⊑ epost' → apply' x post epost ⊑ apply' x post' epost'}
    (h : ∀ x post epost, apply x post epost = apply' x post epost) :
    ofApply apply apply_mono = ofApply apply' apply_mono' := by
  obtain rfl : apply = apply' := funext fun x => funext fun post => funext (h x post)
  rfl

end WP

/-! ## Core's soundness laws -/

namespace WPMonad

open Lean.Order Std.WP

variable {m : Type u → Type v} {Pred : Type w} {EPred : Type w'} [Monad m]
  [Lean.Order.CompleteLattice Pred] [Lean.Order.CompleteLattice EPred]

/-- Two weakest-precondition monads with the same interpretation at every result type are equal:
the soundness laws are propositions. -/
theorem ext {inst₁ inst₂ : Std.WP.WPMonad m Pred EPred} (h : ∀ α, inst₁.toWP α = inst₂.toWP α) :
    inst₁ = inst₂ := by
  cases inst₁
  cases inst₂
  congr
  exact funext h

variable [Std.WP.WPMonad m Pred EPred] {α β : Type u}

/-- Soundness for `pure`: the postcondition at `a` entails the weakest precondition of
`pure a`. -/
theorem le_wp_pure (a : α) (post : α → Pred) (epost : EPred) :
    post a ⊑ wp (pure a : m α) post epost :=
  Std.WP.WPMonad.pure_le_wp_pure a post epost

/-- Soundness for `bind`: the weakest precondition of `x` against those of the continuations
entails the weakest precondition of `x >>= f`. -/
theorem wp_wp_le_wp_bind (x : m α) (f : α → m β) (post : β → Pred) (epost : EPred) :
    wp x (fun a => wp (f a) post epost) epost ⊑ wp (x >>= f) post epost :=
  Std.WP.WPMonad.bind_le_wp_bind x f post epost

/-- Soundness for `map`: the weakest precondition of `x` against the postcondition composed with
`f` entails the weakest precondition of `f <$> x`. -/
theorem wp_le_wp_map (f : α → β) (x : m α) (post : β → Pred) (epost : EPred) :
    wp x (fun a => post (f a)) epost ⊑ wp (f <$> x) post epost :=
  Std.WP.WPMonad.map_le_wp_map f x post epost

end WPMonad
