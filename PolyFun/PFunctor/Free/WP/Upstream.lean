/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.WP
public import PolyFun.PFunctor.Free.Support
public import PolyFun.Control.Monad.Algebra.WP
public import PolyFun.Control.Monad.Support.WP
public import PolyFun.Control.Monad.Hom.WP

/-!
# Free programs as core weakest-precondition monads

A core `WPMonad` structure on `FreeM P` lets `vcgen` generate verification conditions for
Hoare triples about free programs. This file constructs two interpretations for local use.
The support readings have their own scoped instances in `PolyFun/PFunctor/Free/Do.lean`.

* **syntactically**, from a per-operation spec `Φ : OpSpec P l`: `OpSpec.toWPMonad` is the
  ordered algebra `OpSpec.toMAlgOrdered` seen through `MAlgOrdered.toWPMonad`, and its `wp` is the
  fold `wpFold Φ`;
* **through a handler** `s : Handler n P` into a monad already carrying a `WPMonad`:
  `FreeM.wpMonadOfHandler s` is the interpretation transported along `FreeM.liftMHom s`, and its
  `wp` is the target's `wp` of the interpreted program.

Both are exact (`ExactWPMonad`) whenever their source is: the syntactic one always, the handler
one when the target's interpretation is exact. Exactness makes the syntactic interpretation sound
on the order duals as well: `OpSpec.toUpperWPMonad` is the same interpretation over `lᵒᵈ`, whose
triples state upper bounds on the fold.

`wpFold_le_wp_liftM` is the soundness of per-operation specs against a handler stated over any
core `WPMonad`; it needs only the inequational `bind` law. `wpFold_eq_wp_liftM` is its exact
counterpart when the target is exact and each spec equals the weakest precondition of its
handled call. Under the demonic reading of the target's support, a spec that the handler
validates gives a postcondition for every possible output (`allOutputs_liftM_of_wpFold`).

## Main definitions

* `PFunctor.OpSpec.toWPMonad`: the interpretation of `FreeM P` whose `wp` is the fold of a
  monotone spec.
* `PFunctor.OpSpec.toUpperWPMonad`: the same interpretation over the order dual, whose triples
  state upper bounds on the fold.
* `PFunctor.FreeM.wpMonadOfHandler`: the interpretation through a handler into a monad with a
  core `WPMonad`.

## Main statements

* `PFunctor.FreeM.wpFold_le_wp_liftM`: specs that lower-bound the handler's `wp` at every
  operation give a fold below the `wp` of the interpreted program.
* `PFunctor.FreeM.wpFold_eq_wp_liftM`: if the target interpretation and operation specs are
  exact, the fold equals the interpreted weakest precondition.
* `PFunctor.FreeM.allOutputs_liftM_of_wpFold`: if the handler validates the spec and the fold
  holds, every output of the interpreted program satisfies the postcondition.
-/

@[expose] public section

universe uA uB v w z

open Std.WP

namespace PFunctor

variable {P : PFunctor.{uA, uB}}

namespace OpSpec

variable {l : Type v} [CompleteLattice l]

/-- The core interpretation of free programs induced by a monotone per-operation spec. -/
@[instance_reducible]
def toWPMonad (Φ : OpSpec P l) (hΦ : Φ.Monotone) : WPMonad (FreeM P) l EStack⟨⟩ :=
  letI := Φ.toMAlgOrdered hΦ
  MAlgOrdered.toWPMonad

/-- Its `wp` is the syntactic fold. -/
theorem toWPMonad_wp (Φ : OpSpec P l) (hΦ : Φ.Monotone) {α : Type v} (x : FreeM P α) (post : α → l)
    (epost : EStack⟨⟩) :
    ((Φ.toWPMonad hΦ).toWP α).wp x post epost = FreeM.wpFold Φ x post :=
  letI := Φ.toMAlgOrdered hΦ
  (MAlgOrdered.toWPMonad_wp x post epost).trans (FreeM.toMAlgOrdered_μ_bind_pure Φ hΦ x post)

/-- The syntactic interpretation is exact. -/
instance instExactWPMonadToWPMonad (Φ : OpSpec P l) (hΦ : Φ.Monotone) :
    @ExactWPMonad (FreeM P) l EStack⟨⟩ _ _ _ (Φ.toWPMonad hΦ) :=
  letI := Φ.toMAlgOrdered hΦ
  MAlgOrdered.instExactWPMonadToWPMonad

/-- The upper-bound reading of a monotone per-operation spec: the syntactic interpretation over
the order duals (`ExactWPMonad.dual`). Its triple `⦃ toDual t ⦄ x ⦃ post ⦄` states that the fold
of `Φ` over `x`, with leaf values `ofDual ∘ post`, is at most `t`. -/
@[instance_reducible]
def toUpperWPMonad (Φ : OpSpec P l) (hΦ : Φ.Monotone) : WPMonad (FreeM P) lᵒᵈ EStack⟨⟩ᵒᵈ :=
  letI := Φ.toWPMonad hΦ
  ExactWPMonad.dual

/-- The upper-bound reading's `wp` is the fold, read in the dual order. -/
theorem toUpperWPMonad_wp (Φ : OpSpec P l) (hΦ : Φ.Monotone) {α : Type v} (x : FreeM P α)
    (post : α → lᵒᵈ) (epost : EStack⟨⟩ᵒᵈ) :
    ((Φ.toUpperWPMonad hΦ).toWP α).wp x post epost =
      OrderDual.toDual (FreeM.wpFold Φ x fun a => OrderDual.ofDual (post a)) :=
  letI := Φ.toWPMonad hΦ
  (ExactWPMonad.dual_wp x post epost).trans (congrArg OrderDual.toDual (toWPMonad_wp Φ hΦ x _ _))

/-- The upper-bound reading is exact. -/
instance instExactWPMonadToUpperWPMonad (Φ : OpSpec P l) (hΦ : Φ.Monotone) :
    @ExactWPMonad (FreeM P) lᵒᵈ EStack⟨⟩ᵒᵈ _ _ _ (Φ.toUpperWPMonad hΦ) :=
  letI := Φ.toWPMonad hΦ
  ExactWPMonad.instDual

end OpSpec

namespace FreeM

section Handler

variable {n : Type uB → Type w} [Monad n] {Pred : Type v} {EPred : Type z}
  [Assertion Pred] [Assertion EPred]

/-- Interpret free programs through a handler into a monad with a core `WPMonad` structure. -/
@[instance_reducible]
def wpMonadOfHandler [WPMonad n Pred EPred] (s : Handler n P) : WPMonad (FreeM P) Pred EPred :=
  (FreeM.liftMHom s).transportWPMonad

/-- The transported `wp` is the target's `wp` of the interpreted program. -/
theorem wpMonadOfHandler_wp [WPMonad n Pred EPred] (s : Handler n P) {α : Type uB}
    (x : FreeM P α) (post : α → Pred) (epost : EPred) :
    ((wpMonadOfHandler s).toWP α).wp x post epost = wp (x.liftM s) post epost :=
  MonadHom.transportWP_wp _ x post epost

/-- Interpretation through a handler into an exact interpretation is exact. -/
instance instExactWPMonadWpMonadOfHandler [WPMonad n Pred EPred] [ExactWPMonad n Pred EPred]
    (s : Handler n P) : @ExactWPMonad (FreeM P) Pred EPred _ _ _ (wpMonadOfHandler s) :=
  MonadHom.instExactWPMonadTransportWPMonad _

end Handler

section Soundness

variable {n : Type uB → Type w} [Monad n] {l : Type uB} [CompleteLattice l]
  [WPMonad n l EStack⟨⟩] {α : Type uB}

/-- **Soundness of per-operation specs against a handler**, over any core `WPMonad`: specs that
lower-bound the handler's `wp` at every operation give a syntactic `wp` lower-bounding the
semantic `wp` of the interpreted program. -/
theorem wpFold_le_wp_liftM {Φ : OpSpec P l} (s : Handler n P)
    (h : ∀ (a : P.A) (k : P.B a → l), Φ a k ≤ wp (s a) k Lean.Order.bot)
    (x : FreeM P α) (post : α → l) :
    wpFold Φ x post ≤ wp (x.liftM s) post Lean.Order.bot := by
  induction x with
  | pure x =>
    rw [wpFold_pure, FreeM.liftM_pure]
    exact WPMonad.le_wp_pure x post Lean.Order.bot
  | lift_bind a r ih =>
    change Φ a (fun b => wpFold Φ (r b) post) ≤
      wp (((FreeM.lift a).bind r).liftM s) post Lean.Order.bot
    rw [bind_eq_bind, FreeM.liftM_lift_bind]
    calc Φ a (fun b => wpFold Φ (r b) post)
        ≤ wp (s a) (fun b => wpFold Φ (r b) post) Lean.Order.bot := h a _
      _ ≤ wp (s a) (fun b => wp ((r b).liftM s) post Lean.Order.bot) Lean.Order.bot :=
          WP.wp_monotone_post (x := s a) (eposts := Lean.Order.bot) fun b => ih b
      _ ≤ wp (s a >>= fun b => (r b).liftM s) post Lean.Order.bot :=
          WPMonad.wp_wp_le_wp_bind (s a) _ post Lean.Order.bot

/-- **Exact per-operation specs give the semantic wp exactly**, over an exact core
interpretation of the target. -/
theorem wpFold_eq_wp_liftM [ExactWPMonad n l EStack⟨⟩] {Φ : OpSpec P l} (s : Handler n P)
    (h : ∀ (a : P.A) (k : P.B a → l), Φ a k = wp (s a) k Lean.Order.bot)
    (x : FreeM P α) (post : α → l) :
    wpFold Φ x post = wp (x.liftM s) post Lean.Order.bot := by
  induction x with
  | pure x => rw [wpFold_pure, FreeM.liftM_pure, ExactWPMonad.wp_pure]
  | lift_bind a r ih =>
    change Φ a (fun b => wpFold Φ (r b) post) =
      wp (((FreeM.lift a).bind r).liftM s) post Lean.Order.bot
    rw [bind_eq_bind, FreeM.liftM_lift_bind, ExactWPMonad.wp_bind, h a]
    exact congrArg (fun k => wp (s a) k Lean.Order.bot) (funext fun b => ih b)

end Soundness

/-! ## Support of the interpreted program

Over the demonic reading of the target's support (`MonadAttach.toWPMonadDemonic`), the
soundness theorem turns a syntactic fold into a guarantee about every output the interpreted
program can return. The carrier is `Prop`, so these live at the ground direction universe. -/

section SemanticSupport

open MonadAttach

variable {Q : PFunctor.{uA, 0}} {n : Type → Type w}
  [Monad n] [LawfulMonad n] [MonadAttach n] [LawfulMonadAttach n] {α : Type}

/-- **Specs discharge support facts about the interpreted program.** A per-operation spec
that each handled operation validates for all its outputs turns a syntactic fold into a
guarantee about every output the interpreted program can return. -/
theorem allOutputs_liftM_of_wpFold {Φ : OpSpec Q Prop} (s : Handler n Q)
    (h : ∀ (a : Q.A) (k : Q.B a → Prop), Φ a k → AllOutputs k (s a))
    (x : FreeM Q α) (post : α → Prop) (hx : wpFold Φ x post) :
    AllOutputs post (x.liftM s) := by
  let := toWPMonadDemonic (m := n)
  have hle := wpFold_le_wp_liftM (n := n) s (fun a k hk => by
    rw [toWPMonadDemonic_wp]
    exact h a k hk) x post hx
  rwa [toWPMonadDemonic_wp] at hle

/-- The demonic fold at the *canonical* spec already implies the interpreted guarantee, for
every handler: a postcondition that holds at every typed response holds at every output of the
handled operation. The handler's type alone therefore validates the canonical spec. The theorem
says nothing about which responses the handler can produce. -/
theorem allOutputs_liftM_of_allOutputs (s : Handler n Q)
    (x : FreeM Q α) (post : α → Prop) (hx : AllOutputs post x) :
    AllOutputs post (x.liftM s) :=
  allOutputs_liftM_of_wpFold s (fun _ _ hk b _ => hk b) x post
    ((wpFold_demonic_iff_allOutputs x post).mpr hx)

end SemanticSupport

end FreeM

end PFunctor
