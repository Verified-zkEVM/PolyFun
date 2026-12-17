/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.WP
public import PolyFun.PFunctor.Free.Support
public import PolyFun.PFunctor.Handler.Free
public import PolyFun.Control.Monad.Algebra.WP
public import PolyFun.Control.Monad.Support.WP
public import PolyFun.Control.Monad.Hom.WP

/-!
# Free programs as core weakest-precondition monads

A core `WPMonad` structure on `FreeM P` lets `vcgen` generate verification conditions for
Hoare triples about free programs. This file constructs two interpretations for local use.
The support readings have their own scoped instances in `PolyFun/PFunctor/Free/Do.lean`.

* **syntactically**, from a per-operation spec `Φ : OpSpec P l`: the `wp` of `OpSpec.toWPMonad` is
  the fold `wpFold Φ`, built with `WP.ofApply` (`OpSpec.toWP`). It is also the interpretation of
  the ordered algebra `OpSpec.toMAlgOrdered` (`OpSpec.toWPMonad_toMAlgOrdered`);
* **through a handler** `s : Handler n P` into a monad already carrying a `WPMonad`:
  `FreeM.wpMonadOfHandler s` is the interpretation transported along `FreeM.liftMHom s`, and its
  `wp` is the target's `wp` of the interpreted program.

Both are exact (`ExactWPMonad`) whenever their source is: the syntactic one always, the handler
one when the target's interpretation is exact. Exactness makes the syntactic interpretation sound
on the order duals as well: `OpSpec.toUpperWPMonad` is the same interpretation over `lᵒᵈ`, whose
triples state upper bounds on the fold.

Take programs whose values lie in the universe of their answers. By the free monad's universal
property, an exact interpretation of them is `liftM` of the transformers of its single calls into
core's predicate-transformer monad. Conversely, every such `liftM` is exact
(`FreeM.exactWPMonad_iff_trans_eq_liftM`). Under `OpSpec.toWPMonad Φ hΦ` the call `FreeM.lift a`
applies `Φ a`, so the interpretation is `liftM` of the spec. The fold states the same
interpretation for values in every universe.

In terms of specs: an interpretation specifies each call by the weakest precondition of
`FreeM.lift a`, the spec `OpSpec.ofHandler (Handler.id P)`. The fold of that spec is a lower bound
for any interpretation (`FreeM.wpFold_ofHandler_id_le_wp`), with equality exactly for the exact
ones (`FreeM.exactWPMonad_iff_wp_eq_wpFold_ofHandler_id`). The exact interpretations are therefore
the folds of specs, each the fold of exactly one, which is monotone
(`FreeM.exactWPMonad_iff_existsUnique_wpFold`).

`wpFold_le_wp_liftM` is the soundness of per-operation specs against a handler stated over any
core `WPMonad`; it needs only the inequational `bind` law. `wpFold_eq_wp_liftM` is its exact
counterpart when the target is exact and each spec equals the weakest precondition of its
handled call. Under the demonic reading of the target's support, a spec that the handler
validates gives a postcondition for every possible output (`allOutputs_liftM_of_wpFold`).

Every handler has a spec under the interpretation of its target: `OpSpec.ofHandler s` specifies a
call by the weakest precondition of the handler's step. For a handler into `StateT σ m`, core's
`StateT` reading makes it a spec over assertions `σ → l` that reads each call from the state before
the call. Over an exact interpretation of `m`, its fold is exactly the weakest precondition of the
run through the handler (`wp_run_liftM_eq_wpFold`). Under an expectation reading of `m`, this
computes the expectation of a run whose answer distributions depend on the state. A lazily sampled
random oracle that replays the answers in its cache is an example.

## Main definitions

* `PFunctor.OpSpec.toWP`, `PFunctor.OpSpec.toWPMonad`: the interpretation of `FreeM P` whose
  `wp` is the fold of a monotone spec.
* `PFunctor.OpSpec.toUpperWPMonad`: the same interpretation over the order dual, whose triples
  state upper bounds on the fold.
* `PFunctor.FreeM.wpMonadOfHandler`: the interpretation through a handler into a monad with a
  core `WPMonad`.
* `PFunctor.OpSpec.ofHandler`: the spec of a handler under the interpretation of its target, with
  its monotonicity `PFunctor.OpSpec.ofHandler_mono`.

## Main statements

* `PFunctor.OpSpec.toWP_wp`, `PFunctor.OpSpec.toWPMonad_wp`: the `wp` of a spec's interpretation
  is its fold.
* `PFunctor.OpSpec.toWPMonad_toMAlgOrdered`: a spec's interpretation is the interpretation of the
  ordered algebra it induces.
* `PFunctor.FreeM.exactWPMonad_iff_trans_eq_liftM`: an interpretation of free programs is exact
  exactly when it is `liftM` of the transformers of its single calls.
* `PFunctor.FreeM.wpFold_le_wp_liftM`: specs that lower-bound the handler's `wp` at every
  operation give a fold below the `wp` of the interpreted program.
* `PFunctor.FreeM.wpFold_eq_wp_liftM`: if the target interpretation and operation specs are
  exact, the fold equals the interpreted weakest precondition.
* `PFunctor.FreeM.allOutputs_liftM_of_wpFold`: if the handler validates the spec and the fold
  holds, every output of the interpreted program satisfies the postcondition.
* `PFunctor.FreeM.wpFold_ofHandler_le_wp_liftM`, `PFunctor.FreeM.wpFold_ofHandler_eq_wp_liftM`:
  the fold of a handler's spec is a lower bound for the weakest precondition of the interpreted
  program, and equals it over an exact interpretation of the target.
* `PFunctor.FreeM.wpFold_ofHandler_id_le_wp`: the fold of an interpretation's own spec is a lower
  bound for it.
* `PFunctor.FreeM.exactWPMonad_iff_wp_eq_wpFold_ofHandler_id`: the bound is an equation exactly
  when the interpretation is exact.
* `PFunctor.FreeM.exactWPMonad_iff_existsUnique_wpFold`: the exact interpretations are the folds of
  specs, each the fold of exactly one. That spec is the interpretation's own
  (`PFunctor.OpSpec.eq_ofHandler_id_of_wp_eq_wpFold`), and it is monotone
  (`PFunctor.OpSpec.monotone_of_wp_eq_wpFold`).
* `PFunctor.OpSpec.ofHandler_id_toWPMonad`: a monotone spec with assertions in the universe of the
  answers is the spec of its own interpretation.
* `PFunctor.FreeM.wp_run_liftM_eq_wpFold`: over an exact interpretation of `m`, the weakest
  precondition of a program run from a state through a handler into `StateT σ m` is the fold of the
  handler's spec, at that state.
-/

@[expose] public section

universe uA uB v w z

open Std.WP

namespace PFunctor

variable {P : PFunctor.{uA, uB}}

namespace OpSpec

variable {l : Type v} [CompleteLattice l]

/-- The predicate-transformer interpretation of `FreeM P α` induced by a monotone per-operation
spec. The weakest precondition of a program is the fold of the spec over it, and the empty
exception postcondition plays no part. -/
@[instance_reducible]
def toWP (Φ : OpSpec P l) (hΦ : Φ.Monotone) (α : Type v) : WP (FreeM P α) α l EStack⟨⟩ :=
  WP.ofApply (fun x post _ => FreeM.wpFold Φ x post)
    fun x _ _ _ _ hpost _ => FreeM.wpFold_mono hΦ x hpost

/-- The value of the spec's transformer. Not `@[simp]`, like `toWPMonad_wp`. -/
theorem toWP_wp (Φ : OpSpec P l) (hΦ : Φ.Monotone) {α : Type v} (x : FreeM P α) (post : α → l)
    (epost : EStack⟨⟩) :
    (Φ.toWP hΦ α).wp x post epost = FreeM.wpFold Φ x post :=
  WP.ofApply_wp _ _ x post epost

/-- The core interpretation of free programs induced by a monotone per-operation spec, whose
weakest precondition is the fold of the spec (`toWPMonad_wp`). Not an instance. -/
@[instance_reducible]
def toWPMonad (Φ : OpSpec P l) (hΦ : Φ.Monotone) : WPMonad (FreeM P) l EStack⟨⟩ where
  toLawfulMonad := inferInstance
  toWP := Φ.toWP hΦ
  pure_le_wp_pure a post epost := Lean.Order.PartialOrder.rel_of_eq <| by
    rw [toWP_wp, FreeM.wpFold_pure]
  bind_le_wp_bind x f post epost := Lean.Order.PartialOrder.rel_of_eq <| by
    simp only [toWP_wp]
    exact (FreeM.wpFold_bind Φ x f post).symm

/-- Its `wp` is the syntactic fold. Not `@[simp]`: core's `wp` is the normal form, driven by the
exact equations of `ExactWPMonad`. -/
theorem toWPMonad_wp (Φ : OpSpec P l) (hΦ : Φ.Monotone) {α : Type v} (x : FreeM P α) (post : α → l)
    (epost : EStack⟨⟩) :
    ((Φ.toWPMonad hΦ).toWP α).wp x post epost = FreeM.wpFold Φ x post :=
  toWP_wp Φ hΦ x post epost

/-- An interpretation of free programs whose weakest preconditions are the fold of a spec is
exact: the fold distributes over `pure` and `bind`. The values of the programs and the assertions
may lie in any universes. -/
theorem _root_.PFunctor.FreeM.exactWPMonad_of_wp_eq_wpFold {l : Type z} [CompleteLattice l]
    [WPMonad (FreeM.{v, uA, uB} P) l EStack⟨⟩] (Φ : OpSpec P l)
    (h : ∀ {α : Type v} (x : FreeM P α) (post : α → l) (epost : EStack⟨⟩),
      wp x post epost = FreeM.wpFold Φ x post) :
    ExactWPMonad (FreeM P) l EStack⟨⟩ :=
  ExactWPMonad.of_eq (fun a post epost => by rw [h, FreeM.wpFold_pure])
    fun x f post epost => by simp only [h, FreeM.wpFold_bind]

/-- The syntactic interpretation is exact. -/
instance instExactWPMonadToWPMonad (Φ : OpSpec P l) (hΦ : Φ.Monotone) :
    @ExactWPMonad (FreeM P) l EStack⟨⟩ _ _ _ (Φ.toWPMonad hΦ) :=
  letI := Φ.toWPMonad hΦ
  FreeM.exactWPMonad_of_wp_eq_wpFold Φ (toWPMonad_wp Φ hΦ)

/-- The interpretation of a spec is the interpretation of the ordered algebra it induces. -/
theorem toWPMonad_toMAlgOrdered (Φ : OpSpec P l) (hΦ : Φ.Monotone) :
    @MAlgOrdered.toWPMonad (FreeM P) l _ _ (Φ.toMAlgOrdered hΦ) _ = Φ.toWPMonad hΦ :=
  WPMonad.ext fun _ =>
    WP.ofApply_congr fun x post _ => FreeM.toMAlgOrdered_μ_bind_pure Φ hΦ x post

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

/-! ## Exactness by the universal property

The free monad's universal property determines an exact interpretation by its single calls. At
the universe of the answers, a monad morphism out of `FreeM P` is `liftM` of its values on the
programs `FreeM.lift a`. An exact interpretation is a monad morphism into core's
predicate-transformer monad (`ExactWPMonad.isMonadHom`), and `liftM` into that monad is exact
(`isMonadHom_liftM`, `ExactWPMonad.of_isMonadHom`). For `OpSpec.toWPMonad Φ hΦ` the transformer of
the call `FreeM.lift a` applies `Φ a` (`toWPMonad_wp`, `wpFold_lift`), so its interpretation is
`liftM` of the spec. -/

section UniversalProperty

variable {Pred : Type v} {EPred : Type z} [Lean.Order.CompleteLattice Pred]
  [Lean.Order.CompleteLattice EPred]

/-- **Exact interpretations are `liftM` of their single calls.** Let the values of free programs
lie in the universe of their answers. An interpretation of them is exact exactly when it interprets
every program by `liftM` of one handler, which sends an operation `a` to the transformer of
`FreeM.lift a`. -/
theorem exactWPMonad_iff_trans_eq_liftM [WPMonad (FreeM P) Pred EPred] :
    ExactWPMonad (FreeM P) Pred EPred ↔
      ∀ {α : Type uB} (x : FreeM P α),
        WP.trans x = x.liftM fun a => WP.trans (FreeM.lift (P := P) a) := by
  refine ⟨fun _ α x => ?_, fun h => ExactWPMonad.of_isMonadHom ?_⟩
  · calc WP.trans x = WP.trans (x.liftM FreeM.lift) := by rw [FreeM.liftM_lift_eq_self]
      _ = x.liftM fun a => WP.trans (FreeM.lift (P := P) a) :=
        ExactWPMonad.isMonadHom.map_pfunctorFreeMLiftM FreeM.lift x
  · refine Cslib.IsMonadHom.mk' (fun a => ?_) fun x f => ?_
    · rw [h, FreeM.liftM_pure]
    · rw [h (x >>= f), h x, FreeM.liftM_bind]
      congr 1
      exact funext fun a => (h (f a)).symm

end UniversalProperty

section Soundness

variable {n : Type uB → Type w} [Monad n]

/-- The spec of a handler under the interpretation of its target: a call at `a` is specified by
the weakest precondition of the handler's step `s a`. -/
noncomputable def _root_.PFunctor.OpSpec.ofHandler {l : Type v} [Assertion l]
    [WPMonad n l EStack⟨⟩] (s : Handler n P) : OpSpec P l :=
  fun a k => wp (s a) k Lean.Order.bot

variable {l : Type v} [CompleteLattice l] [WPMonad n l EStack⟨⟩] {α : Type uB}

/-- The spec of a handler at one call, as the weakest precondition of its step. -/
@[simp]
theorem _root_.PFunctor.OpSpec.ofHandler_apply (s : Handler n P) (a : P.A) (k : P.B a → l) :
    OpSpec.ofHandler s a k = wp (s a) k Lean.Order.bot :=
  rfl

/-- The spec of a handler is monotone in its continuation. -/
theorem _root_.PFunctor.OpSpec.ofHandler_mono (s : Handler n P) :
    (OpSpec.ofHandler (l := l) s).Monotone :=
  fun a _ _ hk => WP.wp_monotone_post (x := s a) (eposts := Lean.Order.bot) hk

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

/-- **The fold of a handler's spec is a lower bound** for the weakest precondition of the
interpreted program, over any core `WPMonad` of the target. Over an exact one it is an equation
(`wpFold_ofHandler_eq_wp_liftM`). -/
theorem wpFold_ofHandler_le_wp_liftM (s : Handler n P) (x : FreeM P α) (post : α → l) :
    wpFold (OpSpec.ofHandler s) x post ≤ wp (x.liftM s) post Lean.Order.bot :=
  wpFold_le_wp_liftM s (fun _ _ => le_rfl) x post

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

/-- **The fold of a handler's spec**, over an exact core interpretation of the target, is the
weakest precondition of the interpreted program. -/
theorem wpFold_ofHandler_eq_wp_liftM [ExactWPMonad n l EStack⟨⟩] (s : Handler n P)
    (x : FreeM P α) (post : α → l) :
    wpFold (OpSpec.ofHandler s) x post = wp (x.liftM s) post Lean.Order.bot :=
  wpFold_eq_wp_liftM s (fun _ _ => rfl) x post

end Soundness

/-! ## Classification by per-operation specs

An interpretation of free programs specifies a call by the weakest precondition of the program
that makes it. This is the spec of the identity handler, `OpSpec.ofHandler (Handler.id P)`. Its
fold is a lower bound for the interpretation (`wpFold_ofHandler_id_le_wp`), and the bound is an
equation exactly when the interpretation is exact (`exactWPMonad_iff_wp_eq_wpFold_ofHandler_id`).
If the weakest preconditions of an interpretation are the fold of any spec, the spec is this one
(`OpSpec.eq_ofHandler_id_of_wp_eq_wpFold`), and it is monotone. So the exact interpretations are
the folds of specs, each the fold of exactly one (`exactWPMonad_iff_existsUnique_wpFold`).

The spec of an interpretation reads the call `FreeM.lift a`, whose value is an answer. These
statements are therefore about programs with values in the universe of the answers. The assertions
may lie in any universe, except in `OpSpec.ofHandler_id_toWPMonad`: `OpSpec.toWPMonad` interprets
programs with values in the universe of its assertions.

The statements compare weakest preconditions. They do not compare `WPMonad` structures: core's
`WP` stores its transformer a second time in the field `wpTrans`, so two structures with the same
weakest preconditions can differ. -/

section Classification

section

variable {l : Type v} [CompleteLattice l] [WPMonad (FreeM P) l EStack⟨⟩] {α : Type uB}

/-- **The fold of an interpretation's own spec is a lower bound for it.** The spec reads a call
by the weakest precondition of `FreeM.lift a`. The bound uses only the inequational laws of a core
`WPMonad`: it is `wpFold_ofHandler_le_wp_liftM` at the identity handler. -/
theorem wpFold_ofHandler_id_le_wp (x : FreeM P α) (post : α → l) :
    wpFold (OpSpec.ofHandler (Handler.id P)) x post ≤ wp x post Lean.Order.bot :=
  (wpFold_ofHandler_le_wp_liftM (l := l) (Handler.id P) x post).trans_eq <| by rw [liftM_id]

/-- An exact interpretation is the fold of its own spec. -/
theorem wp_eq_wpFold_ofHandler_id [ExactWPMonad (FreeM P) l EStack⟨⟩] (x : FreeM P α)
    (post : α → l) (epost : EStack⟨⟩) :
    wp x post epost = wpFold (OpSpec.ofHandler (Handler.id P)) x post := by
  rw [wpFold_ofHandler_eq_wp_liftM, liftM_id]

/-- **Exactness is equality with the fold.** An interpretation of free programs is exact exactly
when its weakest preconditions equal the fold of its own spec, which bounds them from below
(`wpFold_ofHandler_id_le_wp`). -/
theorem exactWPMonad_iff_wp_eq_wpFold_ofHandler_id :
    ExactWPMonad (FreeM P) l EStack⟨⟩ ↔
      ∀ {α : Type uB} (x : FreeM P α) (post : α → l) (epost : EStack⟨⟩),
        wp x post epost = wpFold (OpSpec.ofHandler (Handler.id P)) x post :=
  ⟨fun _ _ x post epost => wp_eq_wpFold_ofHandler_id x post epost,
    exactWPMonad_of_wp_eq_wpFold _⟩

/-- **The spec of a fold is determined.** If the weakest preconditions of an interpretation are the
fold of a spec, the spec reads a call by the weakest precondition of `FreeM.lift a`. -/
theorem _root_.PFunctor.OpSpec.eq_ofHandler_id_of_wp_eq_wpFold {Φ : OpSpec P l}
    (h : ∀ {α : Type uB} (x : FreeM P α) (post : α → l) (epost : EStack⟨⟩),
      wp x post epost = wpFold Φ x post) :
    Φ = OpSpec.ofHandler (Handler.id P) := by
  funext a k
  rw [OpSpec.ofHandler_apply, Handler.id_apply, h, wpFold_lift]

/-- A spec whose fold gives the weakest preconditions of an interpretation is monotone. -/
theorem _root_.PFunctor.OpSpec.monotone_of_wp_eq_wpFold {Φ : OpSpec P l}
    (h : ∀ {α : Type uB} (x : FreeM P α) (post : α → l) (epost : EStack⟨⟩),
      wp x post epost = wpFold Φ x post) :
    Φ.Monotone := by
  rw [OpSpec.eq_ofHandler_id_of_wp_eq_wpFold h]
  exact OpSpec.ofHandler_mono _

/-- **Classification of the exact interpretations.** An interpretation of free programs is exact
exactly when its weakest preconditions are the fold of a per-operation spec. The spec is unique,
`OpSpec.ofHandler (Handler.id P)`, and monotone (`OpSpec.monotone_of_wp_eq_wpFold`). -/
theorem exactWPMonad_iff_existsUnique_wpFold :
    ExactWPMonad (FreeM P) l EStack⟨⟩ ↔
      ∃! Φ : OpSpec P l, ∀ {α : Type uB} (x : FreeM P α) (post : α → l) (epost : EStack⟨⟩),
        wp x post epost = wpFold Φ x post :=
  ⟨fun _ => ⟨OpSpec.ofHandler (Handler.id P), fun x post epost =>
      wp_eq_wpFold_ofHandler_id x post epost,
      fun _ hΦ => OpSpec.eq_ofHandler_id_of_wp_eq_wpFold hΦ⟩,
    fun ⟨Φ, hΦ, _⟩ => exactWPMonad_of_wp_eq_wpFold Φ hΦ⟩

end

/-- **Every monotone spec is the spec of an exact interpretation**, its own: under
`OpSpec.toWPMonad Φ hΦ` the call at `a` has weakest precondition `Φ a`. The assertions lie in the
universe of the answers, where `OpSpec.toWPMonad` interprets the calls. -/
theorem _root_.PFunctor.OpSpec.ofHandler_id_toWPMonad {l : Type uB} [CompleteLattice l]
    (Φ : OpSpec P l) (hΦ : Φ.Monotone) :
    letI := Φ.toWPMonad hΦ
    OpSpec.ofHandler (Handler.id P) = Φ := by
  funext a k
  exact (OpSpec.toWPMonad_wp Φ hΦ (FreeM.lift a) k Lean.Order.bot).trans (wpFold_lift Φ a k)

end Classification

/-! ## Stateful handlers

Core reads `StateT σ m` over assertions `σ → l` through the interpretation of `m`, and
`StateT.wp_apply_eq` gives the value of `wp x post eposts` at a state `s` as the weakest
precondition of `x.run s`. For a handler `h` into `StateT σ m`, `OpSpec.ofHandler h` therefore
specifies a call at `a` from state `s` by the weakest precondition of `(h a).run s`. Under an
expectation reading of `m`, it integrates the continuation against the joint law of the answer and
the next state, which depends on `s`. For a lazily sampled random oracle, the state is the cache.
Core's reading of `StateT σ m` is exact when the interpretation of `m` is
(`ExactWPMonad.instStateT`), and then `wpFold_ofHandler_eq_wp_liftM` applies to it. -/

section Stateful

variable {m : Type uB → Type w} [Monad m] {σ : Type uB} {l : Type v} [CompleteLattice l]
  [WPMonad m l EStack⟨⟩] [ExactWPMonad m l EStack⟨⟩] {α : Type uB}

/-- **The stateful reading.** Let the interpretation of the base monad be exact. Then the weakest
precondition of a program run from `s` through a stateful handler is the fold of the handler's spec
at `s`, under core's `StateT` reading. `OpSpec.ofHandler_apply` and `StateT.wp_apply_eq`
compute that spec at a call from a state.

`wpFold_run_liftM_le` is an inequality of the same shape over a free base monad and any preorder.
When the base monad has the reading `OpSpec.toWPMonad Ψ` of its spec `Ψ`, the hypothesis of that
theorem bounds `OpSpec.ofHandler h` from above. -/
theorem wp_run_liftM_eq_wpFold (h : Handler.Stateful m σ P) (x : FreeM P α)
    (post : α → σ → l) (s : σ) :
    wp ((x.liftM h).run s) (fun z => post z.1 z.2) Lean.Order.bot =
      wpFold (OpSpec.ofHandler h) x post s := by
  rw [wpFold_ofHandler_eq_wp_liftM, StateT.wp_apply_eq]

end Stateful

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
