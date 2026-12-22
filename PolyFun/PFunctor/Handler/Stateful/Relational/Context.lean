/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.WP.Context
public import PolyFun.PFunctor.Handler.Stateful.Relational

/-!
# Relating stateful runs that share a prefix or a context

Two stateful handlers `h₁ : Stateful m₁ S₁ P` and `h₂ : Stateful m₂ S₂ P` answer the same
interface `P` with different state types. Suppose that each query, run from states related by
`R : S₁ → S₂ → Prop`, returns equal answers in related states. This is the per-query hypothesis
of `Stateful.relWP_run`. Then two programs that differ only after a common part can be related
by relating their differing parts.

`Stateful.relWP_run_bind_congr` relates `p >>= f₁` and `p >>= f₂`. The shared prefix `p` is run
in lockstep with equal answers, and each pair of continuations `f₁ b` and `f₂ b` is related from
every pair of related states under an arbitrary postcondition. The continuations may return
values of different types.

`Stateful.relWP_run_plug` relates `ctx.plug r₁` and `ctx.plug r₂` for a one-hole context `ctx`
(`FreeM.Context`). Along every answer the two programs agree outside the hole, and the holes are
related. It follows from the bind form, because plugging is sequencing
(`FreeM.Context.plug_eq_withHole_bind`).

Both statements hold in every `MAlgRelOrdered m₁ m₂ Prop` and use only its `pure`, monotonicity
and `bind` rules. For lawful monads the bind form is `Stateful.relWP_run` on the prefix followed by
the `bind` rule. The induction here needs no monad laws. The per-query hypothesis is not derived
from a general reflexivity rule: an algebra need not relate a program to itself by equality. The
coupling reading is `Stateful.prEvent_run_bind_le_add_prEvent_bad` in
`PolyFun.PFunctor.Handler.Stateful.Relational.Measure`.
-/

public section

universe w₁ w₂ uA

namespace PFunctor
namespace Handler
namespace Stateful

open MAlgRelOrdered

variable {m₁ : Type → Type w₁} {m₂ : Type → Type w₂} [Monad m₁] [Monad m₂]
variable {P : PFunctor.{uA, 0}} {S₁ S₂ : Type}

/-- **Relational lift past a shared prefix.** Suppose that each query, run from related states,
returns equal answers in related states. Suppose also that for every value `b`, the
continuations `f₁ b` and `f₂ b` run from related states satisfy `Q`. Then `p >>= f₁` and
`p >>= f₂` run from related states satisfy `Q`. -/
theorem relWP_run_bind_congr [MAlgRelOrdered m₁ m₂ Prop]
    (h₁ : Stateful m₁ S₁ P) (h₂ : Stateful m₂ S₂ P) (R : S₁ → S₂ → Prop)
    (step : ∀ (q : P.A) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ →
      RelWP ((h₁ q).run s₁) ((h₂ q).run s₂) (fun r₁ r₂ => r₁.1 = r₂.1 ∧ R r₁.2 r₂.2))
    {β α₁ α₂ : Type} {Q : α₁ × S₁ → α₂ × S₂ → Prop} (p : FreeM P β)
    {f₁ : β → FreeM P α₁} {f₂ : β → FreeM P α₂}
    (hf : ∀ (b : β) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ →
      RelWP (h₁.run (f₁ b) s₁) (h₂.run (f₂ b) s₂) Q)
    (s₁ : S₁) (s₂ : S₂) (hs : R s₁ s₂) :
    RelWP (h₁.run (p >>= f₁) s₁) (h₂.run (p >>= f₂) s₂) Q := by
  induction p generalizing s₁ s₂ with
  | pure b => exact hf b s₁ s₂ hs
  | lift_bind q k ih =>
    change RelWP (h₁.run (FreeM.liftBind q fun a => k a >>= f₁) s₁)
      (h₂.run (FreeM.liftBind q fun a => k a >>= f₂) s₂) Q
    rw [run_liftBind, run_liftBind]
    refine relWP_bind_le (l := Prop) _ _ _ _ _
      (relWP_mono (l := Prop) _ _ ?_ (step q s₁ s₂ hs))
    rintro ⟨a, t₁⟩ ⟨_, t₂⟩ ⟨rfl, hR⟩
    exact ih a t₁ t₂ hR

/-- **Relational lift through a context.** Suppose that each query, run from related states,
returns equal answers in related states, and that `Q` holds for equal values in related states.
If the holes `r₁` and `r₂` run from related states satisfy `Q`, then so do `ctx.plug r₁` and
`ctx.plug r₂`. -/
theorem relWP_run_plug [MAlgRelOrdered m₁ m₂ Prop] [∀ a, DecidableEq (P.B a)]
    (h₁ : Stateful m₁ S₁ P) (h₂ : Stateful m₂ S₂ P) (R : S₁ → S₂ → Prop)
    (step : ∀ (q : P.A) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ →
      RelWP ((h₁ q).run s₁) ((h₂ q).run s₂) (fun r₁ r₂ => r₁.1 = r₂.1 ∧ R r₁.2 r₂.2))
    {α : Type} {Q : α × S₁ → α × S₂ → Prop}
    (hQ : ∀ (a : α) (t₁ : S₁) (t₂ : S₂), R t₁ t₂ → Q (a, t₁) (a, t₂))
    (ctx : FreeM.Context P α) {r₁ r₂ : FreeM P α}
    (hr : ∀ (s₁ : S₁) (s₂ : S₂), R s₁ s₂ → RelWP (h₁.run r₁ s₁) (h₂.run r₂ s₂) Q)
    (s₁ : S₁) (s₂ : S₂) (hs : R s₁ s₂) :
    RelWP (h₁.run (ctx.plug r₁) s₁) (h₂.run (ctx.plug r₂) s₂) Q := by
  rw [FreeM.Context.plug_eq_withHole_bind, FreeM.Context.plug_eq_withHole_bind]
  refine relWP_run_bind_congr h₁ h₂ R step ctx.withHole ?_ s₁ s₂ hs
  rintro (_ | a) t₁ t₂ hR
  · exact hr t₁ t₂ hR
  · change RelWP (pure (a, t₁) : m₁ _) (pure (a, t₂) : m₂ _) Q
    rw [relWP_pure]
    exact hQ a t₁ t₂ hR

end Stateful
end Handler
end PFunctor
