/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.Control.Monad.Algebra.Relational

/-!
# Relational monad-algebra canaries

Identity-algebra examples check that `simp` evaluates corner rules of `rwpExc`, and an example
over abstract monads checks that `simp` rewrites a relational bind under `StrictBind`. These
tests are intentionally independent of any downstream probability or cryptography instance.
-/

@[expose] public section

namespace PolyFunTest.MonadAlgebraRelational

open MAlgRelOrdered

noncomputable local instance instIdRel : MAlgRelOrdered Id Id Prop where
  rwp x y post := post x y
  rwp_pure _ _ _ := rfl
  rwp_mono hpost := hpost _ _
  rwp_bind_le _ _ _ _ _ := le_rfl

local instance instAnchoredId : Anchored Id Id Prop where
  rwp_pure_left _ _ _ := rfl
  rwp_pure_right _ _ _ := rfl

section HonestRelationalExceptions

/-! `rwpExc` keeps success and failure apart, where the `exceptTLeft` / `exceptTRight` lifts
collapse failure to `⊥`. -/

/-- Both sides succeed: the postcondition is read at the two `ok` branches. -/
example : rwpExc (m₁ := Id) (m₂ := Id) (ε₁ := Unit) (ε₂ := Unit)
    (pure 2) (pure 3) (fun ea eb => ea = Except.ok 2 ∧ eb = Except.ok 3) :=
  by simp

/-- A thrown exception is *recorded*, not collapsed. Under the lossy `ExceptT` lifts this
postcondition would be unreachable; here it is just the `error`/`ok` corner. -/
example (e : Unit) : rwpExc (m₁ := Id) (m₂ := Id) (ε₂ := Unit)
    (ExceptT.mk (pure (Except.error e)) : ExceptT Unit Id Nat) (pure 3)
    (fun ea eb => ea = Except.error e ∧ eb = Except.ok 3) :=
  by simp

end HonestRelationalExceptions

section Automation

/-! The relational simp set is thin by design: `MAlgRelOrdered`'s composition axiom is
an *inequality*, so the derived structural rules cannot be rewrite rules. `StrictBind`
is precisely what makes bind an equation that `simp` can use. -/

/-- Abstract computations force this proof to use the new `relWP_bind` simp attribute;
core's `pure_bind` rule cannot solve the goal first. -/
example {m₁ m₂ : Type → Type} {l : Type} [Monad m₁] [Monad m₂] [Preorder l]
    [MAlgRelOrdered m₁ m₂ l] [StrictBind m₁ m₂ l]
    {α β γ δ : Type} (x : m₁ α) (y : m₂ β) (f : α → m₁ γ) (g : β → m₂ δ)
    (post : γ → δ → l) :
    RelWP (x >>= f) (y >>= g) post =
      RelWP x y (fun a b => RelWP (f a) (g b) post) := by
  simp

end Automation

end PolyFunTest.MonadAlgebraRelational
