/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.Uses
public import Mathlib.Data.Set.Finite.Lattice

/-!
# A finitely branching term uses finitely many heads

Over a binding signature whose constructors have finitely many arguments, a term is a finite tree,
so it uses finitely many heads (`Term.heads_finite`). A program over the calls of a term can then
be restricted to a finite interface, the calls the term makes.

## Main statements

* `IPFunctor.ScopedSignature.Term.heads_finite`: a finitely branching term uses finitely many
  heads.
-/

public section

universe u v w

namespace IPFunctor.ScopedSignature.Term

variable {S : Type u} {σ : ScopedSignature.{u, v, w} S}

/-- A term over a signature whose constructors have finitely many arguments uses finitely many
heads. -/
theorem heads_finite [∀ {a} (op : σ.Op a), Finite (σ.Arg op)] {Γ : List S} {a : S}
    (t : σ.Term Γ a) : t.heads.Finite := by
  induction t using Term.inductionOn with
  | hvar Γ a x => exact Set.finite_empty
  | hnode Γ a op args ih => exact (Set.finite_iUnion ih).insert _

end IPFunctor.ScopedSignature.Term
