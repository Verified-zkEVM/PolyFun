/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.Syntax
public import PolyFun.IPFunctor.Scoped.UsesFinite

/-!
# The operations and primitives a term of D uses

A term of D is a tree of constructors, and the heads it uses (`Term.heads`) include its calls and
its primitive operations. `Tm.queries t` is the set of operations of the effect signature that `t`
calls, and `Tm.prims t` the set of primitive operations that `t` applies, each given with its
arities as `⟨a, b, p⟩` for `p : B.Prim a b`. A term calls finitely
many operations (`Tm.queries_finite`). An argument of a constructor uses only what the
constructor's term uses (`Tm.queries_arg_subset`, `Tm.prims_arg_subset`), and an application of a
primitive applies it (`Tm.mem_prims_prim`), so a hypothesis on the calls or the primitives of a
term holds of its subterms.

## Main definitions

* `IPFunctor.CostD.Tm.queries`: the operations a term calls.
* `IPFunctor.CostD.Tm.prims`: the primitive operations a term applies.

## Main statements

* `IPFunctor.CostD.Tm.queries_finite`: a term calls finitely many operations.
* `IPFunctor.CostD.Tm.queries_arg_subset`, `IPFunctor.CostD.Tm.prims_arg_subset`: an argument of
  a constructor uses only what the constructor's term uses.
* `IPFunctor.CostD.Tm.mem_prims_prim`: an application of a primitive applies it.
-/

public section

universe u

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature

variable {B : Ground.{u}} {E : Effect B}

/-! ## The operations a term calls -/

/-- The operation of a call constructor. -/
@[expose] def QueryOp.op : {a : Ty B.G} → QueryOp E a → E.E
  | _, .query e => e

/-- The head of the calls of `e`. -/
@[expose] def queryHead (e : E.E) : (signature E).Head :=
  ⟨(E.cod e).toTy, .inr (.query e)⟩

/-- The operation of a head, if it is a call. -/
@[expose] def headQuery : (signature E).Head → Option E.E
  | ⟨_, .inl _⟩ => none
  | ⟨_, .inr q⟩ => some q.op

theorem queryHead_injective : Function.Injective (queryHead (E := E)) := fun _ _ h =>
  Option.some_injective _ (congrArg headQuery h)

/-- The operations a term calls. -/
@[expose] def Tm.queries {Γ : List (Ty B.G)} {a : Ty B.G} (t : Tm E Γ a) : Set E.E :=
  queryHead ⁻¹' t.heads

/-- The constructors of D have finitely many arguments, listed by `Fin`. -/
instance Tm.instFintypeArg {a : Ty B.G} (op : (signature E).Op a) :
    Fintype ((signature E).Arg op) := by
  rcases op with op | op
  · exact inferInstanceAs (Fintype (Fin op.arity))
  · exact inferInstanceAs (Fintype (Fin 1))

/-- A term calls finitely many operations. -/
theorem Tm.queries_finite {Γ : List (Ty B.G)} {a : Ty B.G} (t : Tm E Γ a) : t.queries.Finite :=
  t.heads_finite.preimage queryHead_injective.injOn

/-- An argument of a constructor calls only operations that the constructor's term calls. -/
theorem Tm.queries_arg_subset {Γ : List (Ty B.G)} {a : Ty B.G} (op : (signature E).Op a)
    (args : (p : (signature E).Arg op) →
      Tm E ((signature E).binders op p ++ Γ) ((signature E).sort op p))
    (p : (signature E).Arg op) : (args p).queries ⊆ Tm.queries (Term.node op args) :=
  fun _ he => Term.heads_subset_heads_node op args p he

/-! ## The primitives a term applies -/

/-- The head of the applications of a primitive operation `p : B.Prim a b`, given with its
arities. -/
@[expose] def primHead (p : Σ a b : FOTy B.G, B.Prim a b) : (signature E).Head :=
  ⟨p.2.1.toTy, .inl (.prim p.2.2)⟩

/-- The primitive operations a term applies, each with its arities. -/
@[expose] def Tm.prims {Γ : List (Ty B.G)} {a : Ty B.G} (t : Tm E Γ a) :
    Set (Σ a b : FOTy B.G, B.Prim a b) :=
  primHead ⁻¹' t.heads

/-- An argument of a constructor applies only primitives that the constructor's term applies. -/
theorem Tm.prims_arg_subset {Γ : List (Ty B.G)} {a : Ty B.G} (op : (signature E).Op a)
    (args : (p : (signature E).Arg op) →
      Tm E ((signature E).binders op p ++ Γ) ((signature E).sort op p))
    (p : (signature E).Arg op) : (args p).prims ⊆ Tm.prims (Term.node op args) :=
  fun _ hp => Term.heads_subset_heads_node op args p hp

/-- An application of a primitive applies it. -/
theorem Tm.mem_prims_prim {Γ : List (Ty B.G)} {a b : FOTy B.G} (p : B.Prim a b)
    (x : Tm E Γ a.toTy) : ⟨a, b, p⟩ ∈ (Tm.prim p x).prims :=
  Term.mem_heads_node_self (σ := signature E) (.inl (.prim p)) fun _ => x

end IPFunctor.CostD
