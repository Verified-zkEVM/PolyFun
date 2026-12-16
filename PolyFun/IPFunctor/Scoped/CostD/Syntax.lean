/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/

module

public import PolyFun.IPFunctor.Scoped.Sum

/-!
# Syntax of the cost language D

D is a typed call-by-value λ-calculus with ground data, primitive operations, bounded iteration
and the calls of an interface. Its cost model is that of the weak call-by-value λ-calculus of
Forster, Kunze and Roth [FKR20]: time is the number of β-steps, extended with
primitive operations and with the calls of the interface.

The ground types and the primitive operations are a parameter (`Ground`): a type `G` of codes and
a denotation `den : G → Type u`. A first-order arity (`FOTy G`) is built from the codes by unit,
products and sums, and denotes the corresponding type of data (`FOTy.den`). A primitive operation
`Prim a b` between first-order arities computes a function from the data of `a` to the data of
`b`. The types of D (`Ty`) are the codes of `G`, `unit`, `nat`, products, sums and function types.
They are the sorts of a typed binding signature, and a first-order arity is one of them
(`FOTy.toTy`), a type without `nat` or a function type; distinct arities are distinct types
(`FOTy.toTy_injective`). `Ground.Prim` is indexed by the arities and not by the first-order types
of D because the function of a primitive needs only their data (`FOTy.den`), and an arity has no
`nat`.

A primitive operation and a call take an argument of a first-order arity and return a value of a
first-order arity. A binary operation takes a pair of computed values, and an operation into
`sum unit unit` turns a ground value into a value that `case` branches on. The operations of one
ground argument and a ground result are the special case `base g` to `base h`, and
`Ground.ofBase` and `Effect.ofBase` build a ground and an effect signature from operations of
that shape. A statement about every operation of such a ground follows from the statement about
its operations between ground codes (`Ground.BasePrim.elim`).

The type `nat` has literals only and is the type of the counter of `iter`. It has no successor
and no arithmetic, and no map from a ground type of numbers: it is not a first-order arity, so no
primitive operation or call returns it. The count of an iteration therefore comes from a literal
or from the environment, never from a computed value.

The syntax of D is the sum (`ScopedSignature.sum`) of two signatures over these sorts:

* `core B`: variables come from the binding signature; the constructors are `lam`, `app`, `letE`,
  `seq`, the literals `lit` and `natLit`, `prim`, `unit`, `pair`, `fst`, `snd`, `inl`, `inr`, the
  case analysis `case` and the iteration `iter`. An abstraction binds one variable in its body; a
  `letE` binds the value of its first argument in its second; each branch of a `case` binds the
  value of its side.
* `querySignature E`: one constructor `query e` per operation of an effect signature `E`, which
  takes an argument of the sort `(E.dom e).toTy` and has the sort `(E.cod e).toTy`. The interface
  of the calls is the polynomial functor `E.toPFunctor`, whose positions are an operation with the
  data of an argument and whose directions are the data of the answers. It is a sum of monomials,
  one for each operation.

## Main definitions

* `FOTy`, `FOTy.den`: the first-order arities and their data.
* `Ground`, `Ty`: the ground types with their primitive operations, and the types of D.
* `Ty.FirstOrder`, `FOTy.toTy`: the types without a function type, and the type of a first-order
  arity.
* `Ground.ofBase`, `Effect.ofBase`: a ground and an effect signature from operations of one
  ground argument and a ground result.
* `Ground.BasePrim.elim`: the operations of `Ground.ofBase` are operations between ground codes.
* `CoreOp`, `core`: the constructors of D without effects and their binding signature.
* `Effect`, `Effect.toPFunctor`, `querySignature`: effect signatures, their interface and their
  binding signature.
* `signature`: the binding signature of D; `Tm`: its terms, with smart constructors.

## Main statements

* `FOTy.firstOrder_toTy`: the type of a first-order arity has no function type.
* `FOTy.toTy_injective`: distinct first-order arities are distinct types.

## Implementation notes

`FOTy.den`, `FOTy.toTy`, `Ground.BasePrim`, `Ground.ofBase` and `Effect.ofBase` are reducible, so
that instance search, `simp` and `rw` see through them: the data of a product arity is a product,
so a primitive on a pair of numbers subtracts with `ℕ`'s instance; the type of an arity is built
from the constructors of `Ty`, which the rules of `Tm` match; a primitive of a ground built by
`Ground.ofBase` has the type the evaluation rule `Tm.eval_prim` rewrites; and the positions of the
interface of a concrete effect signature get their `DecidableEq` instance.

## References

* [FKR20] Forster, Kunze and Roth, *The weak call-by-value λ-calculus is
  reasonable for both time and space*, POPL 2020.
-/

public section

universe u v w

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature

/-- The first-order arities over ground codes `G`: the codes, unit, products and sums. -/
inductive FOTy (G : Type u) : Type u where
  /-- A ground type. -/
  | base (g : G)
  /-- The unit type. -/
  | unit
  /-- Products. -/
  | prod (a b : FOTy G)
  /-- Sums. -/
  | sum (a b : FOTy G)

/-- The data of a first-order arity, from the values `den g` of each ground code `g`. -/
@[expose, reducible] def FOTy.den {G : Type u} (den : G → Type v) : FOTy G → Type v
  | .base g => den g
  | .unit => PUnit
  | .prod a b => a.den den × b.den den
  | .sum a b => a.den den ⊕ b.den den

/-- Ground types of D: codes, their denotations, and primitive operations between first-order
arities. -/
structure Ground where
  /-- The codes of the ground types. -/
  G : Type u
  /-- The values of a ground type. -/
  den : G → Type u
  /-- The primitive operations from the data of one first-order arity to that of another. -/
  Prim : FOTy G → FOTy G → Type u
  /-- The function a primitive operation computes. -/
  apply : {a b : FOTy G} → Prim a b → a.den den → b.den den

/-- The types of D over ground codes `G`. -/
inductive Ty (G : Type u) : Type u where
  /-- A ground type. -/
  | base (g : G)
  /-- The unit type. -/
  | unit
  /-- The natural numbers, the counters of `iter`. -/
  | nat
  /-- Products. -/
  | prod (a b : Ty G)
  /-- Sums. -/
  | sum (a b : Ty G)
  /-- Functions, read as Kleisli arrows. -/
  | arr (a b : Ty G)

/-- A first-order type: a type without a function type. -/
@[expose] def Ty.FirstOrder {G : Type u} : Ty G → Prop
  | .base _ | .unit | .nat => True
  | .prod a b | .sum a b => a.FirstOrder ∧ b.FirstOrder
  | .arr _ _ => False

/-- The type of D of a first-order arity. -/
@[expose, reducible] def FOTy.toTy {G : Type u} : FOTy G → Ty G
  | .base g => .base g
  | .unit => .unit
  | .prod a b => .prod a.toTy b.toTy
  | .sum a b => .sum a.toTy b.toTy

/-- The type of a first-order arity has no function type. -/
theorem FOTy.firstOrder_toTy {G : Type u} : (a : FOTy G) → a.toTy.FirstOrder
  | .base _ | .unit => trivial
  | .prod a b | .sum a b => ⟨a.firstOrder_toTy, b.firstOrder_toTy⟩

/-- Distinct first-order arities are distinct types of D. -/
theorem FOTy.toTy_injective {G : Type u} : Function.Injective (FOTy.toTy (G := G)) := by
  intro a b h
  induction a generalizing b with
  | base g => cases b <;> cases h; rfl
  | unit => cases b <;> cases h; rfl
  | prod a₁ a₂ ih₁ ih₂ =>
    cases b with
    | prod b₁ b₂ =>
      injection h with h₁ h₂
      rw [ih₁ h₁, ih₂ h₂]
    | _ => cases h
  | sum a₁ a₂ ih₁ ih₂ =>
    cases b with
    | sum b₁ b₂ =>
      injection h with h₁ h₂
      rw [ih₁ h₁, ih₂ h₂]
    | _ => cases h

namespace Ground

/-- The primitive operations of one ground argument and a ground result: `Prim g h` from `base g`
to `base h`, and none between other first-order arities. -/
@[expose, reducible] def BasePrim {G : Type u} (Prim : G → G → Type v) :
    FOTy G → FOTy G → Type v
  | .base g, .base h => Prim g h
  | _, _ => PEmpty

/-- An operation of `BasePrim Prim` is an operation of `Prim` between two ground codes: a
statement about every operation of `BasePrim Prim` follows from the statement about these. -/
@[expose, elab_as_elim] def BasePrim.elim {G : Type u} {Prim : G → G → Type v}
    {motive : (a b : FOTy G) → BasePrim Prim a b → Sort w}
    (base : ∀ g h (p : Prim g h), motive (.base g) (.base h) p) :
    {a b : FOTy G} → (p : BasePrim Prim a b) → motive a b p
  | .base g, .base h, p => base g h p
  | .base _, .unit, p | .base _, .prod _ _, p | .base _, .sum _ _, p => PEmpty.elim p
  | .unit, _, p | .prod _ _, _, p | .sum _ _, _, p => PEmpty.elim p

/-- At two ground codes, `BasePrim.elim` is the given statement about an operation of `Prim`. -/
@[simp] theorem BasePrim.elim_base {G : Type u} {Prim : G → G → Type v}
    {motive : (a b : FOTy G) → BasePrim Prim a b → Sort w}
    (base : ∀ g h (p : Prim g h), motive (.base g) (.base h) p) (g h : G) (p : Prim g h) :
    BasePrim.elim (motive := motive) base (a := .base g) (b := .base h) p = base g h p :=
  rfl

/-- The function of an operation of `BasePrim Prim`, from the function `apply` of each
operation of `Prim`. -/
@[expose] def baseApply {G : Type u} {den : G → Type v} {Prim : G → G → Type v}
    (apply : {g h : G} → Prim g h → den g → den h) {a b : FOTy G} (p : BasePrim Prim a b) :
    a.den den → b.den den :=
  BasePrim.elim (motive := fun a b _ => a.den den → b.den den) (fun _ _ p => apply p) p

/-- The ground types whose primitive operations take one ground argument and return a ground
value: an operation `p : Prim g h` computes `apply p : den g → den h`. The type of `p` does not
determine its arities as a first-order operation, so `Tm.prim` and `Price.prim` take them as named
arguments, `(a := .base g) (b := .base h)`, where the context does not fix them. -/
@[expose, reducible] def ofBase (G : Type u) (den : G → Type u) (Prim : G → G → Type u)
    (apply : {g h : G} → Prim g h → den g → den h) : Ground.{u} :=
  ⟨G, den, BasePrim Prim, baseApply (den := den) (Prim := Prim) apply⟩

end Ground

variable {B : Ground.{u}}

/-- The constructors of D without effects, indexed by their result type. -/
inductive CoreOp (B : Ground.{u}) : Ty B.G → Type u where
  /-- Abstraction. -/
  | lam (a b : Ty B.G) : CoreOp B (.arr a b)
  /-- Application of a function to an argument. -/
  | app (a b : Ty B.G) : CoreOp B b
  /-- `letE e b` binds the value of `e` in `b`. -/
  | letE (a b : Ty B.G) : CoreOp B b
  /-- `seq e b` runs `e`, discards its value and runs `b`. -/
  | seq (a b : Ty B.G) : CoreOp B b
  /-- A literal of a ground type. -/
  | lit (g : B.G) (v : B.den g) : CoreOp B (.base g)
  /-- A natural-number literal. -/
  | natLit (n : ℕ) : CoreOp B .nat
  /-- A primitive operation. -/
  | prim {a b : FOTy B.G} (p : B.Prim a b) : CoreOp B b.toTy
  /-- The unit value. -/
  | unit : CoreOp B .unit
  /-- Pairing. -/
  | pair (a b : Ty B.G) : CoreOp B (.prod a b)
  /-- First projection. -/
  | fst (a b : Ty B.G) : CoreOp B a
  /-- Second projection. -/
  | snd (a b : Ty B.G) : CoreOp B b
  /-- Left injection. -/
  | inl (a b : Ty B.G) : CoreOp B (.sum a b)
  /-- Right injection. -/
  | inr (a b : Ty B.G) : CoreOp B (.sum a b)
  /-- Case analysis on a sum, each branch binding the value of its side. -/
  | case (a b c : Ty B.G) : CoreOp B c
  /-- `iter n f i` applies `f` to `i`, `n` times. -/
  | iter (c : Ty B.G) : CoreOp B c

/-- The number of arguments of a constructor. -/
@[expose, reducible] def CoreOp.arity : {a : Ty B.G} → CoreOp B a → ℕ
  | _, .lit _ _ | _, .natLit _ | _, .unit => 0
  | _, .lam _ _ | _, .prim _ | _, .fst _ _ | _, .snd _ _ | _, .inl _ _ | _, .inr _ _ => 1
  | _, .case _ _ _ | _, .iter _ => 3
  | _, _ => 2

/-- The binding signature of D without effects. -/
@[expose, reducible] def core (B : Ground.{u}) : ScopedSignature (Ty B.G) where
  Op := CoreOp B
  Arg op := Fin op.arity
  binders op := match op with
    | .lam a _ => fun _ => [a]
    | .letE a _ => Fin.cases [] fun _ => [a]
    | .case a b _ => Fin.cases [] (Fin.cases [a] fun _ => [b])
    | .lit _ _ | .natLit _ | .unit => Fin.elim0
    | .app _ _ | .seq _ _ | .prim _ | .pair _ _ | .fst _ _ | .snd _ _ | .inl _ _ | .inr _ _
    | .iter _ => fun _ => []
  sort op := match op with
    | .lam _ b => fun _ => b
    | .app a b => Fin.cases (.arr a b) fun _ => a
    | .letE a b => Fin.cases a fun _ => b
    | .seq a b => Fin.cases a fun _ => b
    | .lit _ _ | .natLit _ | .unit => Fin.elim0
    | .prim (a := a) _ => fun _ => a.toTy
    | .pair a b => Fin.cases a fun _ => b
    | .fst a b | .snd a b => fun _ => .prod a b
    | .inl a _ => fun _ => a
    | .inr _ b => fun _ => b
    | .case a b c => Fin.cases (.sum a b) fun _ => c
    | .iter c => Fin.cases .nat (Fin.cases (.arr c c) fun _ => c)

/-! ## Effects -/

/-- An effect signature: operations, each with a first-order arity of its argument and of its
answer. -/
structure Effect (B : Ground.{u}) where
  /-- The operations. -/
  E : Type u
  /-- The arity of the argument of an operation. -/
  dom : E → FOTy B.G
  /-- The arity of the answer of an operation. -/
  cod : E → FOTy B.G

/-- The effect signature whose operation `e` takes an argument of the ground type `dom e` and
answers with a value of the ground type `cod e`. -/
@[expose, reducible] def Effect.ofBase (E : Type u) (dom cod : E → B.G) : Effect B :=
  ⟨E, fun e => .base (dom e), fun e => .base (cod e)⟩

/-- The interface of an effect signature: a call is an operation with the data of an argument,
and its answers are the data of the operation's answer arity. It is a sum of monomials, one for
each operation. -/
@[expose, reducible] def Effect.toPFunctor (E : Effect B) : PFunctor.{u, u} :=
  ⟨(e : E.E) × (E.dom e).den B.den, fun x => (E.cod x.1).den B.den⟩

/-- The constructors of the calls of an effect signature. -/
inductive QueryOp (E : Effect B) : Ty B.G → Type u where
  /-- Call the operation `e` at the value of the argument. -/
  | query (e : E.E) : QueryOp E (E.cod e).toTy

/-- The binding signature of the calls: one argument, of the operation's argument type. -/
@[expose, reducible] def querySignature (E : Effect B) : ScopedSignature (Ty B.G) where
  Op := QueryOp E
  Arg _ := Fin 1
  binders _ _ := []
  sort op := match op with
    | .query e => fun _ => (E.dom e).toTy

/-- The binding signature of D: the constructors without effects and the calls. -/
abbrev signature (E : Effect B) : ScopedSignature (Ty B.G) := (core B).sum (querySignature E)

/-- The terms of D in the context `Γ` at the type `a`. -/
abbrev Tm (E : Effect B) (Γ : List (Ty B.G)) (a : Ty B.G) := (signature E).Term Γ a

namespace Tm

variable {E : Effect B} {Γ : List (Ty B.G)} {a b c : Ty B.G}

/-- A variable. -/
@[expose] def var (x : ScopedVar Γ a) : Tm E Γ a := Term.var x

/-- Abstraction. -/
@[expose] def lam (body : Tm E (a :: Γ) b) : Tm E Γ (.arr a b) :=
  .node (.inl (.lam a b)) fun _ => body

/-- Application. -/
@[expose] def app (f : Tm E Γ (.arr a b)) (x : Tm E Γ a) : Tm E Γ b :=
  .node (.inl (.app a b)) (Fin.cases f fun _ => x)

/-- Binding the value of `e` in `body`. -/
@[expose] def letE (e : Tm E Γ a) (body : Tm E (a :: Γ) b) : Tm E Γ b :=
  .node (.inl (.letE a b)) (Fin.cases e fun _ => body)

/-- Running `e`, then `body`. -/
@[expose] def seq (e : Tm E Γ a) (body : Tm E Γ b) : Tm E Γ b :=
  .node (.inl (.seq a b)) (Fin.cases e fun _ => body)

/-- A literal of a ground type. -/
@[expose] def lit (g : B.G) (v : B.den g) : Tm E Γ (.base g) :=
  .node (.inl (.lit g v)) fun p => p.elim0

/-- A natural-number literal. -/
@[expose] def natLit (n : ℕ) : Tm E Γ .nat :=
  .node (.inl (.natLit n)) fun p => p.elim0

/-- A primitive operation. -/
@[expose] def prim {a b : FOTy B.G} (p : B.Prim a b) (x : Tm E Γ a.toTy) : Tm E Γ b.toTy :=
  .node (.inl (.prim p)) fun _ => x

/-- The unit value. -/
@[expose] def unit : Tm E Γ .unit :=
  .node (.inl .unit) fun p => p.elim0

/-- Pairing. -/
@[expose] def pair (x : Tm E Γ a) (y : Tm E Γ b) : Tm E Γ (.prod a b) :=
  .node (.inl (.pair a b)) (Fin.cases x fun _ => y)

/-- First projection. -/
@[expose] def fst (p : Tm E Γ (.prod a b)) : Tm E Γ a :=
  .node (.inl (.fst a b)) fun _ => p

/-- Second projection. -/
@[expose] def snd (p : Tm E Γ (.prod a b)) : Tm E Γ b :=
  .node (.inl (.snd a b)) fun _ => p

/-- Left injection. -/
@[expose] def inl (x : Tm E Γ a) : Tm E Γ (.sum a b) :=
  .node (.inl (.inl a b)) fun _ => x

/-- Right injection. -/
@[expose] def inr (y : Tm E Γ b) : Tm E Γ (.sum a b) :=
  .node (.inl (.inr a b)) fun _ => y

/-- Case analysis on a sum. -/
@[expose] def case (s : Tm E Γ (.sum a b)) (l : Tm E (a :: Γ) c) (r : Tm E (b :: Γ) c) :
    Tm E Γ c :=
  .node (.inl (.case a b c)) (Fin.cases s (Fin.cases l fun _ => r))

/-- `iter n f i` applies `f` to `i`, `n` times. -/
@[expose] def iter (n : Tm E Γ .nat) (f : Tm E Γ (.arr c c)) (i : Tm E Γ c) : Tm E Γ c :=
  .node (.inl (.iter c)) (Fin.cases n (Fin.cases f fun _ => i))

/-- A call of the operation `e`. -/
@[expose] def query (e : E.E) (x : Tm E Γ (E.dom e).toTy) : Tm E Γ (E.cod e).toTy :=
  .node (.inr (.query e)) fun _ => x

end Tm

end IPFunctor.CostD
