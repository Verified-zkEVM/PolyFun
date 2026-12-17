/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.Semantics
public import PolyFun.Realizability.PolyRun
import Mathlib.Tactic.FinCases

/-!
# First-order values of D

The first-order fragment of D has no application, and an abstraction only as the body of an
`iter` (`Tm.FirstOrder`). In a context of first-order types (`Ty.FirstOrder`, no function type),
a term of the fragment has a first-order type (`Tm.FirstOrder.type_firstOrder`).

A value of D at a type depends on the interface of its programs, `Val B Q a`, only through its
function types. `FOVal B a` is the same value with no interface: ground values, unit, natural
numbers, pairs and sums, and no value at a function type. `toVal` embeds it at every interface,
and at a first-order type `toFO` inverts the embedding (`toFO_toVal`, `toVal_toFO`). An environment
of a context is a tuple, `FOEnv B Γ`: the value of the nearest variable paired with the rest, ending
in the unit. It is the input of a polynomial run whose continuation reads a result paired with the
input, as in `Boundary.strongMid`. The data of a first-order arity (`FOTy.den`) is a first-order
value of its type: `FOVal.ofData` and `FOVal.toData` convert between them, and agree with
`Val.ofData` and `Val.toData` through `toFO` and `toVal` (`toFO_ofData`, `FOVal.toData_toFO`,
`Val.toData_toVal`).

A step class represents first-order values from representations of their leaves (`LeafRepr`): the
ground types, the natural numbers and the unit. `LeafRepr.val` builds the representation of a
first-order type from products and sums, and `LeafRepr.env` that of a first-order context. Looking
up a variable is admissible (`LeafRepr.get_mem`). The data of a first-order arity has the
structural representation `LeafRepr.data`, from the ground codes, products, sums and the unit, and
both conversions between it and the representation of first-order values are admissible
(`LeafRepr.toData_mem`, `LeafRepr.ofData_mem`).

The size of a first-order value is controlled by its largest leaf (`LeafRepr.leafMax`): at a fixed
type, the size of a value is polynomial in the largest size of a leaf (`LeafRepr.exists_size_le`),
and the largest leaf is polynomial in the size of the value (`LeafRepr.isPolyBounded_leafMax`), as
it is in the size of an environment (`LeafRepr.isPolyBounded_leafMaxEnv`). The largest leaf of the
data of an arity is `LeafRepr.leafMaxData`, the largest leaf of the value of that data
(`LeafRepr.leafMax_ofData`).

## Main definitions

* `IPFunctor.CostD.Tm.FirstOrder`, `IPFunctor.CostD.Ty.FirstOrderCtx`: the first-order fragment
  and the first-order contexts.
* `IPFunctor.CostD.FOVal`, `IPFunctor.CostD.FOEnv`: first-order values and environments.
* `IPFunctor.CostD.toVal`, `IPFunctor.CostD.toFO`, `IPFunctor.CostD.toEnv`,
  `IPFunctor.CostD.FOEnv.get`: the conversions and the lookup.
* `IPFunctor.CostD.counterEnv`: the environment of a counter and one ground input.
* `IPFunctor.CostD.FOVal.ofData`, `IPFunctor.CostD.FOVal.toData`: the data of a first-order arity
  as a first-order value, and back.
* `IPFunctor.CostD.LeafRepr`, `IPFunctor.CostD.LeafRepr.val`, `IPFunctor.CostD.LeafRepr.env`:
  representations of leaves, of first-order types and of first-order contexts.
* `IPFunctor.CostD.LeafRepr.data`: the structural representation of the data of a first-order
  arity.
* `IPFunctor.CostD.LeafRepr.leafMax`, `IPFunctor.CostD.LeafRepr.leafMaxEnv`,
  `IPFunctor.CostD.LeafRepr.leafMaxData`: the largest size of a leaf of a value, of an environment
  and of the data of an arity.

## Main statements

* `IPFunctor.CostD.Tm.FirstOrder.type_firstOrder`: a first-order term in a first-order context has a
  first-order type.
* `IPFunctor.CostD.Tm.FirstOrder.rename`: renaming the variables of a first-order term keeps it in
  the fragment.
* `IPFunctor.CostD.toFO_toVal`, `IPFunctor.CostD.toVal_toFO`, `IPFunctor.CostD.toEnv_apply`,
  `IPFunctor.CostD.cons_toEnv`: the conversions are inverse, the embedded environment looks a
  variable up in the tuple, and extending it by a value extends the tuple.
* `IPFunctor.CostD.toFO_ofData`, `IPFunctor.CostD.FOVal.toData_toFO`,
  `IPFunctor.CostD.Val.toData_toVal`: the conversions of data agree with those of values.
* `IPFunctor.CostD.LeafRepr.get_mem`: looking up a variable is admissible.
* `IPFunctor.CostD.LeafRepr.toData_mem`, `IPFunctor.CostD.LeafRepr.ofData_mem`: converting between
  the representation of data and that of first-order values is admissible.
* `IPFunctor.CostD.LeafRepr.leafMax_ofData`: the largest leaf of data is that of its value.
* `IPFunctor.CostD.LeafRepr.exists_size_le`, `IPFunctor.CostD.LeafRepr.isPolyBounded_leafMax`:
  the size of a first-order value and its largest leaf bound each other polynomially.
* `IPFunctor.CostD.LeafRepr.isPolyBounded_leafMaxEnv`: the largest leaf of a first-order
  environment is polynomial in its size.
-/

public section

universe u v

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature PFunctor

/-! ## The first-order fragment -/

section Fragment

variable {B : Ground.{u}} {E : Effect B}

/-- The first-order fragment of D: no application, and an abstraction only as the body of an
`iter`. The bound variables of `letE`, `case` and `iter` and both sides of an injection have
first-order types, so that in a first-order context every value a run computes has a first-order
type (`Tm.FirstOrder.type_firstOrder`). -/
inductive Tm.FirstOrder : {Γ : List (Ty B.G)} → {a : Ty B.G} → Tm E Γ a → Prop where
  | var {Γ a} (x : ScopedVar Γ a) : Tm.FirstOrder (Tm.var x)
  | letE {Γ a b} {e : Tm E Γ a} {body : Tm E (a :: Γ) b} (ha : a.FirstOrder) :
      e.FirstOrder → body.FirstOrder → (Tm.letE e body).FirstOrder
  | seq {Γ a b} {e : Tm E Γ a} {body : Tm E Γ b} (ha : a.FirstOrder) :
      e.FirstOrder → body.FirstOrder → (Tm.seq e body).FirstOrder
  | lit {Γ} (g : B.G) (v : B.den g) : (Tm.lit (E := E) (Γ := Γ) g v).FirstOrder
  | natLit {Γ} (n : ℕ) : (Tm.natLit (E := E) (Γ := Γ) n).FirstOrder
  | prim {Γ} {a b : FOTy B.G} (p : B.Prim a b) {x : Tm E Γ a.toTy} :
      x.FirstOrder → (Tm.prim p x).FirstOrder
  | unit {Γ} : (Tm.unit (E := E) (Γ := Γ)).FirstOrder
  | pair {Γ a b} {x : Tm E Γ a} {y : Tm E Γ b} :
      x.FirstOrder → y.FirstOrder → (Tm.pair x y).FirstOrder
  | fst {Γ a b} {p : Tm E Γ (.prod a b)} : p.FirstOrder → (Tm.fst p).FirstOrder
  | snd {Γ a b} {p : Tm E Γ (.prod a b)} : p.FirstOrder → (Tm.snd p).FirstOrder
  | inl {Γ a b} {x : Tm E Γ a} (hb : b.FirstOrder) :
      x.FirstOrder → (Tm.inl (b := b) x).FirstOrder
  | inr {Γ a b} {y : Tm E Γ b} (ha : a.FirstOrder) :
      y.FirstOrder → (Tm.inr (a := a) y).FirstOrder
  | case {Γ a b c} {s : Tm E Γ (.sum a b)} {l : Tm E (a :: Γ) c} {r : Tm E (b :: Γ) c}
      (ha : a.FirstOrder) (hb : b.FirstOrder) :
      s.FirstOrder → l.FirstOrder → r.FirstOrder → (Tm.case s l r).FirstOrder
  | iterLam {Γ c} {n : Tm E Γ .nat} {body : Tm E (c :: Γ) c} {i : Tm E Γ c}
      (hc : c.FirstOrder) :
      n.FirstOrder → body.FirstOrder → i.FirstOrder → (Tm.iter n (Tm.lam body) i).FirstOrder
  | query {Γ} (e : E.E) {x : Tm E Γ (E.dom e).toTy} :
      x.FirstOrder → (Tm.query e x).FirstOrder

/-- The contexts of D whose types have no function types. -/
@[expose] def Ty.FirstOrderCtx : List (Ty B.G) → Prop
  | [] => True
  | a :: Γ => a.FirstOrder ∧ Ty.FirstOrderCtx Γ

/-- A variable of a first-order context has a first-order type. -/
theorem Ty.FirstOrderCtx.of_scopedVar : {Γ : List (Ty B.G)} → Ty.FirstOrderCtx Γ →
    {a : Ty B.G} → ScopedVar Γ a → a.FirstOrder
  | _ :: _, hΓ, _, .zero => hΓ.1
  | _ :: _, hΓ, _, .succ x => Ty.FirstOrderCtx.of_scopedVar hΓ.2 x

/-- A first-order term in a first-order context has a first-order type. -/
theorem Tm.FirstOrder.type_firstOrder {Γ : List (Ty B.G)} {a : Ty B.G} {t : Tm E Γ a}
    (ht : t.FirstOrder) (hΓ : Ty.FirstOrderCtx Γ) : a.FirstOrder := by
  induction ht with
  | var x => exact hΓ.of_scopedVar x
  | letE ha _ _ _ ihb => exact ihb ⟨ha, hΓ⟩
  | seq _ _ _ _ ihb => exact ihb hΓ
  | lit | natLit | unit => trivial
  | prim | query => exact FOTy.firstOrder_toTy _
  | pair _ _ ihx ihy => exact ⟨ihx hΓ, ihy hΓ⟩
  | fst _ ih => exact (ih hΓ).1
  | snd _ ih => exact (ih hΓ).2
  | inl hb _ ih => exact ⟨ih hΓ, hb⟩
  | inr ha _ ih => exact ⟨ha, ih hΓ⟩
  | case ha _ _ _ _ _ ihl => exact ihl ⟨ha, hΓ⟩
  | iterLam hc => exact hc

section Rename

variable {Γ Δ : List (Ty B.G)} {a b c : Ty B.G} (ρ : Renaming Γ Δ)

private theorem rename_letE (e : Tm E Γ a) (body : Tm E (a :: Γ) b) :
    (Tm.letE e body).rename ρ = Tm.letE (e.rename ρ) (body.rename (ρ.lift a)) :=
  congrArg (Term.node (σ := signature E) (.inl (.letE a b)))
    (funext fun p => by fin_cases p <;> rfl)

private theorem rename_seq (e : Tm E Γ a) (body : Tm E Γ b) :
    (Tm.seq e body).rename ρ = Tm.seq (e.rename ρ) (body.rename ρ) :=
  congrArg (Term.node (σ := signature E) (.inl (.seq a b)))
    (funext fun p => by fin_cases p <;> rfl)

private theorem rename_pair (x : Tm E Γ a) (y : Tm E Γ b) :
    (Tm.pair x y).rename ρ = Tm.pair (x.rename ρ) (y.rename ρ) :=
  congrArg (Term.node (σ := signature E) (.inl (.pair a b)))
    (funext fun p => by fin_cases p <;> rfl)

private theorem rename_case (s : Tm E Γ (.sum a b)) (l : Tm E (a :: Γ) c) (r : Tm E (b :: Γ) c) :
    (Tm.case s l r).rename ρ = Tm.case (s.rename ρ) (l.rename (ρ.lift a)) (r.rename (ρ.lift b)) :=
  congrArg (Term.node (σ := signature E) (.inl (.case a b c)))
    (funext fun p => by fin_cases p <;> rfl)

private theorem rename_iter (n : Tm E Γ .nat) (f : Tm E Γ (.arr c c)) (i : Tm E Γ c) :
    (Tm.iter n f i).rename ρ = Tm.iter (n.rename ρ) (f.rename ρ) (i.rename ρ) :=
  congrArg (Term.node (σ := signature E) (.inl (.iter c)))
    (funext fun p => by fin_cases p <;> rfl)

end Rename

/-- Renaming the variables of a first-order term keeps it in the fragment. -/
theorem Tm.FirstOrder.rename {Γ Δ : List (Ty B.G)} {a : Ty B.G} {t : Tm E Γ a}
    (ht : t.FirstOrder) (ρ : Renaming Γ Δ) : Tm.FirstOrder (t.rename ρ) := by
  induction ht generalizing Δ with
  | var x => exact .var _
  | letE ha _ _ ihe ihb => rw [rename_letE]; exact .letE ha (ihe ρ) (ihb _)
  | seq ha _ _ ihe ihb => rw [rename_seq]; exact .seq ha (ihe ρ) (ihb ρ)
  | lit g v =>
    exact (congrArg Tm.FirstOrder (congrArg (Term.node (σ := signature E) (.inl (.lit g v)))
      (funext fun p => p.elim0))).mpr (.lit g v)
  | natLit n =>
    exact (congrArg Tm.FirstOrder (congrArg (Term.node (σ := signature E) (.inl (.natLit n)))
      (funext fun p => p.elim0))).mpr (.natLit n)
  | prim p _ ih => exact .prim p (ih ρ)
  | unit =>
    exact (congrArg Tm.FirstOrder (congrArg (Term.node (σ := signature E) (.inl .unit))
      (funext fun p => p.elim0))).mpr .unit
  | pair _ _ ihx ihy => rw [rename_pair]; exact .pair (ihx ρ) (ihy ρ)
  | fst _ ih => exact .fst (ih ρ)
  | snd _ ih => exact .snd (ih ρ)
  | inl hb _ ih => exact .inl hb (ih ρ)
  | inr ha _ ih => exact .inr ha (ih ρ)
  | case ha hb _ _ _ ihs ihl ihr =>
    rw [rename_case]; exact .case ha hb (ihs ρ) (ihl _) (ihr _)
  | iterLam hc _ _ _ ihn ihb ihi =>
    rw [rename_iter]; exact .iterLam hc (ihn ρ) (ihb (ρ.lift _)) (ihi ρ)
  | query e _ ih => exact .query e (ih ρ)

end Fragment

/-! ## First-order values and environments -/

variable {B : Ground.{0}}

/-- The first-order values of D: ground values, unit, natural numbers, pairs and sums. A function
type has no first-order value. -/
@[expose, reducible] def FOVal (B : Ground.{0}) : Ty B.G → Type
  | .base g => B.den g
  | .unit => PUnit
  | .nat => ℕ
  | .prod a b => FOVal B a × FOVal B b
  | .sum a b => FOVal B a ⊕ FOVal B b
  | .arr _ _ => PEmpty

/-- The first-order environments of a context: the value of the nearest variable paired with the
environment of the rest, ending in the unit. -/
@[expose, reducible] def FOEnv (B : Ground.{0}) : List (Ty B.G) → Type
  | [] => PUnit
  | a :: Γ => FOVal B a × FOEnv B Γ

variable {Q : PFunctor.{0, 0}}

/-- The value of D at the interface `Q` of a first-order value. -/
@[expose] def toVal : (a : Ty B.G) → FOVal B a → Val B Q a
  | .base _, v => v
  | .unit, v => v
  | .nat, n => ⟨n⟩
  | .prod a b, v => (toVal a v.1, toVal b v.2)
  | .sum a b, v => Sum.map (toVal a) (toVal b) v
  | .arr _ _, v => v.elim

/-- The first-order value of a value of D at a first-order type. -/
@[expose] def toFO : (a : Ty B.G) → a.FirstOrder → Val B Q a → FOVal B a
  | .base _, _, v => v
  | .unit, _, v => v
  | .nat, _, n => n.down
  | .prod a b, h, v => (toFO a h.1 v.1, toFO b h.2 v.2)
  | .sum a b, h, v => Sum.map (toFO a h.1) (toFO b h.2) v
  | .arr _ _, h, _ => False.elim h

@[simp] theorem toFO_toVal : (a : Ty B.G) → (h : a.FirstOrder) → (v : FOVal B a) →
    toFO (Q := Q) a h (toVal a v) = v
  | .base _, _, _ | .unit, _, _ | .nat, _, _ => rfl
  | .prod a b, h, v => Prod.ext (toFO_toVal a h.1 v.1) (toFO_toVal b h.2 v.2)
  | .sum a _, h, .inl v => congrArg Sum.inl (toFO_toVal a h.1 v)
  | .sum _ b, h, .inr v => congrArg Sum.inr (toFO_toVal b h.2 v)
  | .arr _ _, h, _ => False.elim h

@[simp] theorem toVal_toFO : (a : Ty B.G) → (h : a.FirstOrder) → (v : Val B Q a) →
    toVal a (toFO a h v) = v
  | .base _, _, _ | .unit, _, _ | .nat, _, _ => rfl
  | .prod a b, h, v => Prod.ext (toVal_toFO a h.1 v.1) (toVal_toFO b h.2 v.2)
  | .sum a _, h, .inl v => congrArg Sum.inl (toVal_toFO a h.1 v)
  | .sum _ b, h, .inr v => congrArg Sum.inr (toVal_toFO b h.2 v)
  | .arr _ _, h, _ => False.elim h

/-- Reading a first-order value over another interface (`Val.ofFirstOrder`) keeps its first-order
value. -/
@[simp] theorem toFO_ofFirstOrder {Q' : PFunctor.{0, 0}} : (a : Ty B.G) → (h : a.FirstOrder) →
    (v : Val B Q' a) → toFO (Q := Q) a h (Val.ofFirstOrder a h v) = toFO a h v
  | .base _, _, _ | .unit, _, _ | .nat, _, _ => rfl
  | .prod a b, h, v => Prod.ext (toFO_ofFirstOrder a h.1 v.1) (toFO_ofFirstOrder b h.2 v.2)
  | .sum a _, h, .inl v => congrArg Sum.inl (toFO_ofFirstOrder a h.1 v)
  | .sum _ b, h, .inr v => congrArg Sum.inr (toFO_ofFirstOrder b h.2 v)
  | .arr _ _, h, _ => False.elim h

/-- The first-order value of the type of a first-order arity with the given data. -/
@[expose] def FOVal.ofData : (a : FOTy B.G) → a.den B.den → FOVal B a.toTy
  | .base _, d => d
  | .unit, d => d
  | .prod a b, d => (ofData a d.1, ofData b d.2)
  | .sum a b, d => d.map (ofData a) (ofData b)

/-- The data of a first-order value of the type of a first-order arity. -/
@[expose] def FOVal.toData : (a : FOTy B.G) → FOVal B a.toTy → a.den B.den
  | .base _, v => v
  | .unit, v => v
  | .prod a b, v => (toData a v.1, toData b v.2)
  | .sum a b, v => v.map (toData a) (toData b)

/-- The first-order value of a value of data is the first-order value of that data. -/
@[simp] theorem toFO_ofData : (a : FOTy B.G) → (h : a.toTy.FirstOrder) → (d : a.den B.den) →
    toFO (Q := Q) a.toTy h (Val.ofData a d) = FOVal.ofData a d
  | .base _, _, _ | .unit, _, _ => rfl
  | .prod a b, h, d => Prod.ext (toFO_ofData a h.1 d.1) (toFO_ofData b h.2 d.2)
  | .sum a _, h, .inl d => congrArg Sum.inl (toFO_ofData a h.1 d)
  | .sum _ b, h, .inr d => congrArg Sum.inr (toFO_ofData b h.2 d)

/-- The data of the first-order value of a value is the data of that value. -/
@[simp] theorem FOVal.toData_toFO : (a : FOTy B.G) → (h : a.toTy.FirstOrder) →
    (v : Val B Q a.toTy) → FOVal.toData a (toFO a.toTy h v) = Val.toData a v
  | .base _, _, _ | .unit, _, _ => rfl
  | .prod a b, h, v => Prod.ext (toData_toFO a h.1 v.1) (toData_toFO b h.2 v.2)
  | .sum a _, h, .inl v => congrArg Sum.inl (toData_toFO a h.1 v)
  | .sum _ b, h, .inr v => congrArg Sum.inr (toData_toFO b h.2 v)

/-- The data of an embedded first-order value is the data of that value. -/
@[simp] theorem Val.toData_toVal (a : FOTy B.G) (v : FOVal B a.toTy) :
    Val.toData (Q := Q) a (toVal a.toTy v) = FOVal.toData a v := by
  rw [← FOVal.toData_toFO a a.firstOrder_toTy, toFO_toVal]

/-- The environment of D at the interface `Q` of a first-order environment. -/
@[expose] def toEnv : (Γ : List (Ty B.G)) → FOEnv B Γ → Env (Val B Q) Γ
  | [], _ => Env.empty
  | a :: Γ, η => Env.cons (toVal a η.1) (toEnv Γ η.2)

/-- The value of a variable in a first-order environment. -/
@[expose] def FOEnv.get : {Γ : List (Ty B.G)} → {a : Ty B.G} → ScopedVar Γ a → FOEnv B Γ → FOVal B a
  | _ :: _, _, .zero, η => η.1
  | _ :: _, _, .succ x, η => FOEnv.get x η.2

/-- The embedded environment looks a variable up in the tuple. -/
@[simp] theorem toEnv_apply : {Γ : List (Ty B.G)} → (η : FOEnv B Γ) → {a : Ty B.G} →
    (x : ScopedVar Γ a) → toEnv (Q := Q) Γ η a x = toVal a (η.get x)
  | _ :: _, _, _, .zero => rfl
  | _ :: _, η, _, .succ x => toEnv_apply η.2 x

/-- Extending an embedded environment by a value of a first-order type embeds the extended tuple.
-/
theorem cons_toEnv {Γ : List (Ty B.G)} {a : Ty B.G} (ha : a.FirstOrder) (v : Val B Q a)
    (η : FOEnv B Γ) : Env.cons v (toEnv Γ η) = toEnv (a :: Γ) (toFO a ha v, η) :=
  congrArg (Env.cons · (toEnv Γ η)) (toVal_toFO a ha v).symm

/-- The environment of a term with a counter and one ground input. -/
@[expose] def counterEnv {g : B.G} (n : ℕ) (x : B.den g) : Env (Val B Q) [.nat, .base g] :=
  Env.cons (show Val B Q .nat from ⟨n⟩) (Env.cons (show Val B Q (.base g) from x) Env.empty)

/-! ## Representations -/

/-- Representations of the leaves of first-order values in a step class: the ground types, the
natural numbers and the unit. -/
structure LeafRepr (C : StepClass.{0, v}) (B : Ground.{0}) where
  /-- The representation of each ground type. -/
  ground : ∀ g, C.Str (B.den g)
  /-- The representation of the natural numbers, the counters of `iter`. -/
  nat : C.Str ℕ
  /-- The representation of the unit. -/
  unit : C.Str PUnit

namespace LeafRepr

variable {C : StepClass.{0, v}} (ρ : LeafRepr C B)

section Repr

variable [P : C.HasProd] [S : C.HasSum]

/-- The representation of a first-order type, by products and sums of the leaves. -/
@[expose] def val : (a : Ty B.G) → a.FirstOrder → C.Str (FOVal B a)
  | .base g, _ => ρ.ground g
  | .unit, _ => ρ.unit
  | .nat, _ => ρ.nat
  | .prod a b, h => P.prod (val a h.1) (val b h.2)
  | .sum a b, h => S.sum (val a h.1) (val b h.2)
  | .arr _ _, h => False.elim h

/-- The representation of the data of a first-order arity: the representations of the ground
types and of the unit, combined by products and sums. -/
@[expose] def data : (a : FOTy B.G) → C.Str (a.den B.den)
  | .base g => ρ.ground g
  | .unit => ρ.unit
  | .prod a b => P.prod (data a) (data b)
  | .sum a b => S.sum (data a) (data b)

/-- Reading the data of a first-order value is admissible. -/
theorem toData_mem : (a : FOTy B.G) →
    C.Hom (ρ.val a.toTy a.firstOrder_toTy) (ρ.data a) (FOVal.toData a)
  | .base _ | .unit => C.id_mem _
  | .prod a b => (P.map_mem (toData_mem a) (toData_mem b)).congr fun _ => rfl
  | .sum a b => (S.map_mem (toData_mem a) (toData_mem b)).congr fun v => by cases v <;> rfl

/-- The first-order value of data is admissible. -/
theorem ofData_mem : (a : FOTy B.G) →
    C.Hom (ρ.data a) (ρ.val a.toTy a.firstOrder_toTy) (FOVal.ofData a)
  | .base _ | .unit => C.id_mem _
  | .prod a b => (P.map_mem (ofData_mem a) (ofData_mem b)).congr fun _ => rfl
  | .sum a b => (S.map_mem (ofData_mem a) (ofData_mem b)).congr fun v => by cases v <;> rfl

/-- The representation of a first-order context: the product of the nearest value with the rest,
ending in the unit. -/
@[expose] def env : (Γ : List (Ty B.G)) → Ty.FirstOrderCtx Γ → C.Str (FOEnv B Γ)
  | [], _ => ρ.unit
  | a :: Γ, h => P.prod (ρ.val a h.1) (env Γ h.2)

/-- Looking up a variable of a first-order context is admissible. -/
theorem get_mem : {Γ : List (Ty B.G)} → (hΓ : Ty.FirstOrderCtx Γ) → {a : Ty B.G} →
    (x : ScopedVar Γ a) →
      C.Hom (ρ.env Γ hΓ) (ρ.val a (hΓ.of_scopedVar x)) (FOEnv.get x)
  | _ :: _, _, _, .zero => P.fst_mem _ _
  | _ :: _, hΓ, _, .succ x => C.comp_mem (P.snd_mem _ _) (get_mem hΓ.2 x)

end Repr

/-! ## Sizes of first-order values -/

variable [C.HasSize]

/-- The largest size of a leaf of a first-order value: of a ground value or a natural number under
its representation. The unit has no size here, and a sum has the leaves of its payload. -/
@[expose] def leafMax : (a : Ty B.G) → FOVal B a → ℕ
  | .base g, v => StepClass.HasSize.size (ρ.ground g) v
  | .unit, _ => 0
  | .nat, n => StepClass.HasSize.size ρ.nat n
  | .prod a b, v => max (leafMax a v.1) (leafMax b v.2)
  | .sum a b, v => Sum.elim (leafMax a) (leafMax b) v
  | .arr _ _, v => v.elim

/-- The largest size of a leaf of the data of a first-order arity: of a ground value under its
representation. The unit has no size here, and a sum has the leaves of its payload. -/
@[expose] def leafMaxData : (a : FOTy B.G) → a.den B.den → ℕ
  | .base g, d => StepClass.HasSize.size (ρ.ground g) d
  | .unit, _ => 0
  | .prod a b, d => max (leafMaxData a d.1) (leafMaxData b d.2)
  | .sum a b, d => Sum.elim (leafMaxData a) (leafMaxData b) d

/-- The first-order value of data has the leaves of that data. -/
@[simp] theorem leafMax_ofData : (a : FOTy B.G) → (d : a.den B.den) →
    ρ.leafMax a.toTy (FOVal.ofData a d) = ρ.leafMaxData a d
  | .base _, _ | .unit, _ => rfl
  | .prod a b, d => congrArg₂ max (leafMax_ofData a d.1) (leafMax_ofData b d.2)
  | .sum a _, .inl d => leafMax_ofData a d
  | .sum _ b, .inr d => leafMax_ofData b d

/-- The largest size of a leaf of a first-order environment. -/
@[expose] def leafMaxEnv : (Γ : List (Ty B.G)) → FOEnv B Γ → ℕ
  | [], _ => 0
  | a :: Γ, η => max (ρ.leafMax a η.1) (leafMaxEnv Γ η.2)

/-- The value of a variable has its leaves among those of the environment. -/
theorem leafMax_get_le : {Γ : List (Ty B.G)} → (η : FOEnv B Γ) → {a : Ty B.G} →
    (x : ScopedVar Γ a) → ρ.leafMax a (η.get x) ≤ ρ.leafMaxEnv Γ η
  | _ :: _, _, _, .zero => le_max_left _ _
  | _ :: _, η, _, .succ x => (leafMax_get_le η.2 x).trans (le_max_right _ _)

section Poly

open StepClass

/-- `f` is bounded by a polynomial in `g`. -/
private def PolyIn {α : Type} (f g : α → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ x, f x ≤ c * (g x + 1) ^ d

private theorem PolyIn.trans {α : Type} {f g h : α → ℕ} (hfg : PolyIn f g) (hgh : PolyIn g h) :
    PolyIn f h := by
  obtain ⟨c, d, hc⟩ := hfg
  obtain ⟨c', d', hc'⟩ := hgh
  refine ⟨c * (c' + 1) ^ d, d' * d, fun x => (hc x).trans ?_⟩
  have hsucc : g x + 1 ≤ (c' + 1) * (h x + 1) ^ d' := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add (hc' x) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  calc c * (g x + 1) ^ d ≤ c * ((c' + 1) * (h x + 1) ^ d') ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsucc _)
    _ = c * (c' + 1) ^ d * (h x + 1) ^ (d' * d) := by rw [mul_pow, ← pow_mul, mul_assoc]

private theorem PolyIn.mono {α : Type} {f g h : α → ℕ} (hfg : PolyIn f g) (hgh : ∀ x, g x ≤ h x) :
    PolyIn f h := by
  obtain ⟨c, d, hc⟩ := hfg
  exact ⟨c, d, fun x => (hc x).trans (by gcongr; exact hgh x)⟩

private theorem PolyIn.add {α : Type} {f f' g : α → ℕ} (hf : PolyIn f g) (hf' : PolyIn f' g) :
    PolyIn (fun x => f x + f' x) g := by
  obtain ⟨c, d, hc⟩ := hf
  obtain ⟨c', d', hc'⟩ := hf'
  refine ⟨c + c', max d d', fun x => ?_⟩
  have hpow : ∀ e ≤ max d d', (g x + 1) ^ e ≤ (g x + 1) ^ max d d' :=
    fun e he => Nat.pow_le_pow_right (Nat.succ_pos _) he
  calc f x + f' x ≤ c * (g x + 1) ^ max d d' + c' * (g x + 1) ^ max d d' :=
        Nat.add_le_add ((hc x).trans (Nat.mul_le_mul_left _ (hpow _ (le_max_left _ _))))
          ((hc' x).trans (Nat.mul_le_mul_left _ (hpow _ (le_max_right _ _))))
    _ = (c + c') * (g x + 1) ^ max d d' := by rw [add_mul]

private theorem PolyIn.sumElim {α β : Type} {f g : α → ℕ} {f' g' : β → ℕ} (h : PolyIn f g)
    (h' : PolyIn f' g') : PolyIn (Sum.elim f f') (Sum.elim g g') := by
  obtain ⟨c, d, hc⟩ := h
  obtain ⟨c', d', hc'⟩ := h'
  refine ⟨c + c', max d d', ?_⟩
  rintro (x | y)
  · exact (hc x).trans (Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
  · exact (hc' y).trans (Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

private theorem PolyIn.self {α : Type} (f : α → ℕ) : PolyIn f f := ⟨1, 1, fun x => by simp⟩

private theorem PolyIn.comp {α β : Type} {f g : β → ℕ} (h : PolyIn f g) (k : α → β) :
    PolyIn (f ∘ k) (g ∘ k) :=
  let ⟨c, d, hc⟩ := h
  ⟨c, d, fun x => hc (k x)⟩

variable [P : C.HasProd] [S : C.HasSum] [O : C.HasOption] [C.IsPolySize]

/-- At a fixed first-order type, the size of a value is polynomial in the largest size of a leaf.
-/
theorem exists_size_le : (a : Ty B.G) → (h : a.FirstOrder) →
    ∃ c d : ℕ, ∀ v, HasSize.size (ρ.val a h) v ≤ c * (ρ.leafMax a v + 1) ^ d
  | .base _, _ => PolyIn.self _
  | .unit, _ => ⟨HasSize.size ρ.unit PUnit.unit, 0, fun v => by cases v; simp [val]⟩
  | .nat, _ => PolyIn.self _
  | .prod a b, h => by
    obtain hpair := IsPolySize.size_prod_le (ρ.val a h.1) (ρ.val b h.2)
    have hsum : PolyIn (fun v : FOVal B a × FOVal B b =>
        HasSize.size (ρ.val a h.1) v.1 + HasSize.size (ρ.val b h.2) v.2)
        (ρ.leafMax (.prod a b)) :=
      PolyIn.add ((PolyIn.comp (exists_size_le a h.1) Prod.fst).mono fun _ => le_max_left _ _)
        ((PolyIn.comp (exists_size_le b h.2) Prod.snd).mono fun _ => le_max_right _ _)
    obtain ⟨c, d, hc⟩ := hpair
    exact PolyIn.trans ⟨c, d, fun v => hc v.1 v.2⟩ hsum
  | .sum a b, h => by
    obtain ⟨c₁, d₁, h₁⟩ := isPolyBounded_size_inl (ρ.val a h.1) (ρ.val b h.2)
    obtain ⟨c₂, d₂, h₂⟩ := isPolyBounded_size_inr (ρ.val a h.1) (ρ.val b h.2)
    have hl : PolyIn (fun v => HasSize.size (S.sum (ρ.val a h.1) (ρ.val b h.2)) (Sum.inl v))
        (ρ.leafMax a) := PolyIn.trans ⟨c₁, d₁, h₁⟩ (exists_size_le a h.1)
    have hr : PolyIn (fun v => HasSize.size (S.sum (ρ.val a h.1) (ρ.val b h.2)) (Sum.inr v))
        (ρ.leafMax b) := PolyIn.trans ⟨c₂, d₂, h₂⟩ (exists_size_le b h.2)
    obtain ⟨c, d, hc⟩ := hl.sumElim hr
    exact ⟨c, d, fun v => by cases v with | inl x => exact hc (.inl x) | inr y => exact hc (.inr y)⟩
  | .arr _ _, h => False.elim h

/-- The largest size of a leaf of a first-order value is polynomial in the size of the value. -/
theorem isPolyBounded_leafMax : (a : Ty B.G) → (h : a.FirstOrder) →
    IsPolyBounded (ρ.val a h) (ρ.leafMax a)
  | .base _, _ | .nat, _ => isPolyBounded_size _
  | .unit, _ => isPolyBounded_const _ 0
  | .prod a b, h =>
    (((isPolyBounded_leafMax a h.1).comp (P.fst_mem _ _)).add
      ((isPolyBounded_leafMax b h.2).comp (P.snd_mem _ _))).mono fun _ =>
        max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)
  | .sum a b, h => (isPolyBounded_leafMax a h.1).sumElim (isPolyBounded_leafMax b h.2)
  | .arr _ _, h => False.elim h

/-- The largest size of a leaf of a first-order environment is polynomial in the size of the
environment. -/
theorem isPolyBounded_leafMaxEnv : (Γ : List (Ty B.G)) → (h : Ty.FirstOrderCtx Γ) →
    IsPolyBounded (ρ.env Γ h) (ρ.leafMaxEnv Γ)
  | [], _ => isPolyBounded_const _ 0
  | a :: Γ, h =>
    (((isPolyBounded_leafMax ρ a h.1).comp (P.fst_mem _ _)).add
      ((isPolyBounded_leafMaxEnv Γ h.2).comp (P.snd_mem _ _))).mono fun _ =>
        max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)

end Poly

end LeafRepr

end IPFunctor.CostD
