/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.Realizability.Basic
public import PolyFun.PFunctor.Dynamical.DynComputation.Charge

/-!
# Polynomial runs of admissible machines

A `Realization C bd` constrains each step of a machine: its initialization, its one-step readout
and its transition are admissible in the step class `C`. It says nothing about how many steps a run
takes or how large the hidden state grows. `PolyRun C bd allows dom` adds both, as functions of the
input: from every input in `dom`, every run whose answers satisfy `allows` returns within
`rounds input` visible steps, and every state reachable on such a run has encoded size at most
`space input`. Both bounds are polynomial in the encoded size of the input.

The set `dom` is a precondition on the input. Admissibility and the polynomial bounds concern
every input, as does `DynComputation.Implements`, and only the two bounds on runs are asked for at
the inputs in `dom`. A smaller set asks for less (`PolyRun.mono`), and `Set.univ` asks for them at
every input. A bind needs its continuation only at the values that the first part can return
(`IsPolyRealizableOn.bindWith`, in `PolyFun/Realizability/PolyRunClosure.lean`).

Sizes come from `StepClass.HasSize`. The class `StepClass.IsPolySize` adds laws that tie sizes to
the step class's structure. Admissible maps grow sizes at most polynomially. The size of a pair is
polynomial in the sizes of its components. And the payload of a sum or of a present optional
value has size polynomial in the size of the whole value. Under these laws a bound on the size of
a reachable state bounds, polynomially, the size of the readout, of the injections into sums and
optional values, and of the values these carry. With the size of the answer index, it also bounds
the size of the transition's result (`Realization.exists_size_update?_le`). `PolyRun` itself
needs only the sizes.

A `PolyRun` is the certificate that a machine-level adequacy theorem consumes: the step maps give
the cost of one round, `rounds` the number of rounds, and `space` the state invariant that a
machine-level iteration rule needs. Every step of a `DynComputation` either returns or exposes a
query, so internal work between queries happens inside an admissible step map, or is exposed as a
query to a summand with a trivial answer (a silent step) and counted as a round.

For a machine that implements a program, the rounds can be read off the program. The machine
returns within `k` rounds along allowed answers exactly when the program makes at most `k` calls
on every allowed branch. That count is the unit-charge cost `FreeM.costUnder` over the allowed
answers (`DynComputation.Implements.resolvesInUnder_init_iff_costUnder_le`, in
`PolyFun/PFunctor/Dynamical/DynComputation/Charge.lean`). `PolyRun.ofImplements` takes a bound on
that cost as its hypothesis on `rounds`, and `PolyRun.costUnder_le_rounds` reads the bound back off
a run. So a program has a polynomial run exactly when an admissible machine implements it, its
unit-charge cost is polynomial in the input, and its reachable states have polynomial size
(`isPolyRealizableOn_iff_exists_realization`).

If the handler does not distinguish continuations that agree on the allowed answers
(`Handler.CongrUnder`), the `rounds input`-query run from the initial state gives the handled
program (`DynComputation.Implements.runWithInput_eq`, in
`PolyFun/PFunctor/Dynamical/DynComputation/Bounded.lean`). That run is also an iteration of one
step: `rounds input` iterations of `DynComputation.stutterStep` give the handled program
(`DynComputation.Implements.map_some_liftM_eq_map_result?_iterateM_stutterStep`, in
`PolyFun/PFunctor/Dynamical/DynComputation/Iterate.lean`). Every state that this iteration can
produce is reachable by allowed answers (`DynComputation.exists_iterateM_stutterStep_eq_val_map`),
so `space_le` bounds its size.

The answer relation restricts the runs a bound must cover. A machine-level theorem instantiates it
with the answers its handler can give, so that a disallowed answer does not have to fit the bound.
Where `allows` admits no answer to a query, the bounds hold vacuously beyond it, so that handler's
answers must always exist.

## Main definitions

* `PFunctor.StepClass.HasSize`: the encoded size of a represented value.
* `PFunctor.StepClass.IsPolyBounded`: a bound polynomial in the encoded size of the argument.
* `PFunctor.StepClass.IsPolySize`: sizes polynomial along admissible maps, in the components of a
  pair, and for the payload of a sum or optional value in the size of the whole value.
* `PFunctor.StepClass.Refines.IsPolySized`: a refinement of step classes that changes sizes at most
  polynomially in both directions.
* `PFunctor.DynSystem.DynComputation.PolyRun`: a realization with polynomially many rounds and
  polynomially bounded state on every allowed run from an input in its domain.
* `PFunctor.DynSystem.DynComputation.PolyRun.mono`: a polynomial run on a smaller domain.
* `PFunctor.DynSystem.DynComputation.PolyRun.ofImplements`: a polynomial run whose rounds bound
  the unit-charge cost of an implemented program.
* `PFunctor.DynSystem.DynComputation.PolyRun.ofChargeBound`: a polynomial run whose rounds are a
  natural-number charge bound, with unit charges, on an implemented program.
* `PFunctor.DynSystem.DynComputation.PolyRun.withRounds`: a polynomial run of an implemented
  program with its rounds replaced by such a charge bound, keeping its realization and space.
* `PFunctor.DynSystem.DynComputation.PolyRun.ofReachableBound`: a polynomial run whose space is
  the largest size of a reachable state, given a polynomial bound on those sizes.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableOn`: some polynomial run on a domain has a
  machine that implements the program.

## Main statements

* `PFunctor.StepClass.isPolyBounded_size`, `PFunctor.StepClass.isPolyBounded_const`,
  `PFunctor.StepClass.IsPolyBounded.mono`, `PFunctor.StepClass.IsPolyBounded.add`,
  `PFunctor.StepClass.IsPolyBounded.mul_succ_pow`, `PFunctor.StepClass.IsPolyBounded.mul_const`,
  `PFunctor.StepClass.IsPolyBounded.sum`: the size and the constants are polynomially bounded, and
  polynomial bounds are closed under smaller functions, sums, finite sums, constant multiples and
  the polynomial `c * (_ + 1) ^ d`.
* `PFunctor.StepClass.IsPolyBounded.exists_le_of_size_le`: a polynomial bound in the size of an
  argument gives one in another value that bounds that size polynomially.
* `PFunctor.StepClass.IsPolyBounded.trans`: a polynomial bound in one size is one in a second size
  that bounds the first polynomially, possibly in another step class.
* `PFunctor.StepClass.Refines.isPolySized_refl`, `PFunctor.StepClass.Refines.IsPolySized.trans`:
  refinements that keep sizes include the identity and compose.
* `PFunctor.StepClass.Hom.isPolyBounded_size`: an admissible map grows sizes polynomially.
* `PFunctor.StepClass.IsPolyBounded.comp`, `PFunctor.StepClass.IsPolyBounded.sumElim`: polynomial
  bounds are closed under admissible maps and under case analysis on a sum.
* `PFunctor.StepClass.isPolyBounded_size_inl`, `PFunctor.StepClass.isPolyBounded_size_inr`,
  `PFunctor.StepClass.isPolyBounded_size_some`: the injections into sums and optional values grow
  sizes polynomially.
* `PFunctor.StepClass.exists_size_le_size_inl`, `PFunctor.StepClass.exists_size_le_size_inr`,
  `PFunctor.StepClass.exists_size_le_size_some`: the value an injection carries has size polynomial
  in the size of the injected value.
* `PFunctor.DynSystem.DynComputation.Realization.exists_size_update?_le`: the transition's result
  has size polynomial in the sizes of the state and the answer index.
* `PFunctor.DynSystem.DynComputation.PolyRun.exists_result_le`: a function polynomial in the size
  of a value is polynomial in the input at every value that a polynomial run returns at a
  reachable state from an input in its domain.
* `PFunctor.DynSystem.DynComputation.PolyRun.costUnder_le_rounds`: the rounds of a run that
  implements a program bound the program's unit-charge cost.
* `PFunctor.DynSystem.DynComputation.isPolyRealizableOn_iff_exists_realization`: a polynomial run
  is an implementing realization with polynomial unit-charge cost and polynomially bounded
  reachable states.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableOn.congr`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableOn.mono`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableOn.mono_allows`: polynomial realizability
  depends on the program only through its values, and survives shrinking the domain and
  restricting the allowed answers.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableOn.isRealizableBy`: a program with a
  polynomial run is realizable.
-/

@[expose] public section

universe u v v₂ v₃

namespace PFunctor

namespace StepClass

/-- A step class that measures represented values: `size a x` is the encoded size of `x` under
the representation `a`. `StepClass.IsPolySize` states the laws that make sizes polynomial. -/
class HasSize (C : StepClass.{u, v}) where
  /-- The encoded size of a value under a representation. -/
  size : {A : Type u} → C.Str A → A → ℕ

/-- `f` is bounded by a polynomial in the encoded size of its argument under `a`. -/
def IsPolyBounded {C : StepClass.{u, v}} [C.HasSize] {A : Type u} (a : C.Str A)
    (f : A → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ x, f x ≤ c * (HasSize.size a x + 1) ^ d

/-- Sizes that are polynomial along admissible maps, in the components of a pair, and for the
payload of a sum or optional value in the size of the whole value. A bound on the size of a value
then bounds the size of everything an admissible map computes from it, and of what a sum or
optional value carries. The step class's admissible maps need not reach that payload: a case
analysis on a sum needs a map for each side, and the class need not have constant maps. -/
class IsPolySize (C : StepClass.{u, v}) [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize] :
    Prop where
  /-- An admissible map's output has size polynomial in the size of its input. -/
  size_hom : ∀ {A B : Type u} {a : C.Str A} {b : C.Str B} {f : A → B}, C.Hom a b f →
    IsPolyBounded a fun x => HasSize.size b (f x)
  /-- A pair has size polynomial in the sizes of its components. -/
  size_prod_le : ∀ {A B : Type u} (a : C.Str A) (b : C.Str B), ∃ c d : ℕ, ∀ x y,
    HasSize.size (HasProd.prod a b) (x, y) ≤ c * (HasSize.size a x + HasSize.size b y + 1) ^ d
  /-- The payload of a sum has size polynomial in the size of the sum. -/
  size_sum_payload : ∀ {A B : Type u} (a : C.Str A) (b : C.Str B),
    IsPolyBounded (HasSum.sum a b) (Sum.elim (HasSize.size a) (HasSize.size b))
  /-- The value inside a present optional value has size polynomial in the size of the optional
  value. -/
  size_option_payload : ∀ {A : Type u} (a : C.Str A),
    IsPolyBounded (HasOption.option a) fun value => value.elim 0 (HasSize.size a)

section IsPolyBounded

variable {C : StepClass.{u, v}} [C.HasSize] {A : Type u} {a : C.Str A}

/-- The encoded size is polynomially bounded in itself. -/
theorem isPolyBounded_size (a : C.Str A) : IsPolyBounded a (HasSize.size a) :=
  ⟨1, 1, fun x => by simp⟩

/-- A constant is polynomially bounded. -/
theorem isPolyBounded_const (a : C.Str A) (n : ℕ) : IsPolyBounded a fun _ => n :=
  ⟨n, 0, fun _ => by simp⟩

/-- A function below a polynomially bounded function is polynomially bounded. -/
theorem IsPolyBounded.mono {f g : A → ℕ} (hg : IsPolyBounded a g) (hfg : ∀ x, f x ≤ g x) :
    IsPolyBounded a f := by
  obtain ⟨c, d, h⟩ := hg
  exact ⟨c, d, fun x => (hfg x).trans (h x)⟩

/-- The sum of two polynomially bounded functions is polynomially bounded. -/
theorem IsPolyBounded.add {f g : A → ℕ} (hf : IsPolyBounded a f) (hg : IsPolyBounded a g) :
    IsPolyBounded a fun x => f x + g x := by
  obtain ⟨c₁, d₁, h₁⟩ := hf
  obtain ⟨c₂, d₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, max d₁ d₂, fun x => ?_⟩
  have hpow : ∀ d ≤ max d₁ d₂, (HasSize.size a x + 1) ^ d ≤ (HasSize.size a x + 1) ^ max d₁ d₂ :=
    fun d hd => Nat.pow_le_pow_right (Nat.succ_pos _) hd
  calc f x + g x ≤ c₁ * (HasSize.size a x + 1) ^ d₁ + c₂ * (HasSize.size a x + 1) ^ d₂ :=
        Nat.add_le_add (h₁ x) (h₂ x)
    _ ≤ c₁ * (HasSize.size a x + 1) ^ max d₁ d₂ + c₂ * (HasSize.size a x + 1) ^ max d₁ d₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (hpow _ (le_max_left _ _)))
          (Nat.mul_le_mul_left _ (hpow _ (le_max_right _ _)))
    _ = (c₁ + c₂) * (HasSize.size a x + 1) ^ max d₁ d₂ := by rw [add_mul]

/-- A polynomial in a polynomially bounded function is polynomially bounded. -/
theorem IsPolyBounded.mul_succ_pow {g : A → ℕ} (hg : IsPolyBounded a g) (c d : ℕ) :
    IsPolyBounded a fun x => c * (g x + 1) ^ d := by
  obtain ⟨c', d', h⟩ := hg
  refine ⟨c * (c' + 1) ^ d, d' * d, fun x => ?_⟩
  have hsucc : g x + 1 ≤ (c' + 1) * (HasSize.size a x + 1) ^ d' := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add (h x) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  calc c * (g x + 1) ^ d ≤ c * ((c' + 1) * (HasSize.size a x + 1) ^ d') ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsucc _)
    _ = c * (c' + 1) ^ d * (HasSize.size a x + 1) ^ (d' * d) := by
        rw [mul_pow, ← pow_mul, mul_assoc]

/-- A polynomially bounded function times a constant is polynomially bounded. -/
theorem IsPolyBounded.mul_const {f : A → ℕ} (hf : IsPolyBounded a f) (n : ℕ) :
    IsPolyBounded a fun x => f x * n :=
  (hf.mul_succ_pow n 1).mono fun x => by
    rw [pow_one, mul_comm]
    exact Nat.mul_le_mul_left n (Nat.le_succ _)

/-- A finite sum of polynomially bounded functions is polynomially bounded. -/
theorem IsPolyBounded.sum {ι : Type*} (t : Finset ι) {f : ι → A → ℕ}
    (hf : ∀ i ∈ t, IsPolyBounded a (f i)) : IsPolyBounded a fun x => ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isPolyBounded_const a 0
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A function polynomially bounded in the size of its argument stays polynomially bounded when
the size of that argument is at most a polynomially bounded function of another value. -/
theorem IsPolyBounded.exists_le_of_size_le {B : Type u} {b : C.Str B} {g : B → ℕ}
    (hg : IsPolyBounded b g) {bound : A → ℕ} (hbound : IsPolyBounded a bound) :
    ∃ bound' : A → ℕ, IsPolyBounded a bound' ∧
      ∀ x y, HasSize.size b y ≤ bound x → g y ≤ bound' x := by
  obtain ⟨c, d, h⟩ := hg
  exact ⟨fun x => c * (bound x + 1) ^ d, hbound.mul_succ_pow c d,
    fun x y hy => (h y).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hy) d))⟩

/-- A function polynomially bounded in the size of its argument under `a` is polynomially bounded
in its size under `b`, when the size under `a` is polynomially bounded in the size under `b`. The
two representations may belong to different step classes. -/
theorem IsPolyBounded.trans {D : StepClass.{u, v₂}} [D.HasSize] {b : D.Str A} {g : A → ℕ}
    (hg : IsPolyBounded a g) (hab : IsPolyBounded b (HasSize.size a)) : IsPolyBounded b g := by
  obtain ⟨c, d, h⟩ := hg
  exact (hab.mul_succ_pow c d).mono h

end IsPolyBounded

/-! ## Refinements that keep sizes -/

section Refines

variable {C : StepClass.{u, v}} {D : StepClass.{u, v₂}} {E : StepClass.{u, v₃}}
  [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize]
  [D.HasProd] [D.HasSum] [D.HasOption] [D.HasSize]
  [E.HasProd] [E.HasSum] [E.HasOption] [E.HasSize]

/-- A refinement of step classes that changes sizes at most polynomially, in both directions: the
size of a value under the translated representation is polynomial in its size under the original,
and the other way round.

A polynomial run translates along such a refinement (`PolyRun.mapRefines`, in
`PolyFun/Realizability/PolyRunInvariance.lean`). The rounds and space are bounded in the size of
the input, and the second comparison keeps them polynomial in the translated size. The size of a
reachable state is bounded by the space, and the first comparison bounds the translated state. -/
structure Refines.IsPolySized (Ref : C.Refines D) : Prop where
  /-- The size under the translated representation is polynomial in the size under the original. -/
  size_str_le : ∀ {A : Type u} (a : C.Str A), IsPolyBounded a (HasSize.size (Ref.str a))
  /-- The size under the original representation is polynomial in the size under the
  translation. -/
  size_le_size_str : ∀ {A : Type u} (a : C.Str A), IsPolyBounded (Ref.str a) (HasSize.size a)

/-- The identity refinement keeps sizes. -/
theorem Refines.isPolySized_refl : (Refines.refl C).IsPolySized where
  size_str_le a := isPolyBounded_size a
  size_le_size_str a := isPolyBounded_size a

/-- Refinements that keep sizes compose. -/
theorem Refines.IsPolySized.trans {Ref : C.Refines D} {Ref' : D.Refines E}
    (h : Ref.IsPolySized) (h' : Ref'.IsPolySized) : (Ref.trans Ref').IsPolySized where
  size_str_le a := (h'.size_str_le (Ref.str a)).trans (h.size_str_le a)
  size_le_size_str a := (h.size_le_size_str a).trans (h'.size_le_size_str (Ref.str a))

end Refines

variable {C : StepClass.{u, v}} [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize] [C.IsPolySize]
  {A B : Type u}

/-- The output size of an admissible map is polynomial in its input size. -/
theorem Hom.isPolyBounded_size {a : C.Str A} {b : C.Str B} {f : A → B} (h : C.Hom a b f) :
    IsPolyBounded a fun x => HasSize.size b (f x) :=
  IsPolySize.size_hom h

/-- A polynomially bounded function stays polynomially bounded after an admissible map. -/
theorem IsPolyBounded.comp {a : C.Str A} {b : C.Str B} {g : B → ℕ} (hg : IsPolyBounded b g)
    {f : A → B} (hf : C.Hom a b f) : IsPolyBounded a fun x => g (f x) := by
  obtain ⟨bound, hbound, hle⟩ := hg.exists_le_of_size_le hf.isPolyBounded_size
  exact hbound.mono fun x => hle x (f x) le_rfl

/-- The left injection into a sum grows sizes polynomially. -/
theorem isPolyBounded_size_inl (a : C.Str A) (b : C.Str B) :
    IsPolyBounded a fun x => HasSize.size (HasSum.sum a b) (Sum.inl x) :=
  (HasSum.inl_mem a b).isPolyBounded_size

/-- The right injection into a sum grows sizes polynomially. -/
theorem isPolyBounded_size_inr (a : C.Str A) (b : C.Str B) :
    IsPolyBounded b fun y => HasSize.size (HasSum.sum a b) (Sum.inr y) :=
  (HasSum.inr_mem a b).isPolyBounded_size

/-- Wrapping a present value grows sizes polynomially. -/
theorem isPolyBounded_size_some (a : C.Str A) :
    IsPolyBounded a fun x => HasSize.size (HasOption.option a) (some x) :=
  (HasOption.some_mem a).isPolyBounded_size

/-- The payload of a left injection has size polynomial in the size of the injection. -/
theorem exists_size_le_size_inl (a : C.Str A) (b : C.Str B) :
    ∃ c d : ℕ, ∀ x, HasSize.size a x ≤ c * (HasSize.size (HasSum.sum a b) (Sum.inl x) + 1) ^ d :=
  let ⟨c, d, h⟩ := IsPolySize.size_sum_payload a b
  ⟨c, d, fun x => h (Sum.inl x)⟩

/-- The payload of a right injection has size polynomial in the size of the injection. -/
theorem exists_size_le_size_inr (a : C.Str A) (b : C.Str B) :
    ∃ c d : ℕ, ∀ y, HasSize.size b y ≤ c * (HasSize.size (HasSum.sum a b) (Sum.inr y) + 1) ^ d :=
  let ⟨c, d, h⟩ := IsPolySize.size_sum_payload a b
  ⟨c, d, fun y => h (Sum.inr y)⟩

/-- A present value has size polynomial in the size of the optional value that wraps it. -/
theorem exists_size_le_size_some (a : C.Str A) :
    ∃ c d : ℕ, ∀ x, HasSize.size a x ≤ c * (HasSize.size (HasOption.option a) (some x) + 1) ^ d :=
  let ⟨c, d, h⟩ := IsPolySize.size_option_payload a
  ⟨c, d, fun x => h (some x)⟩

/-- Case analysis of two polynomially bounded functions is polynomially bounded in the size of the
sum, since the payload of a sum has size polynomial in the size of the sum. -/
theorem IsPolyBounded.sumElim {a : C.Str A} {b : C.Str B} {f : A → ℕ} {g : B → ℕ}
    (hf : IsPolyBounded a f) (hg : IsPolyBounded b g) :
    IsPolyBounded (HasSum.sum a b) (Sum.elim f g) := by
  obtain ⟨c₁, d₁, h₁⟩ := hf
  obtain ⟨c₂, d₂, h₂⟩ := hg
  have hpayload := IsPolySize.size_sum_payload a b
  refine ((hpayload.mul_succ_pow c₁ d₁).add (hpayload.mul_succ_pow c₂ d₂)).mono ?_
  rintro (x | y)
  · exact (h₁ x).trans (Nat.le_add_right _ _)
  · exact (h₂ y).trans (Nat.le_add_left _ _)

end StepClass

namespace DynSystem.DynComputation

variable {p : PFunctor.{u, u}} {α β : Type u} [DecidableEq p.A]

open StepClass in
/-- The transition of a realization has output size polynomial in the sizes of the state and the
answer index. The transition is admissible from the pair of the two, so this combines the two laws
of `StepClass.IsPolySize`. -/
theorem Realization.exists_size_update?_le {C : StepClass.{u, v}} [C.HasProd] [C.HasSum]
    [C.HasOption] [C.HasSize] [C.IsPolySize] {bd : Boundary C p α β} (R : Realization C bd) :
    ∃ c d : ℕ, ∀ state index,
      HasSize.size (HasOption.option R.state) (R.machine.update? (state, index)) ≤
        c * (HasSize.size R.state state + HasSize.size bd.idx index + 1) ^ d := by
  obtain ⟨c₁, d₁, h₁⟩ := R.update_mem.isPolyBounded_size
  obtain ⟨c₂, d₂, h₂⟩ := IsPolySize.size_prod_le R.state bd.idx
  refine ⟨c₁ * (c₂ + 1) ^ d₁, d₂ * d₁, fun state index => ?_⟩
  set n := HasSize.size R.state state + HasSize.size bd.idx index
  have hpair : HasSize.size (bd.stateIdx R.state) (state, index) + 1 ≤ (c₂ + 1) * (n + 1) ^ d₂ := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add (h₂ state index) (Nat.one_le_pow _ _ n.succ_pos)
  calc HasSize.size (HasOption.option R.state) (R.machine.update? (state, index))
      ≤ c₁ * (HasSize.size (bd.stateIdx R.state) (state, index) + 1) ^ d₁ := h₁ (state, index)
    _ ≤ c₁ * ((c₂ + 1) * (n + 1) ^ d₂) ^ d₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair _)
    _ = c₁ * (c₂ + 1) ^ d₁ * (n + 1) ^ (d₂ * d₁) := by rw [mul_pow, ← pow_mul, mul_assoc]

/-- A realization whose allowed runs from the inputs in `dom` take polynomially many rounds in
polynomially bounded state.

`rounds` and `space` are explicit functions of the input, so a bound computed from a program's
cost can be recorded exactly; `rounds_poly` and `space_poly` say they are polynomial in the
encoded size of the input. `resolves` and `space_le` hold at the inputs in `dom`, while the
realization and the polynomial bounds concern every input. -/
structure PolyRun (C : StepClass.{u, v}) [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize]
    (bd : Boundary C p α β) (allows : ∀ position, p.B position → Prop) (dom : Set α)
    extends Realization C bd where
  /-- The number of visible steps within which every allowed run from an input in `dom` returns. -/
  rounds : α → ℕ
  /-- Every allowed run from the initial state of an input in `dom` returns within `rounds`. -/
  resolves : ∀ input ∈ dom, machine.ResolvesInUnder allows (rounds input) (machine.init input)
  /-- The round bound is polynomial in the encoded input size. -/
  rounds_poly : StepClass.IsPolyBounded bd.input rounds
  /-- The encoded size bound on the hidden state reached from an input in `dom`. -/
  space : α → ℕ
  /-- Every state reachable by allowed answers from an input in `dom` fits the space bound. -/
  space_le : ∀ input ∈ dom, ∀ reached, machine.ReachableUnder allows (machine.init input) reached →
    StepClass.HasSize.size state reached ≤ space input
  /-- The space bound is polynomial in the encoded input size. -/
  space_poly : StepClass.IsPolyBounded bd.input space

variable {C : StepClass.{u, v}} [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize]
  {bd : Boundary C p α β} {allows : ∀ position, p.B position → Prop} {dom s t : Set α}

/-- A polynomial run on `s` is a polynomial run on every smaller set of inputs, with the same
realization and bounds. -/
@[simps toRealization rounds space]
def PolyRun.mono (R : PolyRun C bd allows s) (hts : t ⊆ s) : PolyRun C bd allows t where
  toRealization := R.toRealization
  rounds := R.rounds
  resolves input hinput := R.resolves input (hts hinput)
  rounds_poly := R.rounds_poly
  space := R.space
  space_le input hinput := R.space_le input (hts hinput)
  space_poly := R.space_poly

/-- The polynomial run of a realization that implements `program`, whose rounds are a polynomial
bound on the program's calls. On every input in `dom`, the unit-charge cost of `program input` over
the allowed answers must be at most `rounds input`; that cost counts the calls on the worst allowed
branch. The space fields are supplied directly. -/
def PolyRun.ofImplements (realization : Realization C bd) {program : α → FreeM p β}
    (himplements : realization.machine.Implements program) (rounds : α → ℕ)
    (rounds_poly : StepClass.IsPolyBounded bd.input rounds)
    (cost_le : ∀ input ∈ dom,
      FreeM.costUnder (fun _ => (1 : ℕ∞)) allows (program input) ≤ rounds input)
    (space : α → ℕ)
    (space_le : ∀ input ∈ dom, ∀ reached,
      realization.machine.ReachableUnder allows (realization.machine.init input) reached →
        StepClass.HasSize.size realization.state reached ≤ space input)
    (space_poly : StepClass.IsPolyBounded bd.input space) : PolyRun C bd allows dom where
  toRealization := realization
  rounds := rounds
  resolves input hinput :=
    (himplements.resolvesInUnder_init_iff_costUnder_le allows _ input).mpr (cost_le input hinput)
  rounds_poly := rounds_poly
  space := space
  space_le := space_le
  space_poly := space_poly

/-- The polynomial run of a realization that implements `program`, whose rounds are a
natural-number charge bound with unit charges: along the allowed answers, every branch of
`program input` makes at most `rounds input` calls, for every input in `dom`. A bound on every
branch, `FreeM.IsChargeBound`, gives this hypothesis through `FreeM.IsChargeBound.under`. The space
fields are supplied directly, as for `PolyRun.ofImplements`. -/
def PolyRun.ofChargeBound (realization : Realization C bd) {program : α → FreeM p β}
    (himplements : realization.machine.Implements program) (rounds : α → ℕ)
    (rounds_poly : StepClass.IsPolyBounded bd.input rounds)
    (charge_le : ∀ input ∈ dom,
      (program input).IsChargeBoundUnder (fun _ => 1) allows (rounds input))
    (space : α → ℕ)
    (space_le : ∀ input ∈ dom, ∀ reached,
      realization.machine.ReachableUnder allows (realization.machine.init input) reached →
        StepClass.HasSize.size realization.state reached ≤ space input)
    (space_poly : StepClass.IsPolyBounded bd.input space) : PolyRun C bd allows dom :=
  PolyRun.ofImplements realization himplements rounds rounds_poly
    (fun input hinput => by
      have h := (FreeM.isChargeBoundUnder_natCast_iff (R := ℕ∞)).mpr (charge_le input hinput)
      simp only [Nat.cast_one, Nat.cast_zero] at h
      exact FreeM.isChargeBoundUnder_iff_costUnder_le.mp h)
    space space_le space_poly

/-- The polynomial run `R` of an implemented program with its rounds replaced by another polynomial
bound `rounds` on the program's calls, keeping the realization and the space of `R`. The bound is
a natural-number charge bound with unit charges, as for `PolyRun.ofChargeBound`: along the allowed
answers, every branch of `program input` makes at most `rounds input` calls, for every input in
`dom`. -/
@[simps toRealization rounds space]
def PolyRun.withRounds (R : PolyRun C bd allows dom) {program : α → FreeM p β}
    (hR : R.machine.Implements program) (rounds : α → ℕ)
    (rounds_poly : StepClass.IsPolyBounded bd.input rounds)
    (charge_le : ∀ input ∈ dom,
      (program input).IsChargeBoundUnder (fun _ => 1) allows (rounds input)) :
    PolyRun C bd allows dom :=
  { R with
    rounds := rounds
    resolves := (PolyRun.ofChargeBound R.toRealization hR rounds rounds_poly charge_le R.space
      R.space_le R.space_poly).resolves
    rounds_poly := rounds_poly }

/-- The polynomial run of a realization whose reachable states have polynomially bounded size.
The hypothesis `reachable_le` gives a polynomial `bound` on the size of every state reachable by
allowed answers from the initial state of an input in `dom`. The space of the run is the largest
such size, which the bound makes finite, and zero outside `dom`. -/
noncomputable def PolyRun.ofReachableBound (realization : Realization C bd) (rounds : α → ℕ)
    (resolves : ∀ input ∈ dom,
      realization.machine.ResolvesInUnder allows (rounds input) (realization.machine.init input))
    (rounds_poly : StepClass.IsPolyBounded bd.input rounds)
    (reachable_le : ∃ bound : α → ℕ, StepClass.IsPolyBounded bd.input bound ∧
      ∀ input ∈ dom, ∀ reached,
        realization.machine.ReachableUnder allows (realization.machine.init input) reached →
          StepClass.HasSize.size realization.state reached ≤ bound input) :
    PolyRun C bd allows dom where
  toRealization := realization
  rounds := rounds
  resolves := resolves
  rounds_poly := rounds_poly
  space input := ⨆ reached : {reached // input ∈ dom ∧
      realization.machine.ReachableUnder allows (realization.machine.init input) reached},
    StepClass.HasSize.size realization.state reached.val
  space_le input hinput reached hreach := by
    obtain ⟨bound, -, hbound⟩ := reachable_le
    exact le_ciSup (f := fun reached : {reached // input ∈ dom ∧
        realization.machine.ReachableUnder allows (realization.machine.init input) reached} =>
          StepClass.HasSize.size realization.state reached.val)
      ⟨bound input, by
        rintro _ ⟨reached, rfl⟩
        exact hbound input reached.property.1 reached.val reached.property.2⟩
      ⟨reached, hinput, hreach⟩
  space_poly := by
    obtain ⟨bound, hpoly, hbound⟩ := reachable_le
    exact hpoly.mono fun input => ciSup_le' fun reached =>
      hbound input reached.property.1 reached.val reached.property.2

/-- A function polynomially bounded in the size of a result is polynomially bounded in the input
at every value that a polynomial run returns at a state reachable from an input in its domain. The
returning state fits the space bound, the readout is admissible, and the payload of the left
injection into `β ⊕ p.A` has size polynomial in the size of the injection. -/
theorem PolyRun.exists_result_le [C.IsPolySize] (R : PolyRun C bd allows dom) {g : β → ℕ}
    (hg : StepClass.IsPolyBounded bd.out g) :
    ∃ bound : α → ℕ, StepClass.IsPolyBounded bd.input bound ∧
      ∀ input ∈ dom, ∀ reached value,
        R.machine.ReachableUnder allows (R.machine.init input) reached →
          R.machine.view reached = Sum.inl value → g value ≤ bound input := by
  obtain ⟨c₁, d₁, hhead⟩ := R.head_mem.isPolyBounded_size
  obtain ⟨c₂, d₂, hpayload⟩ := StepClass.exists_size_le_size_inl bd.out bd.pos
  obtain ⟨bound, hbound, hle⟩ := hg.exists_le_of_size_le
    ((R.space_poly.mul_succ_pow c₁ d₁).mul_succ_pow c₂ d₂)
  refine ⟨bound, hbound, fun input hinput reached value hreach hview => hle input value ?_⟩
  refine (hpayload value).trans ?_
  have hsize : StepClass.HasSize.size bd.head (R.machine.head reached) ≤
      c₁ * (StepClass.HasSize.size R.state reached + 1) ^ d₁ := hhead reached
  rw [head_eq_inl_of_view R.machine hview] at hsize
  gcongr
  exact hsize.trans (by gcongr; exact R.space_le input hinput reached hreach)

/-- A polynomial run that implements `program` bounds the program's unit-charge cost over the
allowed answers by its rounds, at every input in its domain. It is the forward direction of
`DynComputation.Implements.resolvesInUnder_init_iff_costUnder_le`; `PolyRun.ofImplements` uses the
reverse direction. -/
theorem PolyRun.costUnder_le_rounds (R : PolyRun C bd allows dom) {program : α → FreeM p β}
    (himplements : R.machine.Implements program) {input : α} (hinput : input ∈ dom) :
    FreeM.costUnder (fun _ => (1 : ℕ∞)) allows (program input) ≤ R.rounds input :=
  (himplements.resolvesInUnder_init_iff_costUnder_le allows _ input).mp (R.resolves input hinput)

/-! ## Polynomial realizability -/

/-- `program` has a polynomial run on `dom`: some `PolyRun C bd allows dom` has a machine that
implements it. This is `IsRealizableBy` with the bounds of a polynomial run on the rounds and on
the state, over the answers that `allows` admits, from the inputs in `dom`. The machine implements
the program on every input. The closure rules in `PolyFun/Realizability/PolyRunClosure.lean` and
the loop files derive it along the binds, calls, branches and loops of a program. -/
def IsPolyRealizableOn (C : StepClass.{u, v}) [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize]
    (bd : Boundary C p α β) (allows : ∀ position, p.B position → Prop) (dom : Set α)
    (program : α → FreeM p β) : Prop :=
  ∃ R : PolyRun C bd allows dom, R.machine.Implements program

namespace IsPolyRealizableOn

variable {program program' : α → FreeM p β}

/-- Polynomial realizability depends on the program family only through its values. -/
theorem congr (h : IsPolyRealizableOn C bd allows dom program)
    (hprog : ∀ input, program input = program' input) :
    IsPolyRealizableOn C bd allows dom program' := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, fun input => (hprog input) ▸ hR input⟩

/-- A program with a polynomial run is realizable. -/
theorem isRealizableBy (h : IsPolyRealizableOn C bd allows dom program) :
    IsRealizableBy C bd program := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R.toRealization, hR⟩

/-- A polynomial run on `s` is one on every smaller set of inputs, `PolyRun.mono`. -/
theorem mono (h : IsPolyRealizableOn C bd allows s program) (hts : t ⊆ s) :
    IsPolyRealizableOn C bd allows t program := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R.mono hts, hR⟩

/-- A polynomial run covers fewer allowed answers: it returns within the same rounds, and the
states that fewer answers reach fit the same space bound. -/
theorem mono_allows {allows' : ∀ position, p.B position → Prop}
    (h : IsPolyRealizableOn C bd allows dom program)
    (hallows : ∀ position direction, allows' position direction → allows position direction) :
    IsPolyRealizableOn C bd allows' dom program := by
  obtain ⟨R, hR⟩ := h
  exact ⟨{ R with
    resolves := fun input hinput => (R.resolves input hinput).mono_allows hallows
    space_le := fun input hinput reached hreach =>
      R.space_le input hinput reached (hreach.mono_allows hallows) }, hR⟩

end IsPolyRealizableOn

/-- A program has a polynomial run exactly when an admissible realization implements it, the
program's unit-charge cost over the allowed answers is polynomially bounded on the domain, and so
is the size of every state reachable along allowed answers. The bound on rounds is a condition on
the program alone, `FreeM.costUnder`: a machine that implements the program returns within it
(`DynComputation.Implements.resolvesInUnder_init_iff_costUnder_le`). -/
theorem isPolyRealizableOn_iff_exists_realization {program : α → FreeM p β} :
    IsPolyRealizableOn C bd allows dom program ↔
      ∃ realization : Realization C bd, realization.machine.Implements program ∧
        (∃ rounds : α → ℕ, StepClass.IsPolyBounded bd.input rounds ∧ ∀ input ∈ dom,
          FreeM.costUnder (fun _ => (1 : ℕ∞)) allows (program input) ≤ rounds input) ∧
        ∃ bound : α → ℕ, StepClass.IsPolyBounded bd.input bound ∧ ∀ input ∈ dom, ∀ reached,
          realization.machine.ReachableUnder allows (realization.machine.init input) reached →
            StepClass.HasSize.size realization.state reached ≤ bound input := by
  constructor
  · rintro ⟨R, hR⟩
    exact ⟨R.toRealization, hR,
      ⟨R.rounds, R.rounds_poly, fun _ hinput => R.costUnder_le_rounds hR hinput⟩,
      R.space, R.space_poly, R.space_le⟩
  · rintro ⟨realization, hR, ⟨rounds, hpoly, hcost⟩, bound, hbound, hle⟩
    exact ⟨PolyRun.ofImplements realization hR rounds hpoly hcost bound hle hbound, hR⟩

end DynSystem.DynComputation

end PFunctor
