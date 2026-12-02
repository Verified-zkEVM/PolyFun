/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Display.Chart
public import PolyFun.PFunctor.Display.Coalgebra
public import PolyFun.PFunctor.Dynamical.Responder

/-!
# Proof-relevant contracts for responders

A display `S` over an interface `P` attaches a precondition type to each query and a
postcondition type that depends on the query, its precondition witness and the answer.
`Display.responder S` is the induced display over the responder interface `P ⊸ y`. A base position
of `P ⊸ y` is an answer section for `P`. A displayed position over it maps every query and
precondition witness to postcondition evidence for the answer. Its displayed direction is that
precondition witness. A displayed responder coalgebra must therefore supply a witness at the next
state for every state witness, query and precondition witness.

This is the PolyFun form of the dependent Mealy contract of Aberlé. It uses the `Responder` and
`DynSystem` state presentation and the generic `Display.Coalgebra`, and introduces no separate
record for dependent machines.

This notion is not `DynSystem.SafetyRefinement`. A displayed responder coalgebra preserves
proof-relevant data over one system's states and answers. A safety refinement is a
proposition-valued relation between two systems, together with obligations on initial states,
assumptions and safety.

## Main definitions

* `PFunctor.Display.responder`: the display over `P ⊸ y` induced by a display over `P`.
* `PFunctor.Display.responderChart`: the chart that forgets the contract evidence.
* `PFunctor.Display.responderCoalgebraEquiv`: a displayed responder coalgebra is the same as a
  function that, for each state, witness, query and precondition, gives postcondition evidence
  and the witness for the next state.

## Implementation notes

`responderChart` is a chart, not a lens: lifting a bare query backwards would require an element
of `S.position a`, which may be empty.

## References

Aberlé [Abe26]; see `REFERENCES.md`.
-/

@[expose] public section

universe uA uB uC uD uE uF

namespace PFunctor
namespace Display

variable {P : PFunctor.{uA, uB}}

/-- The responder display induced by a display over the query interface.

Above an answer-section `answer : (P ⊸ y).A`, a displayed position sends every
query and precondition witness to answer-dependent postcondition evidence.
The displayed direction remembers the supplied precondition witness, because
the displayed continuation may depend on it. -/
def responder (S : Display.{uA, uB, uC, uD} P) :
    Display.{max uA uB, max uA uB, max uA uC uD, uC} (P ⊸ y.{uA, uB}) where
  position answer :=
    (a : P.A) → (c : S.position a) →
      S.direction a c (answer.toFunB a PUnit.unit)
  direction _answer _contract query := S.position query.1

@[simp]
theorem responder_position (S : Display.{uA, uB, uC, uD} P) (answer : (P ⊸ y.{uA, uB}).A) :
    (responder S).position answer =
      ((a : P.A) → (c : S.position a) →
        S.direction a c (answer.toFunB a PUnit.unit)) :=
  rfl

@[simp]
theorem responder_direction (S : Display.{uA, uB, uC, uD} P) (answer : (P ⊸ y.{uA, uB}).A)
    (contract : (responder S).position answer) (query : (P ⊸ y.{uA, uB}).B answer) :
    (responder S).direction answer contract query = S.position query.1 :=
  rfl

/-- The canonical chart that forgets responder-contract evidence. -/
def responderChart (S : Display.{uA, uB, uC, uD} P) :
    Chart (responder S).total (P ⊸ y.{uA, uB}) :=
  (responder S).forget

@[simp]
theorem responderChart_toFunA (S : Display.{uA, uB, uC, uD} P) (answer : (P ⊸ y.{uA, uB}).A)
    (contract : (responder S).position answer) :
    (responderChart S).toFunA ⟨answer, contract⟩ = answer :=
  rfl

@[simp]
theorem responderChart_toFunB (S : Display.{uA, uB, uC, uD} P) (answer : (P ⊸ y.{uA, uB}).A)
    (contract : (responder S).position answer) (query : (P ⊸ y.{uA, uB}).B answer)
    (precondition : (responder S).direction answer contract query) :
    (responderChart S).toFunB ⟨answer, contract⟩ ⟨query, precondition⟩ = query :=
  rfl

/-- A displayed responder coalgebra is exactly the local dependent Mealy
application obligation of Aberlé [Abe26].

This is the object-action form of that obligation. The equivalence is stated
for the `Responder` coalgebra map `R.out`, and it introduces no separate
displayed dynamical-system structure. -/
def responderCoalgebraEquiv (S : Display.{uA, uB, uC, uD} P) {C : Type uE} (R : Responder C P)
    (F : C → Type uF) :
    Coalgebra (responder S) R.out F ≃
      ((state : C) → F state → (a : P.A) → (c : S.position a) →
        S.direction a c (R.answer state a) × F (R.next state a)) where
  toFun := fun displayed state witness a c =>
    let step := displayed state witness
    ⟨step.1 a c, step.2 ⟨a, PUnit.unit⟩ c⟩
  invFun := fun obligation state witness =>
    ⟨fun a c => (obligation state witness a c).1, fun
      | ⟨a, PUnit.unit⟩, c => (obligation state witness a c).2⟩
  left_inv displayed := by
    funext state witness
    rfl
  right_inv obligation := by
    funext state witness a c
    rfl

@[simp]
theorem responderCoalgebraEquiv_postcondition (S : Display.{uA, uB, uC, uD} P)
    {C : Type uE} (R : Responder C P) (F : C → Type uF)
    (displayed : Coalgebra (responder S) R.out F)
    (state : C) (witness : F state) (a : P.A) (c : S.position a) :
    ((responderCoalgebraEquiv S R F) displayed state witness a c).1 =
      (displayed state witness).1 a c :=
  rfl

@[simp]
theorem responderCoalgebraEquiv_next (S : Display.{uA, uB, uC, uD} P)
    {C : Type uE} (R : Responder C P) (F : C → Type uF)
    (displayed : Coalgebra (responder S) R.out F)
    (state : C) (witness : F state) (a : P.A) (c : S.position a) :
    ((responderCoalgebraEquiv S R F) displayed state witness a c).2 =
      (displayed state witness).2 ⟨a, PUnit.unit⟩ c :=
  rfl

@[simp]
theorem responderCoalgebraEquiv_symm_postcondition (S : Display.{uA, uB, uC, uD} P)
    {C : Type uE} (R : Responder C P) (F : C → Type uF)
    (obligation :
      (state : C) → F state → (a : P.A) → (c : S.position a) →
        S.direction a c (R.answer state a) × F (R.next state a))
    (state : C) (witness : F state) (a : P.A) (c : S.position a) :
    ((responderCoalgebraEquiv S R F).symm obligation state witness).1 a c =
      (obligation state witness a c).1 :=
  rfl

@[simp]
theorem responderCoalgebraEquiv_symm_next (S : Display.{uA, uB, uC, uD} P)
    {C : Type uE} (R : Responder C P) (F : C → Type uF)
    (obligation :
      (state : C) → F state → (a : P.A) → (c : S.position a) →
        S.direction a c (R.answer state a) × F (R.next state a))
    (state : C) (witness : F state) (a : P.A) (c : S.position a) :
    ((responderCoalgebraEquiv S R F).symm obligation state witness).2
        ⟨a, PUnit.unit⟩ c =
      (obligation state witness a c).2 :=
  rfl

end Display
end PFunctor
