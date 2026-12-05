/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
-- frontier: CslibFrontier.Computability.Probabilistic.PPT.Capture

public import PolyFunFrontier.Realizability.Adequacy.Sigma
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
import CslibFrontier.Computability.Probabilistic.PPT.Capture

/-!
# Calls to a handler of a monomial interface

The interface `monomial X Y` has one kind of request: a payload `x : X`, answered by a value of
type `Y`. A handler of it is one procedure `X → ProbComp Y`, such as a sampler whose request
carries its parameters. Answered requests are encoded by `PFunctor.encMonomialIdx encX encY`, the
payload paired with the answer.

`PFunctor.Equiv.punitSigma` presents `monomial X Y` by the one kind of `PUnit`, so `SigmaAccess`
at that presentation bundles what its calls need. `SigmaAccess.of_isPPTOn_monomial` proves it from
one `IsPPTOn` certificate of the handler, with the payload encoding as the encoding of positions
and `encMonomialIdx` as that of answered requests. The presentation sends a payload and an answer
to themselves (`PFunctor.Equiv.punitSigma_equivA_mk`, `PFunctor.Equiv.punitSigma_equivB_symm_mk`).
So `isPolyRealizableOn_handledCall` at the one kind is the call `FreeM.lift (query input)`
followed by a map of the input and the answer.
`isPolyRealizableOn_monomialCall` states it with the map in `<$>` form, and
`isPolyRealizableOn_monomialLift` states the call alone. Each takes a polynomial-time payload map,
and the call with a map also a polynomial-time map on the input and the answer. The tag test and
the bound on results come from the access, on every domain. The forms with silent calls are
`isPolyRealizableWithSilentOn_monomialCall` and `isPolyRealizableWithSilentOn_monomialLift`.

## Main definitions

* `PFunctor.encMonomialIdx`: answered requests of `monomial X Y` as pairs of a payload and an
  answer.

## Main statements

* `PFunctor.DynSystem.DynComputation.SigmaAccess.of_isPPTOn_monomial`: a strict PPT handler of
  `monomial X Y` gives everything its calls need.
* `PFunctor.DynSystem.DynComputation.isPolyRealizableOn_monomialCall`,
  `PFunctor.DynSystem.DynComputation.isPolyRealizableWithSilentOn_monomialCall`: one call followed
  by a map of the input and the answer, as a step of a derivation.
* `PFunctor.DynSystem.DynComputation.isPolyRealizableOn_monomialLift`,
  `PFunctor.DynSystem.DynComputation.isPolyRealizableWithSilentOn_monomialLift`: one call, as a
  step of a derivation.
-/

public section

open Turing.MultiTapeTM

namespace PFunctor

variable {X Y : Type}

/-- Answered requests of `monomial X Y`: the payload in the encoding `encX` paired with the answer
in the encoding `encY`. -/
@[expose] def encMonomialIdx (encX : X ↪ List Bool) (encY : Y ↪ List Bool) :
    (monomial X Y).Idx ↪ List Bool :=
  encOfEquiv (Equiv.sigmaEquivProd X Y) (encPair encX encY)

end PFunctor

namespace PFunctor.DynSystem.DynComputation

open Cslib Cslib.Probability StepClass

variable {X Y : Type} {encX : X ↪ List Bool} {encY : Y ↪ List Bool}
  {handler : Handler ProbComp (monomial X Y)}

/-- A strict PPT handler of `monomial X Y` gives everything that its calls need, at the
presentation by the one kind of `PUnit`. Payloads and positions are encoded by `encX`, answers by
`encY`, and answered requests by `encMonomialIdx encX encY`. -/
theorem SigmaAccess.of_isPPTOn_monomial (h : IsPPTOn encX encY handler) :
    SigmaAccess .punitSigma (fun _ => encX) (fun _ => encY) handler encX
      (encMonomialIdx encX encY) := by
  have hpair : ComputableInPolyTime (Equiv.sigmaEquivProd X Y) (encMonomialIdx encX encY)
      (encPair encX encY) := .of_eq fun _ => (encOfEquiv_apply _ _ _).symm
  exact { isPPTOn := h.map_with (.of_eq fun _ => encOfEquiv_apply _ _ _)
          position := (ComputableInPolyTime.fst encX encY).comp hpair
          request := fun ⟨⟩ => .of_eq fun _ => by rw [Equiv.punitSigma_equivA_mk]
          answer := fun ⟨⟩ => (((ComputableInPolyTime.optionSome encY).comp
            (ComputableInPolyTime.snd encX encY)).comp hpair).of_enc_eq fun ⟨_, _⟩ => by
              rw [Equiv.punitSigma_idxEquiv_symm_mk]
              exact congrArg (encOption encY) (untag_mk _ _) }

variable {α β : Type} [DecidableEq X] {query : α → X} {s : Set α}

/-- One call to the handler of `monomial X Y` at the payload `query input`, followed by `g input`
at the answer, is a step of a derivation on every domain, over the answers the handler can give. It
is `isPolyRealizableOn_handledCall` at the one kind of the presentation. -/
theorem isPolyRealizableOn_monomialCall {bd : Boundary multiTapePolyTime (monomial X Y) α β}
    (access : SigmaAccess .punitSigma (fun _ => encX) (fun _ => encY) handler bd.pos bd.idx)
    (hquery : ComputableInPolyTime query bd.input encX) {g : α → Y → β}
    (hg : ComputableInPolyTime (fun pair : α × Y => g pair.1 pair.2) (encPair bd.input encY)
      bd.out) :
    IsPolyRealizableOn multiTapePolyTime bd
      (fun position answer => answer ∈ (ProbComp.eval (handler position)).support) s fun input =>
        g input <$> FreeM.lift (P := monomial X Y) (query input) :=
  (isPolyRealizableOn_handledCall access PUnit.unit hquery hg).congr fun _ => by
    rw [Equiv.punitSigma_equivA_mk]
    -- `simp` indexes the answer type `(monomial X Y).B _` as `Y`, so the lemma names its family.
    simp only [Equiv.punitSigma_equivB_symm_mk (F := fun _ => monomial X Y), bind_pure_comp]

/-- One call to the handler of `monomial X Y`, followed by a map of the input and the answer, is a
step of a derivation with silent calls on every domain, at the silent encodings. -/
theorem isPolyRealizableWithSilentOn_monomialCall
    {bd : Boundary multiTapePolyTime (monomial X Y) α β}
    (access : SigmaAccess .punitSigma (fun _ => encX) (fun _ => encY) handler bd.pos bd.idx)
    (hquery : ComputableInPolyTime query bd.input encX) {g : α → Y → β}
    (hg : ComputableInPolyTime (fun pair : α × Y => g pair.1 pair.2) (encPair bd.input encY)
      bd.out) :
    IsPolyRealizableWithSilentOn multiTapePolyTime bd.withSilent
      (fun position answer => answer ∈ (ProbComp.eval (handler position)).support) s fun input =>
        g input <$> FreeM.lift (P := monomial X Y) (query input) :=
  (isPolyRealizableOn_monomialCall access hquery hg).withSilent access.position

/-- One call to the handler of `monomial X Y` at the payload `query input`, returning the answer,
is a step of a derivation on every domain. The answers are encoded as results. -/
theorem isPolyRealizableOn_monomialLift {bd : Boundary multiTapePolyTime (monomial X Y) α Y}
    (access : SigmaAccess .punitSigma (fun _ => encX) (fun _ => bd.out) handler bd.pos bd.idx)
    (hquery : ComputableInPolyTime query bd.input encX) :
    IsPolyRealizableOn multiTapePolyTime bd
      (fun position answer => answer ∈ (ProbComp.eval (handler position)).support) s fun input =>
        FreeM.lift (P := monomial X Y) (query input) :=
  (isPolyRealizableOn_monomialCall access hquery (ComputableInPolyTime.snd _ _)).congr fun _ =>
    id_map _

/-- One call to the handler of `monomial X Y`, returning the answer, is a step of a derivation with
silent calls on every domain, at the silent encodings. -/
theorem isPolyRealizableWithSilentOn_monomialLift
    {bd : Boundary multiTapePolyTime (monomial X Y) α Y}
    (access : SigmaAccess .punitSigma (fun _ => encX) (fun _ => bd.out) handler bd.pos bd.idx)
    (hquery : ComputableInPolyTime query bd.input encX) :
    IsPolyRealizableWithSilentOn multiTapePolyTime bd.withSilent
      (fun position answer => answer ∈ (ProbComp.eval (handler position)).support) s fun input =>
        FreeM.lift (P := monomial X Y) (query input) :=
  (isPolyRealizableOn_monomialLift access hquery).withSilent access.position

end PFunctor.DynSystem.DynComputation
