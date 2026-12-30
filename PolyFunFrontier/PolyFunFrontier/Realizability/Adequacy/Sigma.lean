/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words

public import PolyFunFrontier.Realizability.Adequacy.Derivation
public import PolyFunFrontier.ToCslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import PolyFun.Realizability.PolyRunClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

/-!
# Polynomial runs over signatures with kinds of request

A signature with kinds of request is the indexed sum
`PFunctor.sigma fun t => monomial (Payload t) (Answer t)` over a type `Kind`. A request of kind
`t` is `sigma.mk t x` for a payload `x : Payload t`, and its answer has type `Answer t`.
`Handler.sigma` answers each kind with its own procedure. Requests are encoded by
`encSigma encKind encPayload`, the framed kind followed by the payload. Answered requests are
encoded by `PFunctor.encSigmaIdx`, the framed request followed by the answer in the encoding of its
kind.

A signature is often written as an inductive type of requests with an answer type for each
constructor. An equivalence `e : PFunctor.sigma (fun t => monomial (Payload t) (Answer t)) ≃ₚ P`
presents such an interface `P` by kinds: it sends a payload of kind `t` to a request of `P` and
an answer to that request back to an answer of kind `t`. Every statement below is over an interface
with a presentation. The indexed sum is presented by `PFunctor.Equiv.refl`.

What a polynomial run needs follows from the presentation and one certificate per kind.
`Handler.isPPTOn_sigma` turns strict PPT procedures for finitely many kinds into the handler
certificate of `PolyRun.isPPTOn`. `SigmaAccess` bundles that certificate with the polynomial-time
maps that calls use. `SigmaAccess.of_isPPTOn` proves it for the indexed sum, and
`SigmaAccess.of_equiv` carries it to a presented interface whose handler has the laws of the
procedures. The encodings of the presented interface are those of the indexed sum, through the
presentation. `PolyRun.handledCall` is the `PolyRun.call` of one request of a fixed kind. It takes
a polynomial-time payload map and a polynomial-time map on the input and the typed answer, and
supplies the tag test and the bound on results itself, on every domain of inputs.
`isPolyRealizableOn_handledCall` and `isPolyRealizableWithSilentOn_handledCall` are the same call as
steps of a derivation. A call rule over `P + y`, such as `isPolyRealizableWithSilentOn_call`, takes
an answer map that reads the answer indices of `P + y`. `SigmaAccess.exists_answer_silent` gives
one for each kind at the silent encoding.

## Main definitions

* `PFunctor.encSigmaIdx`: answered requests as the framed request followed by the answer.
* `PFunctor.DynSystem.DynComputation.SigmaAccess`: the handler certificate and the polynomial-time
  maps that calls use, at given position and index encodings.
* `PFunctor.DynSystem.DynComputation.PolyRun.handledCall`: the polynomial run of one request of a
  fixed kind.

## Main statements

* `PFunctor.Handler.isPPTOn_sigma`: strict PPT procedures for finitely many kinds give a strict
  PPT handler at the position and index encodings.
* `PFunctor.DynSystem.DynComputation.SigmaAccess.of_isPPTOn`: the same procedures give everything
  that calls need.
* `PFunctor.DynSystem.DynComputation.SigmaAccess.of_equiv`: what calls need over the indexed sum
  carries to a presented interface.
* `PFunctor.DynSystem.DynComputation.PolyRun.implements_handledCall`: the run of a call of a fixed
  kind implements the program that makes the request and applies the map to the answer.
* `PFunctor.DynSystem.DynComputation.isPolyRealizableOn_handledCall`,
  `PFunctor.DynSystem.DynComputation.isPolyRealizableWithSilentOn_handledCall`: the call as a step
  of a derivation.
* `PFunctor.DynSystem.DynComputation.SigmaAccess.exists_answer_silent`: a polynomial-time answer
  map of a call of a fixed kind on the answer indices of `P + y`.

## Implementation notes

`Handler.isPPTOn_sigma` goes through `Handler.isPPTOn_of_finite_cases`, whose payload maps are
total. It selects among the kinds whose payload type is nonempty, so it needs no hypothesis on the
payload types. In the same way, the answer map of `PolyRun.handledCall` reads an answer of another
kind as an arbitrary answer of the call's kind, which exists because the handler answers the
call's request.
-/

public section

open Turing.MultiTapeTM

namespace PFunctor

variable {Kind : Type} {Payload Answer : Kind → Type}

/-- Answered requests of a signature with kinds: the request in the encoding `position`, framed,
followed by the answer in the encoding of its kind. -/
@[expose] def encSigmaIdx
    (position : (PFunctor.sigma fun t => monomial (Payload t) (Answer t)).A ↪ List Bool)
    (encAnswer : ∀ t, Answer t ↪ List Bool) :
    (PFunctor.sigma fun t => monomial (Payload t) (Answer t)).Idx ↪ List Bool :=
  encSigma position fun request => encAnswer (sigma.fst request)

end PFunctor

namespace PFunctor.DynSystem.DynComputation

open Cslib Cslib.Probability StepClass

variable {Kind : Type} {Payload Answer : Kind → Type}

/-! ## The handler certificate -/

/-- A handler built with `Handler.sigma` from strict PPT procedures, one for each of finitely many
kinds, is strict PPT. The encodings frame the kind before the payload and the request before the
answer, and the certificate has the form that `PolyRun.isPPTOn` takes. -/
theorem _root_.PFunctor.Handler.isPPTOn_sigma [Finite Kind] (encKind : Kind ↪ List Bool)
    {encPayload : ∀ t, Payload t ↪ List Bool} {encAnswer : ∀ t, Answer t ↪ List Bool}
    {procedure : ∀ t, Handler ProbComp (monomial (Payload t) (Answer t))}
    (hprocedure : ∀ t, IsPPTOn (encPayload t) (encAnswer t) (procedure t)) :
    IsPPTOn (encSigma encKind encPayload) (encSigmaIdx (encSigma encKind encPayload) encAnswer)
      fun position => (fun answer =>
        (⟨position, answer⟩ : (PFunctor.sigma fun t => monomial (Payload t) (Answer t)).Idx)) <$>
          Handler.sigma procedure position := by
  classical
  rcases isEmpty_or_nonempty (Σ t, Payload t) with hempty | ⟨⟨t₀, x₀⟩⟩
  · exact (ComputableInPolyTime.of_finite (encIn := encSigma encKind encPayload)
      (encOut := encSigmaIdx (encSigma encKind encPayload) encAnswer)
      fun position : (Σ t, Payload t) => isEmptyElim position).isPPTOn.congr
      fun position => isEmptyElim position
  -- Only kinds with a payload reach the handler, and each of them has a payload to fall back on.
  let Tag := {t : Kind // Nonempty (Payload t)}
  let kindTag (t : Kind) : Tag := if h : Nonempty (Payload t) then ⟨t, h⟩ else ⟨t₀, ⟨x₀⟩⟩
  have hkindTag (position : Σ t, Payload t) :
      kindTag position.1 = ⟨position.1, ⟨position.2⟩⟩ := by
    have hnonempty : Nonempty (Payload position.1) := ⟨position.2⟩
    simp only [kindTag, hnonempty, ↓reduceDIte]
  let payload (s : Tag)
      (position : (PFunctor.sigma fun t => monomial (Payload t) (Answer t)).A) : Payload s.val :=
    (untag s.val position).getD (Classical.choice s.property)
  have hpayload (s : Tag) :
      ComputableInPolyTime (payload s) (encSigma encKind encPayload) (encPayload s.val) :=
    (ComputableInPolyTime.untag encKind encPayload s.val).optionGetDWithInput (.const _)
  refine (Handler.sigma procedure).isPPTOn_of_finite_cases (tagEncoding := encFinite Tag)
    (payloadEncoding := fun s => encPayload s.val) (answerEncoding := fun s => encAnswer s.val)
    (tag := fun position => ⟨sigma.fst position, ⟨sigma.snd position⟩⟩) (payload := payload)
    (procedure := fun s => procedure s.val)
    (reply := fun s position answer => ⟨sigma.mk s.val (payload s position), answer⟩)
    (((ComputableInPolyTime.of_finite kindTag).comp
      (ComputableInPolyTime.sigmaFst encKind encPayload)).of_enc_eq
        fun position => congrArg _ (hkindTag position).symm)
    hpayload (fun s => hprocedure s.val) (fun s => ?_) ?_
  · exact (((ComputableInPolyTime.sigmaMk encKind encPayload s.val).comp
      ((hpayload s).comp (ComputableInPolyTime.fst _ _))).prod
        (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => rfl
  · rintro ⟨t, x⟩
    have hx : payload ⟨t, ⟨x⟩⟩ (sigma.mk t x) = x := by
      change (untag t (⟨t, x⟩ : Σ t, Payload t)).getD _ = x
      rw [untag_mk, Option.getD_some]
    exact congrArg (fun y => ProbComp.eval ((fun answer => (⟨sigma.mk t y, answer⟩ :
      (PFunctor.sigma fun t => monomial (Payload t) (Answer t)).Idx)) <$> procedure t y)) hx.symm

/-! ## What a call needs -/

/-- What calls over an interface `P` with a presentation `e` by kinds need at the position and index
encodings `pos` and `idx`. A request of kind `t` with payload `x` is `e.equivA (sigma.mk t x)`, and
an answered request is read through the inverse of `e.idxEquiv` as a request of the indexed sum with
an answer of its kind. `SigmaAccess` holds the handler certificate of `PolyRun.isPPTOn` and the
polynomial-time maps that read the request of an answered request, build a request of each kind from
its payload, and read an answer of each kind. `SigmaAccess.of_isPPTOn` and `SigmaAccess.of_equiv`
prove it. -/
structure SigmaAccess {P : PFunctor.{0, 0}}
    (e : PFunctor.sigma (fun t => monomial (Payload t) (Answer t)) ≃ₚ P)
    (encPayload : ∀ t, Payload t ↪ List Bool) (encAnswer : ∀ t, Answer t ↪ List Bool)
    (handler : Handler ProbComp P) (pos : P.A ↪ List Bool) (idx : P.Idx ↪ List Bool) : Prop where
  /-- The handler is strict PPT at the position and index encodings. -/
  isPPTOn : IsPPTOn pos idx fun position => (fun answer => (⟨position, answer⟩ : P.Idx)) <$>
    handler position
  /-- The request of an answered request is read in polynomial time. -/
  position : ComputableInPolyTime (fun index : P.Idx => index.1) idx pos
  /-- A request of each kind is built from its payload in polynomial time. -/
  request (t : Kind) : ComputableInPolyTime
    (fun payload => e.equivA (sigma.mk (F := fun t => monomial (Payload t) (Answer t)) t payload))
    (encPayload t) pos
  /-- An answer of each kind is read in polynomial time, as an optional value that is present at
  the answered requests of that kind. -/
  answer (t : Kind) : ComputableInPolyTime
    (fun index : P.Idx => untag t (⟨sigma.fst (e.idxEquiv.symm index).1,
      (e.idxEquiv.symm index).2⟩ : Σ t, Answer t)) idx (encOption (encAnswer t))

/-- Strict PPT procedures, one for each of finitely many kinds, give everything that calls over the
indexed sum need, at the encodings that frame the kind before the payload and the request before
the answer. -/
theorem SigmaAccess.of_isPPTOn [Finite Kind] (encKind : Kind ↪ List Bool)
    {encPayload : ∀ t, Payload t ↪ List Bool} {encAnswer : ∀ t, Answer t ↪ List Bool}
    {procedure : ∀ t, Handler ProbComp (monomial (Payload t) (Answer t))}
    (hprocedure : ∀ t, IsPPTOn (encPayload t) (encAnswer t) (procedure t)) :
    SigmaAccess (.refl _) encPayload encAnswer (Handler.sigma procedure)
      (encSigma encKind encPayload) (encSigmaIdx (encSigma encKind encPayload) encAnswer) where
  isPPTOn := Handler.isPPTOn_sigma encKind hprocedure
  position := ComputableInPolyTime.sigmaFst _ _
  request t := ComputableInPolyTime.sigmaMk encKind encPayload t
  answer t := (ComputableInPolyTime.untag encKind encAnswer t).comp
    ((((ComputableInPolyTime.sigmaFst encKind encPayload).comp
      (ComputableInPolyTime.sigmaFst _ _)).prod
        (ComputableInPolyTime.sigmaView _ encBits
          (fun request answer => encAnswer (sigma.fst request) answer)
          fun _ _ => rfl).snd').of_enc_eq fun _ => rfl)

section OfEquiv

variable {P : PFunctor.{0, 0}} {encPayload : ∀ t, Payload t ↪ List Bool}
  {encAnswer : ∀ t, Answer t ↪ List Bool}
  {handler : Handler ProbComp (PFunctor.sigma fun t => monomial (Payload t) (Answer t))}
  {pos : (PFunctor.sigma fun t => monomial (Payload t) (Answer t)).A ↪ List Bool}
  {idx : (PFunctor.sigma fun t => monomial (Payload t) (Answer t)).Idx ↪ List Bool}

/-- What calls over the indexed sum need carries to an interface `P` that `e` presents by kinds.
The encodings of `P` are those of the indexed sum through `e`, and the handler of `P` answers each
request with the law of the handler of the indexed sum, its answers mapped by `e.equivB`
(`hlaw`). -/
theorem SigmaAccess.of_equiv (access : SigmaAccess (.refl _) encPayload encAnswer handler pos idx)
    (e : PFunctor.sigma (fun t => monomial (Payload t) (Answer t)) ≃ₚ P)
    (handlerP : Handler ProbComp P)
    (hlaw : ∀ request, ProbComp.eval (handlerP (e.equivA request)) =
      ProbComp.eval (e.equivB request <$> handler request)) :
    SigmaAccess e encPayload encAnswer handlerP (encOfEquiv e.equivA.symm pos)
      (encOfEquiv e.idxEquiv.symm idx) where
  isPPTOn := by
    refine ((access.isPPTOn.preprocess (prepare := e.equivA.symm)
      (ComputableInPolyTime.of_eq fun _ => rfl)).map (f := e.idxEquiv)
        (ComputableInPolyTime.of_eq fun index =>
          congrArg idx (e.idxEquiv.symm_apply_apply index))).congr fun position => ?_
    generalize hrequest : e.equivA.symm position = request
    obtain rfl : position = e.equivA request := e.equivA.symm_apply_eq.mp hrequest
    refine ((ProbComp.eval_map _ _).trans ((congrArg (PMF.map _) (ProbComp.eval_map _ _)).trans
      (PMF.map_comp _ _ _))).trans ?_
    refine Eq.trans ?_ ((ProbComp.eval_map _ _).trans (congrArg (PMF.map _) (hlaw request))).symm
    exact ((congrArg (PMF.map fun answer => (⟨e.equivA request, answer⟩ : P.Idx))
      (ProbComp.eval_map (e.equivB request) (handler request))).trans (PMF.map_comp _ _ _)).symm
  position := (access.position.comp (ComputableInPolyTime.of_eq (f := e.idxEquiv.symm)
    fun _ => rfl)).of_enc_eq fun index => by simp
  request t := (access.request t).of_enc_eq fun _ => by simp
  answer t := (access.answer t).comp (ComputableInPolyTime.of_eq (f := e.idxEquiv.symm)
    fun _ => rfl)

end OfEquiv

/-! ## A call of a fixed kind -/

section HandledCall

variable {P : PFunctor.{0, 0}} {α β : Type}
  {e : PFunctor.sigma (fun t => monomial (Payload t) (Answer t)) ≃ₚ P}

/-- An answer of kind `t` at an input. It exists because the handler answers the request of kind
`t` built from the input, and it is the same answer at every input. -/
private noncomputable def defaultAnswer
    (e : PFunctor.sigma (fun t => monomial (Payload t) (Answer t)) ≃ₚ P)
    (handler : Handler ProbComp P) (t : Kind) (payload : α → Payload t) (input : α) : Answer t :=
  Classical.choice ⟨(e.equivB (sigma.mk t (payload input))).symm
    (ProbComp.eval (handler (e.equivA (sigma.mk t (payload input))))).support_nonempty.some⟩

/-- The answer map of a call of kind `t`: `g` at the input and the answer of kind `t`, with the
answer of `defaultAnswer` at an answered request of another kind. -/
private noncomputable def callAnswer
    (e : PFunctor.sigma (fun t => monomial (Payload t) (Answer t)) ≃ₚ P)
    (handler : Handler ProbComp P) (t : Kind) (payload : α → Payload t) (g : α × Answer t → β)
    (pair : α × P.Idx) : β :=
  g (pair.1, (untag t (⟨sigma.fst (e.idxEquiv.symm pair.2).1, (e.idxEquiv.symm pair.2).2⟩ :
    Σ t, Answer t)).getD (defaultAnswer e handler t payload pair.1))

/-- The answer map of a call reads the answer of an answered request of the call's kind. -/
private theorem callAnswer_mk (handler : Handler ProbComp P) (t : Kind) (payload : α → Payload t)
    (g : α × Answer t → β) (input : α) (answer : P.B (e.equivA (sigma.mk t (payload input)))) :
    callAnswer e handler t payload g (input, ⟨e.equivA (sigma.mk t (payload input)), answer⟩) =
      g (input, (e.equivB (sigma.mk t (payload input))).symm answer) := by
  simp only [callAnswer]
  rw [PFunctor.Equiv.idxEquiv_symm_mk]
  have h : untag t (⟨t, (e.equivB (sigma.mk t (payload input))).symm answer⟩ : Σ t, Answer t) =
      some ((e.equivB (sigma.mk t (payload input))).symm answer) := untag_mk t _
  exact congrArg (fun found => g (input, found.getD (defaultAnswer e handler t payload input))) h

variable {encPayload : ∀ t, Payload t ↪ List Bool} {encAnswer : ∀ t, Answer t ↪ List Bool}
  {bd : Boundary multiTapePolyTime P α β} {handler : Handler ProbComp P}

/-- The answer map of a call runs in polynomial time. The answer it falls back on is the same at
every input, so it is a constant. -/
private theorem computableInPolyTime_callAnswer
    (access : SigmaAccess e encPayload encAnswer handler bd.pos bd.idx) (t : Kind)
    (payload : α → Payload t) {g : α × Answer t → β}
    (hg : ComputableInPolyTime g (encProd bd.input (encAnswer t)) bd.out) :
    ComputableInPolyTime (callAnswer e handler t payload g) (encProd bd.input bd.idx) bd.out := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ComputableInPolyTime.of_finite _
  · obtain ⟨input₀⟩ := hα
    exact hg.comp ((ComputableInPolyTime.fst _ _).prod
      (((access.answer t).comp (ComputableInPolyTime.snd _ _)).optionGetDWithInput
        (.const (defaultAnswer e handler t payload input₀))))

variable [DecidableEq P.A] (access : SigmaAccess e encPayload encAnswer handler bd.pos bd.idx)
  (t : Kind) {payload : α → Payload t} {g : α × Answer t → β} {s : Set α}
  (hpayload : ComputableInPolyTime payload bd.input (encPayload t))
  (hg : ComputableInPolyTime g (encProd bd.input (encAnswer t)) bd.out)

/-- The polynomial run on `s` of one request of kind `t` against the handler of `access`: the
request built from the payload `payload input`, then the value `g (input, answer)` at its typed
answer. It is `PolyRun.call`, with the tag test from `access.position` and the bound on results
from the handler certificate `access.isPPTOn`, and takes one round (`PolyRun.handledCall_rounds`).
The answers it covers are those the handler can give, as in `PolyRun.isPPTOn`. -/
noncomputable def PolyRun.handledCall : PolyRun multiTapePolyTime bd
    (fun position answer => answer ∈ (ProbComp.eval (handler position)).support) s :=
  PolyRun.call (query := fun input => e.equivA (sigma.mk t (payload input)))
    ((access.request t).comp hpayload) (computableInPolyTime_callAnswer access t payload hg)
    (Lens.isAdmissible_id_multiTapePolyTime bd access.position)
    (PolyRun.exists_size_answer_le_of_isPPTOn bd handler access.isPPTOn
      ((access.request t).comp hpayload) (computableInPolyTime_callAnswer access t payload hg))

/-- A call takes one round. -/
@[simp] theorem PolyRun.handledCall_rounds (input : α) :
    (PolyRun.handledCall access t hpayload hg (s := s)).rounds input = 1 :=
  PolyRun.call_rounds _ _ _ _ input

/-- The run of a call of kind `t` implements the program that makes the request of kind `t` with
payload `payload input` and returns `g` at the input and the answer of kind `t`. -/
theorem PolyRun.implements_handledCall :
    (PolyRun.handledCall access t hpayload hg (s := s)).machine.Implements fun input =>
      (FreeM.lift (P := P) (e.equivA (sigma.mk t (payload input)))).bind fun answer =>
        FreeM.pure (g (input, (e.equivB (sigma.mk t (payload input))).symm answer)) := by
  have hprogram : (fun input =>
      (FreeM.lift (P := P) (e.equivA (sigma.mk t (payload input)))).bind fun answer =>
        FreeM.pure (g (input, (e.equivB (sigma.mk t (payload input))).symm answer))) =
      fun input =>
        (FreeM.lift (P := P) (e.equivA (sigma.mk t (payload input)))).bind fun answer =>
          FreeM.pure (callAnswer e handler t payload g
            (input, ⟨e.equivA (sigma.mk t (payload input)), answer⟩)) := by
    funext input
    congr 1
    funext answer
    exact congrArg FreeM.pure (callAnswer_mk handler t payload g input answer).symm
  rw [hprogram]
  exact PolyRun.implements_call ((access.request t).comp hpayload)
    (computableInPolyTime_callAnswer access t payload hg) _ _

include access hpayload hg

/-- A call of kind `t` is a step of a derivation: the program that makes the request of kind `t`
with payload `payload input` and returns `g` at the input and the answer has a polynomial run on
every domain, over the answers the handler can give. -/
theorem isPolyRealizableOn_handledCall :
    IsPolyRealizableOn multiTapePolyTime bd
      (fun position answer => answer ∈ (ProbComp.eval (handler position)).support) s fun input =>
        FreeM.lift (P := P) (e.equivA (sigma.mk t (payload input))) >>= fun answer =>
          pure (g (input, (e.equivB (sigma.mk t (payload input))).symm answer)) :=
  ⟨PolyRun.handledCall access t hpayload hg, PolyRun.implements_handledCall access t hpayload hg⟩

/-- A call of kind `t` is a step of a derivation with silent calls on every domain, at the silent
encodings. -/
theorem isPolyRealizableWithSilentOn_handledCall :
    IsPolyRealizableWithSilentOn multiTapePolyTime bd.withSilent
      (fun position answer => answer ∈ (ProbComp.eval (handler position)).support) s fun input =>
        FreeM.lift (P := P) (e.equivA (sigma.mk t (payload input))) >>= fun answer =>
          pure (g (input, (e.equivB (sigma.mk t (payload input))).symm answer)) :=
  (isPolyRealizableOn_handledCall access t hpayload hg).withSilent access.position

end HandledCall

/-! ## The answer of a call over `P + y` -/

section SilentAnswer

variable {P : PFunctor.{0, 0}} {e : PFunctor.sigma (fun t => monomial (Payload t) (Answer t)) ≃ₚ P}
  {encPayload : ∀ t, Payload t ↪ List Bool} {encAnswer : ∀ t, Answer t ↪ List Bool}
  {handler : Handler ProbComp P} {pos : P.A ↪ List Bool} {idx : P.Idx ↪ List Bool}

/-- An answer map of a call of kind `t` on the answer indices of `P + y`, in the form that
`isPolyRealizableWithSilentOn_call` takes. It runs in polynomial time on a payload paired with an
index at the silent encoding. Paired with the payload `x` and an answer index of the request of
kind `t` at `x`, it returns the answer of that index, read as an answer of kind `t`. -/
theorem SigmaAccess.exists_answer_silent
    (access : SigmaAccess e encPayload encAnswer handler pos idx) (t : Kind) :
    ∃ answer : Payload t × (P + y.{0, 0}).Idx → Answer t,
      ComputableInPolyTime answer (encProd (encPayload t) (encSilentIdx idx)) (encAnswer t) ∧
        ∀ x d, answer (x, ⟨.inl (e.equivA (sigma.mk t x)), d⟩) =
          (e.equivB (sigma.mk t x)).symm d := by
  -- A kind without a payload needs no answer. Otherwise the handler answers a request of the kind,
  -- which gives a fixed answer. The map reads the answer of kind `t` at an answered request of that
  -- kind, and returns the fixed answer at every other index, the silent one included.
  rcases isEmpty_or_nonempty (Payload t) with hempty | hnonempty
  · exact ⟨fun pair => isEmptyElim pair.1, ComputableInPolyTime.of_finite _,
      fun x => isEmptyElim x⟩
  obtain ⟨x₀⟩ := hnonempty
  obtain ⟨d₀, -⟩ := (ProbComp.eval (handler (e.equivA (sigma.mk t x₀)))).support_nonempty
  -- The answer of kind `t` at an answered request of `P`, and none at the silent index.
  let read (index : (P + y.{0, 0}).Idx) : Option (Answer t) :=
    Sum.elim (fun index : P.Idx => untag t (⟨sigma.fst (e.idxEquiv.symm index).1,
      (e.idxEquiv.symm index).2⟩ : Σ t, Answer t)) (fun _ => none) (silentIdxEquiv index)
  have hread : ComputableInPolyTime read (encSilentIdx idx) (encOption (encAnswer t)) :=
    (ComputableInPolyTime.sumElim (access.answer t) (.const none)).comp
      (ComputableInPolyTime.of_eq (f := silentIdxEquiv) fun _ => rfl)
  refine ⟨fun pair => (read pair.2).getD ((e.equivB (sigma.mk t x₀)).symm d₀),
    (hread.comp (ComputableInPolyTime.snd _ _)).optionGetDWithInput (.const _), fun x d => ?_⟩
  change (untag t (⟨sigma.fst (e.idxEquiv.symm ⟨e.equivA (sigma.mk t x), d⟩).1,
    (e.idxEquiv.symm ⟨e.equivA (sigma.mk t x), d⟩).2⟩ : Σ t, Answer t)).getD _ = _
  rw [PFunctor.Equiv.idxEquiv_symm_mk]
  exact congrArg (fun found => found.getD ((e.equivB (sigma.mk t x₀)).symm d₀))
    (untag_mk (Z := Answer) t ((e.equivB (sigma.mk t x)).symm d))

end SilentAnswer

end PFunctor.DynSystem.DynComputation
