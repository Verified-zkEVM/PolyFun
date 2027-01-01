/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Oracle.Codec

public import PolyFunFrontier.Realizability.Adequacy.OracleDerivation
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
import CslibFrontier.Tactic.PolyTime

/-!
# Typed oracles through codecs

cslib-frontier presents a typed oracle interface to its word oracle through a codec
(`Cslib.OracleCodec`): each query is sent as a request on a word, and each reply is encoded as a
word. A program over the typed interface becomes a word program by relabelling along one lens,
`Lens.ofCodec c cap dec`: a query goes to its request, and a word reply comes back as the decoding
of its first `cap q` bits. cslib-frontier's own lowering `OracleCodec.toWord` is that relabelling
(`OracleCodec.toWord_eq_mapLens`).

Derivations stay over the typed interface. At the typed boundary (`typedBoundary`) an answer index
is encoded through its query and the encoding of its reply, so a run that keeps typed answers keeps
words of the codec's reply length. The lens is admissible from the typed boundary into the
standard word boundary given the three certificates of cslib-frontier's one-call rule
`IsOraclePPTOn.queryWord`: the request, the cap and the re-encoded decoded reply are computed in
polynomial time (`Lens.ofCodec_isAdmissible`). Oracle adequacy along a lens then makes a derived
typed program strict oracle PPT once lowered
(`IsPolyRealizableWithSilentOn.isOraclePPTOn_ofCodec`).

Against the word oracle that the codec presents for a typed oracle (`OracleCodec.functionOracle`),
the lowered program runs as the typed program, when every encoded reply fits its cap and decoding
inverts encoding (`runWith_wordOracle_mapLens_ofCodec`). That is handler transport along the lens
(`FreeM.liftM_mapLens`), and names no machine.

## Main definitions

* `PFunctor.probOracle`: the interface of cslib-frontier's programs `ProbOracleComp spec`, with
  draws and typed calls; `wordOracle Operation` is its word case.
* `PFunctor.Lens.ofCodec`: the lens of a codec, a reply cap and a reply decoder.
* `PFunctor.DynSystem.DynComputation.typedBoundary`: the boundary of a typed interface at a query
  encoding and a codec.

## Main statements

* `PFunctor.Lens.ofCodec_isAdmissible`: the lens of a codec is admissible into the standard word
  boundary.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.isOraclePPTOn_ofCodec`: a typed
  program derived at the typed boundary is strict oracle PPT once lowered along the codec.
* `Cslib.OracleCodec.toWord_eq_mapLens`: cslib-frontier's lowering is the relabelling along the
  lens.
* `PFunctor.DynSystem.DynComputation.runWith_wordOracle_mapLens_ofCodec`: the lowered program
  runs as the typed program against the codec's word oracle.
-/

@[expose] public section

open Turing.MultiTapeTM

open Cslib Cslib.Probability

/-- The interface of cslib-frontier's programs `ProbOracleComp spec`: `Sum.inl n` draws uniformly
from `Fin (n + 1)`, and `Sum.inr q` calls the external oracle on the query `q`. -/
abbrev PFunctor.probOracle {Q : Type} (spec : Q → Type) : PFunctor.{0, 0} :=
  ⟨ℕ ⊕ Q, probOracleSpec spec⟩

namespace PFunctor

variable {Op Q : Type} {spec : Q → Type}

/-- The lens of a codec: a draw stays a draw, a query goes to its request, and a reply comes back
as the decoding of its first `cap q` bits. -/
def Lens.ofCodec (c : OracleCodec Op Q spec) (cap : Q → ℕ) (dec : (q : Q) → List Bool → spec q) :
    Lens (probOracle spec) (wordOracle Op) :=
  Sum.map id c.encodeQuery ⇆ fun
    | Sum.inl _ => id
    | Sum.inr q => fun reply : List Bool => dec q (reply.take (cap q))

variable (c : OracleCodec Op Q spec) (cap : Q → ℕ) (dec : (q : Q) → List Bool → spec q)

@[simp] theorem Lens.ofCodec_toFunA_inl (n : ℕ) :
    (Lens.ofCodec c cap dec).toFunA (Sum.inl n) = Sum.inl n := rfl

@[simp] theorem Lens.ofCodec_toFunA_inr (q : Q) :
    (Lens.ofCodec c cap dec).toFunA (Sum.inr q) = Sum.inr (c.encodeQuery q) := rfl

@[simp] theorem Lens.ofCodec_toFunB_inr (q : Q)
    (reply : (wordOracle Op).B (Sum.inr (c.encodeQuery q))) :
    (Lens.ofCodec c cap dec).toFunB (Sum.inr q) reply = dec q ((reply : List Bool).take (cap q)) :=
  rfl

/-- The lens of a codec reads at most `cap q` bits of a reply to the request of `q`. -/
theorem Lens.ofCodec_readsReplyPrefix :
    (Lens.ofCodec c cap dec).ReadsReplyPrefix (Sum.elim (fun _ => 0) cap) := by
  rintro (n | q) call h reply
  · cases h
  · cases h
    change dec q (reply.take (cap q)) = dec q ((reply.take (cap q)).take (cap q))
    rw [List.take_take, min_self]

/-- The lens of a codec sends fair draws to fair draws. -/
theorem Lens.ofCodec_mem_fairPositions {position : (probOracle spec).A}
    (h : position ∈ DynSystem.DynComputation.fairPositions) :
    (Lens.ofCodec c cap dec).toFunA position ∈ DynSystem.DynComputation.fairPositions := by
  rcases position with m | q
  · intro n hn
    exact h n (congrArg Sum.inl (Sum.inl_injective hn))
  · intro n hn
    cases hn

end PFunctor

namespace PFunctor.DynSystem.DynComputation

open StepClass

variable {α β Op Q : Type} {spec : Q → Type}

/-! ## The typed boundary -/

section Boundary

variable (c : OracleCodec Op Q spec)

/-- An answer index of a typed interface as its position with its answer: the answer to a draw
read as a number, and the answer to a call as its query with the encoding of its reply. -/
def typedIndex : (probOracle spec).Idx → (ℕ × ℕ) ⊕ (Q × List Bool)
  | ⟨Sum.inl n, i⟩ => Sum.inl (n, Fin.val (n := n + 1) i)
  | ⟨Sum.inr q, answer⟩ => Sum.inr (q, c.encodeReply q answer)

theorem typedIndex_injective : Function.Injective (typedIndex c) := by
  rintro ⟨_ | q, i⟩ ⟨_ | q', i'⟩ h <;>
    simp only [typedIndex, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, h⟩ := h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h))
  · obtain ⟨rfl, h⟩ := h
    exact Sigma.ext rfl (heq_of_eq ((c.encodeReply q).injective h))

/-- The encoding of a flat answer index of a typed interface, given an encoding of the queries. -/
abbrev typedIndexWordEncoding (query : Q ↪ List Bool) :
    (ℕ × ℕ) ⊕ (Q × List Bool) ↪ List Bool :=
  encSum (encProd encUnary encUnary) (encProd query encBits)

/-- The encoding of the answer indices of a typed interface. -/
def typedIndexEncoding (query : Q ↪ List Bool) : (probOracle spec).Idx ↪ List Bool :=
  (⟨typedIndex c, typedIndex_injective c⟩ : (probOracle spec).Idx ↪ _).trans
    (typedIndexWordEncoding query)

/-- The boundary of a typed interface: positions as tagged draw sizes and queries, and answer
indices through `typedIndex`. -/
def typedBoundary (query : Q ↪ List Bool) (input : α ↪ List Bool) (out : β ↪ List Bool) :
    Boundary multiTapePolyTime (probOracle spec) α β :=
  ⟨input, out, encSum encUnary query, typedIndexEncoding c query⟩

/-- At the typed boundary the position of an answer index is read in polynomial time, as the call
and loop rules need. -/
theorem typedBoundary.computableInPolyTime_fst (query : Q ↪ List Bool) (input : α ↪ List Bool)
    (out : β ↪ List Bool) :
    ComputableInPolyTime (fun index : (probOracle spec).Idx => index.1)
      (typedBoundary c query input out).idx (typedBoundary c query input out).pos := by
  have hflat : ComputableInPolyTime
      (Sum.elim (fun draw : ℕ × ℕ => (Sum.inl draw.1 : ℕ ⊕ Q)) fun call : Q × List Bool =>
        Sum.inr call.1)
      (typedIndexWordEncoding query) (encSum encUnary query) := by
    polytime
  refine (hflat.comp (ComputableInPolyTime.of_eq (f := typedIndex c) fun _ => rfl)).of_enc_eq ?_
  rintro ⟨_ | _, _⟩ <;> rfl

end Boundary

/-! ## Admissibility -/

section Admissible

variable [DecidableEq Op] (c : OracleCodec Op Q spec) (cap : Q → ℕ)
  (dec : (q : Q) → List Bool → spec q)

/-- The decoded reply to a query, re-encoded: the word that the typed index of the answer
carries. -/
def reencode (x : Q × List Bool) : List Bool :=
  c.encodeReply x.1 (dec x.1 (x.2.take (cap x.1)))

/-- The pullback of the lens of a codec on a readout and an index read through `wordIndex`. -/
def codecPullFlat :
    (β ⊕ (ℕ ⊕ Q)) × ((ℕ × ℕ) ⊕ ((Op × List Bool) × List Bool)) →
      Option ((ℕ × ℕ) ⊕ (Q × List Bool)) := fun x =>
  x.1.elim (fun _ => none) fun position => position.elim
    (fun m => x.2.elim (fun draw => if draw.1 = m then some (Sum.inl draw) else none)
      fun _ => none)
    (fun q => x.2.elim (fun _ => none) fun reply =>
      if reply.1 = c.encodeQuery q then some (Sum.inr (q, reencode c cap dec (q, reply.2)))
      else none)

/-- The pullback of the lens of a codec, read through `typedIndex` and `wordIndex`, is
`codecPullFlat`. -/
theorem map_typedIndex_pullHeadIdx_ofCodec
    (x : (β ⊕ (probOracle spec).A) × (wordOracle Op).Idx) :
    ((Lens.ofCodec c cap dec).pullHeadIdx β x).map (typedIndex c) =
      codecPullFlat c cap dec (x.1, wordIndex x.2) := by
  obtain ⟨head, ⟨position, direction⟩⟩ := x
  rcases head with value | m | q
  · rfl
  · rcases position with n | call
    · by_cases h : n = m
      · subst h
        refine (congrArg (Option.map (typedIndex c))
          (Lens.pullHeadIdx_inr_toFunA (Lens.ofCodec c cap dec) β (Sum.inl n) direction)).trans ?_
        exact (ite_eq_left rfl).symm
      · refine (congrArg (Option.map (typedIndex c)) (Lens.pullHeadIdx_inr_of_ne
          (Lens.ofCodec c cap dec) β (Sum.inl m) (index := ⟨Sum.inl n, direction⟩)
          fun e => h (Sum.inl_injective e))).trans ?_
        exact (ite_eq_right h).symm
    · exact (congrArg (Option.map (typedIndex c)) (Lens.pullHeadIdx_inr_of_ne
        (Lens.ofCodec c cap dec) β (Sum.inl m) (index := ⟨Sum.inr call, direction⟩)
        fun e => nomatch e))
  · rcases position with n | call
    · exact (congrArg (Option.map (typedIndex c)) (Lens.pullHeadIdx_inr_of_ne
        (Lens.ofCodec c cap dec) β (Sum.inr q) (index := ⟨Sum.inl n, direction⟩)
        fun e => nomatch e))
    · by_cases h : call = c.encodeQuery q
      · subst h
        refine (congrArg (Option.map (typedIndex c))
          (Lens.pullHeadIdx_inr_toFunA (Lens.ofCodec c cap dec) β (Sum.inr q) direction)).trans ?_
        exact (ite_eq_left rfl).symm
      · refine (congrArg (Option.map (typedIndex c)) (Lens.pullHeadIdx_inr_of_ne
          (Lens.ofCodec c cap dec) β (Sum.inr q) (index := ⟨Sum.inr call, direction⟩)
          fun e => h (Sum.inr_injective e))).trans ?_
        exact (ite_eq_right h).symm

variable {c cap dec}

/-- The lens of a codec is admissible from the typed boundary into the standard word boundary when
the request of a query, the cap and the re-encoded decoded reply are computed in polynomial time:
the premises of cslib-frontier's one-call rule `IsOraclePPTOn.queryWord`. -/
theorem _root_.PFunctor.Lens.ofCodec_isAdmissible {query : Q ↪ List Bool}
    {operation : Op ↪ List Bool} {input : α ↪ List Bool} {out : β ↪ List Bool}
    (henc : ComputableInPolyTime c.encodeQuery query (encProd operation encBits))
    (hreply : ComputableInPolyTime (reencode c cap dec) (encProd query encBits) encBits) :
    (Lens.ofCodec c cap dec).IsAdmissible multiTapePolyTime (typedBoundary c query input out)
      (wordBoundary operation input out).pos (wordBoundary operation input out).idx where
  onPos := by
    have hflat : ComputableInPolyTime
        (Sum.elim (fun n : ℕ => (Sum.inl n : ℕ ⊕ (Op × List Bool)))
          fun q : Q => Sum.inr (c.encodeQuery q))
        (encSum encUnary query) (encSum encUnary (encProd operation encBits)) := by
      polytime
    exact hflat.of_enc_eq fun position => by rcases position with _ | _ <;> rfl
  onPull := by
    have hflat : ComputableInPolyTime (codecPullFlat (β := β) c cap dec)
        (encProd (encSum out (encSum encUnary query)) (wordIndexWordEncoding operation))
        (encOption (typedIndexWordEncoding query)) := by
      unfold codecPullFlat
      polytime
    have hdecode : ComputableInPolyTime (wordIndex (Operation := Op))
        (wordIndexEncoding operation) (wordIndexWordEncoding operation) :=
      .of_eq fun _ => rfl
    refine (hflat.comp ((ComputableInPolyTime.fst _ _).prod
      (hdecode.comp (ComputableInPolyTime.snd _ _)))).of_enc_eq fun x => ?_
    change encOption (typedIndexEncoding c query) ((Lens.ofCodec c cap dec).pullHeadIdx β x) =
      encOption (typedIndexWordEncoding query) (codecPullFlat c cap dec (x.1, wordIndex x.2))
    rw [← map_typedIndex_pullHeadIdx_ofCodec]
    cases (Lens.ofCodec c cap dec).pullHeadIdx β x <;> rfl

end Admissible

/-! ## Adequacy -/

section Adequacy

variable [DecidableEq Op] [DecidableEq Q] {c : OracleCodec Op Q spec} {cap : Q → ℕ}
  {dec : (q : Q) → List Bool → spec q} {query : Q ↪ List Bool} {operation : Op ↪ List Bool}
  {input : α ↪ List Bool} {out : β ↪ List Bool}

/-- **Typed oracle adequacy.** A program over a typed interface, derived with silent calls on every
input at the typed boundary, is strict oracle PPT once lowered along a codec. The request of a
query, the cap and the re-encoded decoded reply are computed in polynomial time, the derivation
covers every decoded reply, and the program's draws are fair bits. -/
theorem IsPolyRealizableWithSilentOn.isOraclePPTOn_ofCodec [Finite Op]
    {allows : ∀ position, (probOracle spec).B position → Prop}
    {program : α → ProbOracleComp spec β}
    (h : IsPolyRealizableWithSilentOn multiTapePolyTime
      (typedBoundary c query input out).withSilent allows Set.univ program)
    (henc : ComputableInPolyTime c.encodeQuery query (encProd operation encBits))
    (hcap : ComputableInPolyTime cap query encUnary)
    (hreply : ComputableInPolyTime (reencode c cap dec) (encProd query encBits) encBits)
    (hallows : ∀ position direction,
      allows position ((Lens.ofCodec c cap dec).toFunB position direction))
    (hcoins : ∀ a, (program a).CallsIn fairPositions) :
    IsOraclePPTOn input out fun a => (program a).mapLens (Lens.ofCodec c cap dec) :=
  h.isOraclePPTOn_mapLens (operation := operation) (Lens.ofCodec_isAdmissible henc hreply) hallows
    (Lens.ofCodec_readsReplyPrefix c cap dec) (ComputableInPolyTime.sumElim (.const 0) hcap)
    fun a => (hcoins a).mono fun _ => Lens.ofCodec_mem_fairPositions c cap dec

end Adequacy

/-! ## Behaviour against the codec's word oracle -/

section Semantics

variable {c : OracleCodec Op Q spec} {cap : Q → ℕ} {dec : (q : Q) → List Bool → spec q}

/-- Against the word oracle that the codec presents for a typed oracle, the lowered program runs as
the typed program, when every encoded reply fits its cap and decoding inverts encoding. -/
theorem runWith_wordOracle_mapLens_ofCodec {State γ : Type}
    (oracle : (q : Q) → StateT State PMF (spec q))
    (hcap : ∀ q answer, (c.encodeReply q answer).length ≤ cap q)
    (hdec : ∀ q answer, dec q (c.encodeReply q answer) = answer)
    (program : ProbOracleComp spec γ) (s : State) :
    ProbOracleComp.runWith (c.functionOracle oracle)
        ((program.mapLens (Lens.ofCodec c cap dec) : FunctionOracleComp Op γ)) s =
      ProbOracleComp.runWith oracle program s := by
  induction program generalizing s with
  | pure _ => rfl
  | liftBind position rest ih =>
      rcases position with n | q
      · exact congrArg _ (funext fun result => ih _ _)
      · change ((c.functionOracle oracle (c.encodeQuery q)) s).bind (fun result =>
            ProbOracleComp.runWith (c.functionOracle oracle)
              ((rest (dec q (result.1.take (cap q)))).mapLens (Lens.ofCodec c cap dec)) result.2) =
          (oracle q s).bind fun result => ProbOracleComp.runWith oracle (rest result.1) result.2
        rw [OracleCodec.functionOracle_encodeQuery]
        change ((oracle q s).map fun result => (c.encodeReply q result.1, result.2)).bind _ = _
        rw [PMF.bind_map]
        refine congrArg _ (funext fun result => ?_)
        simp only [Function.comp_apply, List.take_of_length_le (hcap q result.1), hdec]
        exact ih _ _

end Semantics

end PFunctor.DynSystem.DynComputation

namespace Cslib.OracleCodec

variable {Op Q R α : Type} (c : OracleCodec Op Q fun _ => R)

/-- cslib-frontier's lowering of a typed program is its relabelling along the lens of the codec. -/
theorem toWord_eq_mapLens (cap : Q → ℕ) (dec : Q → List Bool → R)
    (program : ProbOracleComp (fun _ : Q => R) α) :
    c.toWord cap dec program = program.mapLens (PFunctor.Lens.ofCodec c cap dec) := by
  induction program with
  | pure _ => rfl
  | liftBind position rest ih =>
      rcases position with n | q
      · change PFunctor.FreeM.liftBind (Sum.inl n) (fun i => c.toWord cap dec (rest i)) = _
        exact congrArg _ (funext ih)
      · change PFunctor.FreeM.liftBind (Sum.inr (c.encodeQuery q))
          (fun reply => c.toWord cap dec (rest (dec q (List.take (cap q) reply)))) = _
        exact congrArg _ (funext fun reply => ih _)

end Cslib.OracleCodec
