/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Tactic.PolyTime

public import PolyFunFrontier.Realizability.Adequacy.Derivation
public import PolyFunFrontier.Realizability.Adequacy.Oracle
import CslibFrontier.Tactic.PolyTime

/-!
# Oracle adequacy of derivations

A program over an interface `p` reaches cslib-frontier's word oracle along a lens
`lens : Lens p (wordOracle Operation)`: each position becomes a draw or a call on a word, and each
reply comes back as an answer of `p`. This module turns a polynomial run of the program, and a
derivation of it, into a strict oracle PPT certificate of the relabelled program
`program.mapLens lens`.

The lens needs four properties. It is admissible into the standard word boundary
(`wordBoundary`): the call is computed from the position, and the answer from the reply, in
polynomial time. It pulls back only answers the run covers. It reads at most `cap position` bits of
each reply, for a `cap` computed in unary in polynomial time (`Lens.ReadsReplyPrefix`). And the
program's draws become fair bits (`fairPositions`). The run relabelled along the lens
(`PolyRun.wrap`) covers every answer and has the same states, rounds and space. The space bound
bounds `cap` at every reachable state by a limit computed from the input (`PolyRun.exists_limit`),
so the relabelled run reads a polynomial prefix of each reply and `PolyRun.isOraclePPTOn` applies
(`PolyRun.isOraclePPTOn_mapLens`).

A derivation with silent calls, `IsPolyRealizableWithSilentOn`, gives a run over `p + y`. Its
silent calls become discarded fair bits, which change no run against any oracle, so the
certificate is about the program as written
(`IsPolyRealizableWithSilentOn.isOraclePPTOn_mapLens`).

A program written against the word oracle itself, under replies bounded by a function of their
call (`replyBounded bound`), is the case of the lens that cuts each reply to its bound
(`truncLens bound`). A typed oracle interface reaches the word oracle along the lens of a codec
(`PolyFunFrontier.Realizability.Adequacy.OracleCodec`).

## Main definitions

* `PFunctor.DynSystem.DynComputation.wordBoundary`: the standard boundary of the word oracle
  interface, with `wordBoundary.access : WordAccess (wordBoundary operation input out)`.
* `PFunctor.DynSystem.DynComputation.fairPositions`: the positions at which a draw is a fair bit.
* `PFunctor.Lens.ReadsReplyPrefix`: a lens into the word oracle reads a bounded prefix of each
  reply.
* `PFunctor.DynSystem.DynComputation.replyBounded`: the replies to a call of length at most the
  bound of the call, and every answer to a draw.
* `PFunctor.DynSystem.DynComputation.replyLens`, `PFunctor.DynSystem.DynComputation.truncLens`: the
  lens that maps each reply by a function of its call, and the one that cuts each reply to the
  bound of its call.

## Main statements

* `PFunctor.DynSystem.DynComputation.PolyRun.isOraclePPTOn_mapLens`: a polynomial run on every
  input, relabelled along a lens with the four properties, gives `IsOraclePPTOn` for the
  relabelled program.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.isOraclePPTOn_mapLens`: the same
  for a derivation with silent calls.
* `PFunctor.DynSystem.DynComputation.PolyRun.isOraclePPTOn_of_replyBounded` and
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.isOraclePPTOn_of_replyBounded`:
  the case of `truncLens bound`, for programs over the word oracle under bounded replies.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace PFunctor.DynSystem.DynComputation

open Cslib Cslib.Probability StepClass

variable {α β : Type} {Operation : Type}

/-! ## The standard boundary -/

section Boundary

/-- An index of the word oracle interface as its position with its answer, the answer to a draw
read as a number. -/
def wordIndex : (wordOracle Operation).Idx → (ℕ × ℕ) ⊕ ((Operation × List Bool) × List Bool)
  | ⟨Sum.inl n, i⟩ => Sum.inl (n, Fin.val (n := n + 1) i)
  | ⟨Sum.inr call, reply⟩ => Sum.inr (call, reply)

@[simp] theorem wordIndex_inl (n : ℕ) (i : (wordOracle Operation).B (Sum.inl n)) :
    wordIndex ⟨Sum.inl n, i⟩ = Sum.inl (n, Fin.val (n := n + 1) i) := rfl

@[simp] theorem wordIndex_inr (call : Operation × List Bool)
    (reply : (wordOracle Operation).B (Sum.inr call)) :
    wordIndex ⟨Sum.inr call, reply⟩ = Sum.inr (call, (reply : List Bool)) := rfl

theorem wordIndex_injective : Function.Injective (wordIndex (Operation := Operation)) := by
  rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ h <;>
    simp only [wordIndex, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, h⟩ := h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h))
  · obtain ⟨rfl, rfl⟩ := h
    rfl

/-- The encoding of a position with its answer, given an encoding of the operations. -/
abbrev wordIndexWordEncoding (operation : Operation ↪ List Bool) :
    (ℕ × ℕ) ⊕ ((Operation × List Bool) × List Bool) ↪ List Bool :=
  encSum (encProd encUnary encUnary) (encProd (encProd operation encBits) encBits)

/-- The encoding of the indices of the word oracle interface. -/
def wordIndexEncoding (operation : Operation ↪ List Bool) :
    (wordOracle Operation).Idx ↪ List Bool :=
  (⟨wordIndex, wordIndex_injective⟩ : (wordOracle Operation).Idx ↪ _).trans
    (wordIndexWordEncoding operation)

/-- The standard boundary of the word oracle interface: positions in cslib-frontier's request form
and indices through `wordIndex`. -/
def wordBoundary (operation : Operation ↪ List Bool) (input : α ↪ List Bool)
    (out : β ↪ List Bool) : Boundary multiTapePolyTime (wordOracle Operation) α β :=
  ⟨input, out, encSum encUnary (encProd operation encBits), wordIndexEncoding operation⟩

/-- The standard boundary gives standard access to the word oracle. -/
def wordBoundary.access (operation : Operation ↪ List Bool) (input : α ↪ List Bool)
    (out : β ↪ List Bool) : WordAccess (wordBoundary operation input out) where
  operation := operation
  request := ComputableInPolyTime.id'
  reply := (ComputableInPolyTime.sumInr (encProd encUnary encUnary) _).of_enc_eq fun _ => rfl
  coin := ComputableInPolyTime.of_finite _

/-- At the standard boundary the position of an answer index is read in polynomial time, as the
loop rules and the identity lens need (`Lens.isAdmissible_id_multiTapePolyTime`). -/
theorem wordBoundary.computableInPolyTime_fst (operation : Operation ↪ List Bool)
    (input : α ↪ List Bool) (out : β ↪ List Bool) :
    ComputableInPolyTime (fun index : (wordOracle Operation).Idx => index.1)
      (wordBoundary operation input out).idx (wordBoundary operation input out).pos := by
  have hflat : ComputableInPolyTime
      (Sum.elim (fun draw : ℕ × ℕ => (Sum.inl draw.1 : ℕ ⊕ (Operation × List Bool)))
        fun reply : (Operation × List Bool) × List Bool => Sum.inr reply.1)
      (wordIndexWordEncoding operation) (encSum encUnary (encProd operation encBits)) := by
    polytime
  refine (hflat.comp (ComputableInPolyTime.of_eq (f := wordIndex) fun _ => rfl)).of_enc_eq ?_
  rintro ⟨_ | _, _⟩ <;> rfl

end Boundary

/-! ## Calls of programs -/

section Calls

/-- The calls of a program over `P + y` are those of its erasure, and the silent calls. -/
theorem _root_.PFunctor.FreeM.callsIn_of_callsIn_liftM_eraseSilent {P : PFunctor.{0, 0}}
    {γ : Type} {t : Set P.A} (x : FreeM (P + y.{0, 0}) γ)
    (h : (x.liftM (Handler.eraseSilent P)).CallsIn t) :
    x.CallsIn {position | position.elim (· ∈ t) fun _ => True} := by
  induction x with
  | pure _ => trivial
  | lift_bind position rest ih =>
      rcases position with position | ⟨⟩
      · obtain ⟨hmem, hrest⟩ := (FreeM.callsIn_liftBind_iff _ _).mp h
        exact (FreeM.callsIn_liftBind_iff _ _).mpr ⟨hmem, fun direction => ih _ (hrest direction)⟩
      · exact (FreeM.callsIn_liftBind_iff _ _).mpr ⟨trivial, fun _ => ih _ h⟩

/-- Restricting the answers of a program keeps its calls among those of the program. -/
theorem _root_.PFunctor.FreeM.CallsIn.restrict {P : PFunctor.{0, 0}} {γ : Type} {t : Set P.A}
    {x : FreeM P γ} (h : x.CallsIn t) (allows : ∀ position, P.B position → Prop) :
    (x.restrict allows).CallsIn t := by
  induction x with
  | pure _ => trivial
  | lift_bind position rest ih =>
      obtain ⟨hmem, hrest⟩ := (FreeM.callsIn_liftBind_iff _ _).mp h
      exact (FreeM.callsIn_liftBind_iff _ _).mpr ⟨hmem, fun direction => ih _ (hrest _)⟩

/-- A program that calls only in `S` calls only in every larger set. -/
theorem _root_.PFunctor.FreeM.CallsIn.mono {P : PFunctor.{0, 0}} {γ : Type} {S T : Set P.A}
    {x : FreeM P γ} (h : x.CallsIn S) (hST : S ⊆ T) : x.CallsIn T :=
  (FreeM.callsIn_iff_forall_mayCall x).2 fun a ha =>
    hST ((FreeM.callsIn_iff_forall_mayCall x).1 h a ha)

end Calls

/-! ## Lenses into the word oracle -/

section LensWord

variable {p : PFunctor.{0, 0}}

/-- The positions of a sampling interface at which a draw is a fair bit: every call, and the draw
from `Fin 2`. -/
def fairPositions {Q : Type} : Set (ℕ ⊕ Q) :=
  {position | ∀ n, position = Sum.inl n → n = 1}

/-- A lens into the word oracle reads at most `cap position` bits of each reply to the call that it
exposes for `position`: replies with the same prefix of that length pull back to the same answer. -/
def _root_.PFunctor.Lens.ReadsReplyPrefix (lens : Lens p (wordOracle Operation))
    (cap : p.A → ℕ) : Prop :=
  ∀ position call (h : Sum.inr call = lens.toFunA position) (reply : List Bool),
    lens.toFunB position (h ▸ (reply : (wordOracle Operation).B (Sum.inr call))) =
      lens.toFunB position
        (h ▸ (reply.take (cap position) : (wordOracle Operation).B (Sum.inr call)))

/-- A lens that reads at most `cap position` bits of a reply pulls back a reply and its prefix of
any length `limit ≥ cap position` to the same answer. -/
theorem _root_.PFunctor.Lens.ReadsReplyPrefix.pullHeadIdx_take [DecidableEq Operation]
    {lens : Lens p (wordOracle Operation)} {cap : p.A → ℕ} (hlens : lens.ReadsReplyPrefix cap)
    (β : Type) (head : β ⊕ p.A) {limit : ℕ}
    (hlimit : ∀ position, head = Sum.inr position → cap position ≤ limit)
    (call : Operation × List Bool) (reply : List Bool) :
    lens.pullHeadIdx β (head, ⟨Sum.inr call, reply⟩) =
      lens.pullHeadIdx β (head, ⟨Sum.inr call, reply.take limit⟩) := by
  rcases head with value | position
  · rfl
  · change (if h : Sum.inr call = lens.toFunA position then
        some (⟨position, lens.toFunB position
          (h ▸ (reply : (wordOracle Operation).B (Sum.inr call)))⟩ : p.Idx)
      else none) = (if h : Sum.inr call = lens.toFunA position then
        some (⟨position, lens.toFunB position
          (h ▸ (reply.take limit : (wordOracle Operation).B (Sum.inr call)))⟩ : p.Idx)
      else none)
    split_ifs with h
    · rw [hlens position call h reply, hlens position call h (reply.take limit), List.take_take,
        Nat.min_eq_left (hlimit position rfl)]
    · rfl

end LensWord

/-! ## Lenses that map replies -/

section ReplyLens

/-- The lens that maps each reply by `f` applied to its call. It fixes the positions and the
answers to draws. -/
def replyLens (f : Operation × List Bool → List Bool → List Bool) :
    Lens (wordOracle Operation) (wordOracle Operation) :=
  id ⇆ fun
    | Sum.inl _ => id
    | Sum.inr call => fun reply : List Bool => f call reply

@[simp] theorem replyLens_toFunA (f : Operation × List Bool → List Bool → List Bool)
    (position : (wordOracle Operation).A) : (replyLens f).toFunA position = position := rfl

@[simp] theorem replyLens_toFunB_inl (f : Operation × List Bool → List Bool → List Bool) (n : ℕ)
    (i : (wordOracle Operation).B (Sum.inl n)) : (replyLens f).toFunB (Sum.inl n) i = i := rfl

@[simp] theorem replyLens_toFunB_inr (f : Operation × List Bool → List Bool → List Bool)
    (call : Operation × List Bool) (reply : (wordOracle Operation).B (Sum.inr call)) :
    (replyLens f).toFunB (Sum.inr call) reply = f call reply := rfl

/-- The answers that a run under bounded replies covers: every answer to a draw, and the replies
to a call of length at most the bound of the call. -/
def replyBounded (bound : Operation × List Bool → ℕ) :
    ∀ position, (wordOracle Operation).B position → Prop
  | Sum.inl _, _ => True
  | Sum.inr call, reply => (reply : List Bool).length ≤ bound call

/-- The lens that cuts each reply to the bound of its call. -/
abbrev truncLens (bound : Operation × List Bool → ℕ) :
    Lens (wordOracle Operation) (wordOracle Operation) :=
  replyLens fun call reply => reply.take (bound call)

/-- A cut reply is a bounded reply. -/
theorem replyBounded_truncLens (bound : Operation × List Bool → ℕ) (position)
    (direction : (wordOracle Operation).B position) :
    replyBounded bound position ((truncLens bound).toFunB position direction) := by
  rcases position with _ | call
  · trivial
  · exact List.length_take_le _ _

/-- `truncLens bound` reads at most `bound call` bits of a reply to `call`. -/
theorem truncLens_readsReplyPrefix (bound : Operation × List Bool → ℕ) :
    (truncLens bound).ReadsReplyPrefix fun position => position.elim (fun _ => 0) bound := by
  rintro (n | call') call h reply
  · cases h
  · cases h
    exact (List.take_take ..).trans (congrArg (reply.take ·) (min_self _)) |>.symm

end ReplyLens

/-! ## Admissibility at the standard boundary -/

section Admissible

variable [DecidableEq Operation]

/-- The pullback of `replyLens f` on a readout and an index read through `wordIndex`: an index
whose position is the readout's position pulls back with its reply mapped by `f`. -/
def replyPullFlat (f : Operation × List Bool → List Bool → List Bool) :
    (β ⊕ (ℕ ⊕ (Operation × List Bool))) × ((ℕ × ℕ) ⊕ ((Operation × List Bool) × List Bool)) →
      Option ((ℕ × ℕ) ⊕ ((Operation × List Bool) × List Bool)) := fun x =>
  x.1.elim (fun _ => none) fun position => position.elim
    (fun m => x.2.elim (fun draw => if draw.1 = m then some (Sum.inl draw) else none)
      fun _ => none)
    (fun call => x.2.elim (fun _ => none) fun reply =>
      if reply.1 = call then some (Sum.inr (call, f call reply.2)) else none)

/-- The pullback of `replyLens f`, read through `wordIndex`, is `replyPullFlat f`. -/
theorem map_wordIndex_pullHeadIdx_replyLens (f : Operation × List Bool → List Bool → List Bool)
    (x : (β ⊕ (wordOracle Operation).A) × (wordOracle Operation).Idx) :
    ((replyLens f).pullHeadIdx β x).map wordIndex = replyPullFlat f (x.1, wordIndex x.2) := by
  obtain ⟨head, ⟨position, direction⟩⟩ := x
  rcases head with value | m | call
  · rfl
  · rcases position with n | call'
    · by_cases h : n = m
      · subst h
        simp only [Lens.pullHeadIdx, replyLens_toFunA, Sum.elim_inr, ↓reduceDIte,
          replyLens_toFunB_inl, replyPullFlat, Sum.elim_inl]
        change some (Sum.inl (n, Fin.val (n := n + 1) direction)) =
          if n = n then some (Sum.inl (n, Fin.val (n := n + 1) direction)) else none
        simp
      · simp only [Lens.pullHeadIdx, replyLens_toFunA, Sum.elim_inr, Sum.inl.injEq, h,
          ↓reduceDIte, Option.map_none, replyPullFlat, Sum.elim_inl]
        change none = if n = m then some (Sum.inl (n, Fin.val (n := n + 1) direction)) else none
        simp [h]
    · simp [Lens.pullHeadIdx, replyPullFlat]
      rfl
  · rcases position with n | call'
    · simp [Lens.pullHeadIdx, replyPullFlat]
      rfl
    · by_cases h : call' = call
      · subst h
        simp only [Lens.pullHeadIdx, replyLens_toFunA, Sum.elim_inr, ↓reduceDIte,
          replyLens_toFunB_inr, replyPullFlat]
        change some (Sum.inr (call', f call' direction)) =
          if call' = call' then some (Sum.inr (call', f call' direction)) else none
        simp
      · simp only [Lens.pullHeadIdx, replyLens_toFunA, Sum.elim_inr, Sum.inr.injEq, h,
          ↓reduceDIte, Option.map_none, replyPullFlat]
        change none = if call' = call then some (Sum.inr (call, f call direction)) else none
        simp [h]

/-- At the standard boundary, `replyLens f` is admissible when `f` is computable in polynomial
time. -/
theorem replyLens_isAdmissible (operation : Operation ↪ List Bool) (input : α ↪ List Bool)
    (out : β ↪ List Bool) {f : Operation × List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun x : (Operation × List Bool) × List Bool => f x.1 x.2)
      (encProd (encProd operation encBits) encBits) encBits) :
    (replyLens f).IsAdmissible multiTapePolyTime (wordBoundary operation input out)
      (wordBoundary operation input out).pos (wordBoundary operation input out).idx where
  onPos := ComputableInPolyTime.id'
  onPull := by
    have hflat : ComputableInPolyTime (replyPullFlat f)
        (encProd (encSum out (encSum encUnary (encProd operation encBits)))
          (wordIndexWordEncoding operation))
        (encOption (wordIndexWordEncoding operation)) := by
      unfold replyPullFlat
      polytime
    have hdecode : ComputableInPolyTime (wordIndex (Operation := Operation))
        (wordIndexEncoding operation) (wordIndexWordEncoding operation) :=
      .of_eq fun _ => rfl
    refine (hflat.comp ((ComputableInPolyTime.fst _ _).prod
      (hdecode.comp (ComputableInPolyTime.snd _ _)))).of_enc_eq fun x => ?_
    change encOption (wordIndexEncoding operation) ((replyLens f).pullHeadIdx β x) =
      encOption (wordIndexWordEncoding operation) (replyPullFlat f (x.1, wordIndex x.2))
    rw [← map_wordIndex_pullHeadIdx_replyLens]
    cases (replyLens f).pullHeadIdx β x <;> rfl

/-- At the standard boundary, `truncLens bound` is admissible when `bound` is computable in
polynomial time with a unary result. -/
theorem truncLens_isAdmissible (operation : Operation ↪ List Bool) (input : α ↪ List Bool)
    (out : β ↪ List Bool) {bound : Operation × List Bool → ℕ}
    (hbound : ComputableInPolyTime bound (encProd operation encBits) encUnary) :
    (truncLens bound).IsAdmissible multiTapePolyTime (wordBoundary operation input out)
      (wordBoundary operation input out).pos (wordBoundary operation input out).idx :=
  replyLens_isAdmissible operation input out (by polytime)

end Admissible

/-! ## Adequacy along a lens -/

section Adequacy

variable {p : PFunctor.{0, 0}} [DecidableEq p.A] {bd : Boundary multiTapePolyTime p α β}
  {allows : ∀ position, p.B position → Prop} {dom : Set α}

/-- A count read off the head of each state that a run reaches is bounded by a limit computed in
unary in polynomial time from the input, when the count is computed in polynomial time from the
head. The head is computed from the state in polynomial time, so the count is polynomial in the
size of the state, which the space bound makes polynomial in the size of the input. -/
theorem PolyRun.exists_limit (run : PolyRun multiTapePolyTime bd allows dom) {cost : β ⊕ p.A → ℕ}
    (hcost : ComputableInPolyTime cost (encSum bd.out bd.pos) encUnary) :
    ∃ limit : α → ℕ, ComputableInPolyTime limit bd.input encUnary ∧
      ∀ a ∈ dom, ∀ reached, run.machine.ReachableUnder allows (run.machine.init a) reached →
        cost (run.machine.head reached) ≤ limit a := by
  have hhead : ComputableInPolyTime (fun state => cost (run.machine.head state)) run.state
      encUnary :=
    hcost.comp run.head_mem
  obtain ⟨c, d, hle⟩ := hhead.polyBounded_length.exists_le
  obtain ⟨c₁, d₁, hspace⟩ := run.space_poly
  refine ⟨fun a => c * (c₁ * ((bd.input a).length + 1) ^ d₁ + 1) ^ d, ?_,
    fun a ha reached hreach => ?_⟩
  · exact ((ComputableInPolyTime.unary_eval (Polynomial.C c *
      (Polynomial.C c₁ * (Polynomial.X + 1) ^ d₁ + 1) ^ d)).comp
      (ComputableInPolyTime.encoding_length bd.input)).of_enc_eq fun a => by simp
  · have hstate : (run.state reached).length ≤ run.space a := run.space_le a ha reached hreach
    have hinput : run.space a ≤ c₁ * ((bd.input a).length + 1) ^ d₁ := hspace a
    calc cost (run.machine.head reached)
        ≤ (encUnary (cost (run.machine.head reached))).length := by
          change _ ≤ (List.replicate _ true).length
          simp
      _ ≤ c * ((run.state reached).length + 1) ^ d := hle reached
      _ ≤ c * (run.space a + 1) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ c * (c₁ * ((bd.input a).length + 1) ^ d₁ + 1) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

variable [DecidableEq Operation] {operation : Operation ↪ List Bool}

/-- **The run behind oracle adequacy along a lens.** A polynomial run on every input over an
interface `p`, relabelled along a lens into the word oracle with the four properties of
`PolyRun.isOraclePPTOn_mapLens`, is a polynomial run at the standard word boundary that covers
every answer, draws only fair bits, reads at most `limit a` bits of each reply for a limit computed
in unary in polynomial time, and implements the relabelled program. These are the premises of
`PolyRun.isOraclePPTOn`.

The run is `PolyRun.wrap` along the lens, with the same states, rounds and space. The limit is
that of `PolyRun.exists_limit` at the cost `cap`. -/
theorem PolyRun.exists_wordRun_mapLens
    (run : PolyRun multiTapePolyTime bd allows Set.univ) {lens : Lens p (wordOracle Operation)}
    (hlens : lens.IsAdmissible multiTapePolyTime bd (wordBoundary operation bd.input bd.out).pos
      (wordBoundary operation bd.input bd.out).idx)
    (hallows : ∀ position direction, allows position (lens.toFunB position direction))
    {cap : p.A → ℕ} (hprefix : lens.ReadsReplyPrefix cap)
    (hcap : ComputableInPolyTime cap bd.pos encUnary)
    {program : α → FreeM p β} (himplements : run.machine.Implements program)
    (hcoins : ∀ a, (program a).CallsIn (lens.toFunA ⁻¹' fairPositions)) :
    ∃ (run' : PolyRun multiTapePolyTime (wordBoundary operation bd.input bd.out)
        (fun _ _ => True) Set.univ) (limit : α → ℕ),
      run'.UsesFairCoins ∧ ComputableInPolyTime limit bd.input encUnary ∧
        run'.ReadsReplyPrefix limit ∧
          run'.machine.Implements fun a => (program a).mapLens lens := by
  have contract : ∀ position direction, (fun _ _ => True) (lens.toFunA position) direction →
      allows position (lens.toFunB position direction) :=
    fun position direction _ => hallows position direction
  obtain ⟨limit, hlimit, hle⟩ := run.exists_limit (cost := Sum.elim (fun _ => 0) cap)
    (ComputableInPolyTime.sumElim (.const 0) hcap)
  refine ⟨run.wrap hlens contract, limit, ?_, hlimit, ?_,
    run.implements_wrap hlens contract himplements⟩
  · intro a reached n hreach hhead
    have hreach' := ReachableUnder.of_wrap contract hreach
    have hwrap := (head_wrap run.machine lens reached).symm.trans hhead
    cases hview : run.machine.view reached with
    | inl value =>
        rw [run.machine.head_eq_inl_of_view hview] at hwrap
        cases hwrap
    | inr query =>
        obtain ⟨position, next⟩ := query
        rw [run.machine.head_eq_inr_of_view hview] at hwrap
        exact himplements.mem_of_reachableUnder ((hcoins a).restrict allows) hreach' hview n
          (Sum.inr_injective hwrap)
  · intro a reached hreach call reply
    have hlimit' : ∀ position, run.machine.head reached = Sum.inr position →
        cap position ≤ limit a := fun position hposition => by
      have := hle a trivial reached (ReachableUnder.of_wrap contract hreach)
      rwa [hposition] at this
    refine (update?_wrap run.machine lens reached (Sum.inr call) reply).trans
      (Eq.trans ?_ (update?_wrap run.machine lens reached (Sum.inr call)
        (reply.take (limit a))).symm)
    exact congrArg (fun pulled => pulled.bind fun index => run.machine.update? (reached, index))
      (hprefix.pullHeadIdx_take β _ hlimit' call reply)

/-- **Oracle adequacy along a lens.** A polynomial run on every input over an interface `p`
relabels along a lens into the word oracle to a strict oracle PPT certificate of the relabelled
program. The lens is admissible into the standard word boundary, every answer it pulls back is one
the run covers, it reads at most `cap position` bits of a reply for a `cap` computed in unary in
polynomial time, and the program's draws become fair bits. The relabelled run is that of
`PolyRun.exists_wordRun_mapLens`, to which `PolyRun.isOraclePPTOn` applies. -/
theorem PolyRun.isOraclePPTOn_mapLens [Finite Operation]
    (run : PolyRun multiTapePolyTime bd allows Set.univ) {lens : Lens p (wordOracle Operation)}
    (hlens : lens.IsAdmissible multiTapePolyTime bd (wordBoundary operation bd.input bd.out).pos
      (wordBoundary operation bd.input bd.out).idx)
    (hallows : ∀ position direction, allows position (lens.toFunB position direction))
    {cap : p.A → ℕ} (hprefix : lens.ReadsReplyPrefix cap)
    (hcap : ComputableInPolyTime cap bd.pos encUnary)
    {program : α → FreeM p β} (himplements : run.machine.Implements program)
    (hcoins : ∀ a, (program a).CallsIn (lens.toFunA ⁻¹' fairPositions)) :
    IsOraclePPTOn bd.input bd.out fun a => (program a).mapLens lens :=
  let ⟨run', _, hcoins', hlimit, hprefix', himplements'⟩ :=
    run.exists_wordRun_mapLens hlens hallows hprefix hcap himplements hcoins
  PolyRun.isOraclePPTOn run' (wordBoundary.access operation bd.input bd.out) hcoins' hlimit
    hprefix' himplements'

variable {input : α ↪ List Bool} {out : β ↪ List Bool} {bound : Operation × List Bool → ℕ}

/-- A polynomial run on every input under bounded replies, at the standard boundary, gives
`IsOraclePPTOn` for its program with each reply cut to the bound of its call, when the program's
draws are fair bits and the bound is computable in polynomial time with a unary result. This is
`PolyRun.isOraclePPTOn_mapLens` at `truncLens bound`. -/
theorem PolyRun.isOraclePPTOn_of_replyBounded [Finite Operation]
    (run : PolyRun multiTapePolyTime (wordBoundary operation input out) (replyBounded bound)
      Set.univ)
    (hbound : ComputableInPolyTime bound (encProd operation encBits) encUnary)
    {program : α → FunctionOracleComp Operation β} (himplements : run.machine.Implements program)
    (hcoins : ∀ a, (program a).CallsIn fairPositions) :
    IsOraclePPTOn input out fun a => FreeM.mapLens (truncLens bound) (program a) :=
  PolyRun.isOraclePPTOn_mapLens run (truncLens_isAdmissible operation input out hbound)
    (replyBounded_truncLens bound) (truncLens_readsReplyPrefix bound)
    (ComputableInPolyTime.sumElim (.const 0) hbound) himplements hcoins

end Adequacy

/-! ## Silent calls as discarded coins -/

section Silent

variable {p : PFunctor.{0, 0}}

/-- A lens into the word oracle, extended to the silent calls: each silent call becomes a draw of a
fair bit, whose answer it discards. -/
private def silentLens (lens : Lens p (wordOracle Operation)) :
    Lens (p + y.{0, 0}) (wordOracle Operation) :=
  Sum.elim lens.toFunA (fun _ => Sum.inl 1) ⇆ fun position => match position with
    | Sum.inl position => lens.toFunB position
    | Sum.inr _ => fun _ => PUnit.unit

variable [DecidableEq Operation]

/-- The pullback of `silentLens` at a silent readout: a draw from `Fin 2` pulls back to the silent
answer. -/
private def silentCoinPull (index : (wordOracle Operation).Idx) : Option (p + y.{0, 0}).Idx :=
  if index.1 = Sum.inl 1 then some ⟨Sum.inr PUnit.unit, PUnit.unit⟩ else none

/-- The pullback of `silentLens lens` is that of `lens` at a readout of `p`, and the coin test at a
silent readout. -/
private theorem pullHeadIdx_silentLens (lens : Lens p (wordOracle Operation)) (β : Type)
    (x : (β ⊕ (p + y.{0, 0}).A) × (wordOracle Operation).Idx) :
    (silentLens lens).pullHeadIdx β x = x.1.elim (fun _ => none) fun head => head.elim
      (fun position => (lens.pullHeadIdx β (Sum.inr position, x.2)).map
        fun index => silentIdxEquiv.symm (Sum.inl index))
      fun _ => silentCoinPull x.2 := by
  obtain ⟨head, index⟩ := x
  rcases head with value | position | ⟨⟩
  · rfl
  · change (if h : index.1 = lens.toFunA position then
        some (⟨Sum.inl position, lens.toFunB position (h ▸ index.2)⟩ : (p + y.{0, 0}).Idx)
        else none) =
      Option.map (fun index => silentIdxEquiv.symm (Sum.inl index))
        (if h : index.1 = lens.toFunA position then
          some (⟨position, lens.toFunB position (h ▸ index.2)⟩ : p.Idx) else none)
    split_ifs <;> rfl
  · change (if h : index.1 = Sum.inl 1 then
        some (⟨Sum.inr PUnit.unit, PUnit.unit⟩ : (p + y.{0, 0}).Idx) else none) =
      if index.1 = Sum.inl 1 then
        some (⟨Sum.inr PUnit.unit, PUnit.unit⟩ : (p + y.{0, 0}).Idx) else none
    split_ifs <;> rfl

/-- `silentLens lens` is admissible at the silent encodings into the standard word boundary when
`lens` is admissible there. -/
private theorem silentLens_isAdmissible {bd : Boundary multiTapePolyTime p α β}
    (operation : Operation ↪ List Bool) {lens : Lens p (wordOracle Operation)}
    (hlens : lens.IsAdmissible multiTapePolyTime bd (wordBoundary operation bd.input bd.out).pos
      (wordBoundary operation bd.input bd.out).idx) :
    (silentLens lens).IsAdmissible multiTapePolyTime bd.withSilent
      (wordBoundary operation bd.input bd.out).pos
      (wordBoundary operation bd.input bd.out).idx where
  onPos := (ComputableInPolyTime.sumElim hlens.onPos (.const (Sum.inl 1))).of_enc_eq
    fun position => by rcases position with _ | ⟨⟩ <;> rfl
  onPull := by
    have hpull := hlens.onPull
    have hinl : ComputableInPolyTime (fun index : p.Idx => silentIdxEquiv.symm (Sum.inl index))
        bd.idx (encSilentIdx bd.idx) :=
      (ComputableInPolyTime.sumInl bd.idx encUnit).of_enc_eq fun _ => rfl
    have hcoinFlat : ComputableInPolyTime
        (fun flat : (ℕ × ℕ) ⊕ ((Operation × List Bool) × List Bool) =>
          flat.elim (fun draw => if draw.1 = 1 then
            some (⟨Sum.inr PUnit.unit, PUnit.unit⟩ : (p + y.{0, 0}).Idx) else none) fun _ => none)
        (wordIndexWordEncoding operation) (encOption (encSilentIdx bd.idx)) := by
      polytime
    have hcoin : ComputableInPolyTime (silentCoinPull (p := p) (Operation := Operation))
        (wordIndexEncoding operation) (encOption (encSilentIdx bd.idx)) := by
      refine (hcoinFlat.comp (ComputableInPolyTime.of_eq (f := wordIndex) fun _ => rfl)).of_enc_eq
        ?_
      rintro ⟨n | call, direction⟩
      · change encOption (encSilentIdx bd.idx)
            (if (Sum.inl n : (wordOracle Operation).A) = Sum.inl 1 then
              some (⟨Sum.inr PUnit.unit, PUnit.unit⟩ : (p + y.{0, 0}).Idx) else none) =
          encOption (encSilentIdx bd.idx)
            (if n = 1 then some (⟨Sum.inr PUnit.unit, PUnit.unit⟩ : (p + y.{0, 0}).Idx) else none)
        simp only [Sum.inl.injEq]
      · rfl
    refine (ComputableInPolyTime.sumElimWithInput (value := fun x => x.1)
      (left := fun _ _ => none)
      (right := fun (x : (β ⊕ (p + y.{0, 0}).A) × (wordOracle Operation).Idx) head => head.elim
        (fun position => (lens.pullHeadIdx β (Sum.inr position, x.2)).map
          fun index => silentIdxEquiv.symm (Sum.inl index))
        fun _ => silentCoinPull x.2)
      (ComputableInPolyTime.fst _ _) (.const none) ?_).of_enc_eq
      fun x => by rw [pullHeadIdx_silentLens]
    refine ComputableInPolyTime.sumElimWithInput
      (value := fun (x : ((β ⊕ (p + y.{0, 0}).A) × (wordOracle Operation).Idx) × (p.A ⊕ PUnit)) =>
        x.2)
      (left := fun x position => (lens.pullHeadIdx β (Sum.inr position, x.1.2)).map
        fun index => silentIdxEquiv.symm (Sum.inl index))
      (right := fun x _ => silentCoinPull x.1.2) (ComputableInPolyTime.snd _ _) ?_
      (hcoin.comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    exact ComputableInPolyTime.optionMapWithInput (f := fun _ index => silentIdxEquiv.symm
      (Sum.inl index))
      (hpull.comp (((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.snd _ _)).prod
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))))
      (hinl.comp (ComputableInPolyTime.snd _ _))

omit [DecidableEq Operation] in
/-- A run over `wordOracle Operation` starts with one step of the oracle's handler. -/
private theorem runWith_liftBind {State γ : Type}
    (oracle : Operation × List Bool → StateT State PMF (List Bool))
    (position : (wordOracle Operation).A)
    (rest : (wordOracle Operation).B position → FunctionOracleComp Operation γ) (s : State) :
    ProbOracleComp.runWith oracle (FreeM.liftBind position rest) s =
      (OracleComp.sumHandler (m := fun α => State → PMF (α × State))
        (fun n state => (ProbComp.unifOracle n).map (·, state)) oracle position s).bind
        fun result => ProbOracleComp.runWith oracle (rest result.1) result.2 :=
  rfl

omit [DecidableEq Operation] in
/-- Against every oracle, a silent call made a discarded fair bit changes nothing: a program over
`p + y` relabelled along `silentLens lens` runs as its erasure relabelled along `lens`. -/
private theorem runWith_mapLens_silentLens {State γ : Type}
    (oracle : Operation × List Bool → StateT State PMF (List Bool))
    (lens : Lens p (wordOracle Operation)) (x : FreeM (p + y.{0, 0}) γ) (s : State) :
    ProbOracleComp.runWith oracle
        ((x.mapLens (silentLens lens) : FunctionOracleComp Operation γ)) s =
      ProbOracleComp.runWith oracle
        (((x.liftM (Handler.eraseSilent p)).mapLens lens : FunctionOracleComp Operation γ)) s := by
  induction x generalizing s with
  | pure _ => rfl
  | lift_bind position rest ih =>
      rcases position with position | ⟨⟩
      · change ProbOracleComp.runWith oracle (FreeM.liftBind (lens.toFunA position) fun direction =>
            (rest (lens.toFunB position direction)).mapLens (silentLens lens)) s =
          ProbOracleComp.runWith oracle (FreeM.liftBind (lens.toFunA position) fun direction =>
            ((rest (lens.toFunB position direction)).liftM (Handler.eraseSilent p)).mapLens lens) s
        rw [runWith_liftBind, runWith_liftBind]
        exact congrArg _ (funext fun result => ih _ _)
      · change ProbOracleComp.runWith oracle (FreeM.liftBind (Sum.inl 1) fun _ =>
            (rest PUnit.unit).mapLens (silentLens lens)) s = _
        rw [runWith_liftBind]
        change ((ProbComp.unifOracle 1).map (·, s)).bind (fun result =>
          ProbOracleComp.runWith oracle ((rest PUnit.unit).mapLens (silentLens lens)) result.2) = _
        rw [PMF.bind_map]
        exact (PMF.bind_const _ _).trans (ih PUnit.unit s)

variable {bd : Boundary multiTapePolyTime p α β} {allows : ∀ position, p.B position → Prop}
  {operation : Operation ↪ List Bool}

/-- **The run behind oracle adequacy of a derivation.** A program over an interface `p` derived
with silent calls on every input, under the hypotheses of `PolyRun.exists_wordRun_mapLens` on the
lens, is implemented by a polynomial run at the standard word boundary with the premises of
`PolyRun.isOraclePPTOn`. The implemented program makes each silent call a discarded fair bit, so it
has the interaction law of the program relabelled along the lens against every oracle. -/
theorem IsPolyRealizableWithSilentOn.exists_wordRun_mapLens [DecidableEq p.A]
    {program : α → FreeM p β}
    (h : IsPolyRealizableWithSilentOn multiTapePolyTime bd.withSilent allows Set.univ program)
    {lens : Lens p (wordOracle Operation)}
    (hlens : lens.IsAdmissible multiTapePolyTime bd (wordBoundary operation bd.input bd.out).pos
      (wordBoundary operation bd.input bd.out).idx)
    (hallows : ∀ position direction, allows position (lens.toFunB position direction))
    {cap : p.A → ℕ} (hprefix : lens.ReadsReplyPrefix cap)
    (hcap : ComputableInPolyTime cap bd.pos encUnary)
    (hcoins : ∀ a, (program a).CallsIn (lens.toFunA ⁻¹' fairPositions)) :
    ∃ (run : PolyRun multiTapePolyTime (wordBoundary operation bd.input bd.out)
        (fun _ _ => True) Set.univ) (limit : α → ℕ) (program' : α → FunctionOracleComp Operation β),
      run.UsesFairCoins ∧ ComputableInPolyTime limit bd.input encUnary ∧
        run.ReadsReplyPrefix limit ∧ run.machine.Implements program' ∧
        ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
          ProbOracleComp.runWith oracle (program' a) s =
            ProbOracleComp.runWith oracle ((program a).mapLens lens) s := by
  obtain ⟨ticked, ⟨run, himplements⟩, herase⟩ := h
  have hcalls : ∀ a, (ticked a).CallsIn ((silentLens lens).toFunA ⁻¹' fairPositions) := by
    intro a
    refine (FreeM.callsIn_of_callsIn_liftM_eraseSilent _ ((herase a).symm ▸ hcoins a)).mono ?_
    rintro (position | ⟨⟩) hmem
    · exact hmem
    · intro n hn
      exact (Sum.inl_injective hn).symm
  obtain ⟨run', limit, hcoins', hlimit, hprefix', himplements'⟩ :=
    run.exists_wordRun_mapLens (silentLens_isAdmissible operation hlens)
      (cap := Sum.elim cap fun _ => 0) (by
        rintro (position | ⟨⟩) direction
        · exact hallows position direction
        · trivial) (by
        rintro (position | ⟨⟩) call hcall reply
        · exact hprefix position call hcall reply
        · cases hcall) (ComputableInPolyTime.sumElim hcap (.const 0)) himplements hcalls
  refine ⟨run', limit, _, hcoins', hlimit, hprefix', himplements', fun a State oracle s => ?_⟩
  rw [← herase a]
  exact runWith_mapLens_silentLens oracle lens (ticked a) s

/-- **Oracle adequacy of derivations along a lens.** A program over an interface `p` derived with
silent calls on every input is strict oracle PPT once relabelled along a lens into the word oracle,
under the hypotheses of `PolyRun.isOraclePPTOn_mapLens`: the lens is admissible into the standard
word boundary, pulls back only answers the derivation covers and reads a polynomial prefix of each
reply, and the program's draws become fair bits.

The derivation's run makes each silent call a discarded fair bit, which
`PolyRun.isOraclePPTOn_mapLens` certifies; against every oracle the discarded bits do not change
the run, so the certificate is about the program as written. -/
theorem IsPolyRealizableWithSilentOn.isOraclePPTOn_mapLens [Finite Operation] [DecidableEq p.A]
    {program : α → FreeM p β}
    (h : IsPolyRealizableWithSilentOn multiTapePolyTime bd.withSilent allows Set.univ program)
    {lens : Lens p (wordOracle Operation)}
    (hlens : lens.IsAdmissible multiTapePolyTime bd (wordBoundary operation bd.input bd.out).pos
      (wordBoundary operation bd.input bd.out).idx)
    (hallows : ∀ position direction, allows position (lens.toFunB position direction))
    {cap : p.A → ℕ} (hprefix : lens.ReadsReplyPrefix cap)
    (hcap : ComputableInPolyTime cap bd.pos encUnary)
    (hcoins : ∀ a, (program a).CallsIn (lens.toFunA ⁻¹' fairPositions)) :
    IsOraclePPTOn bd.input bd.out fun a => (program a).mapLens lens :=
  let ⟨run, _, _, hcoins', hlimit, hprefix', himplements', hlaw⟩ :=
    h.exists_wordRun_mapLens hlens hallows hprefix hcap hcoins
  (PolyRun.isOraclePPTOn run (wordBoundary.access operation bd.input bd.out) hcoins' hlimit
    hprefix' himplements').congr hlaw

variable {input : α ↪ List Bool} {out : β ↪ List Bool} {bound : Operation × List Bool → ℕ}

/-- A program over the word oracle derived with silent calls on every input under bounded replies,
at the standard boundary, is strict oracle PPT with each reply cut to the bound of its call, when
every draw it makes is a fair bit and the bound is computable in polynomial time with a unary
result. This is `IsPolyRealizableWithSilentOn.isOraclePPTOn_mapLens` at `truncLens bound`. -/
theorem IsPolyRealizableWithSilentOn.isOraclePPTOn_of_replyBounded [Finite Operation]
    {program : α → FunctionOracleComp Operation β}
    (h : IsPolyRealizableWithSilentOn multiTapePolyTime
      (wordBoundary operation input out).withSilent (replyBounded bound) Set.univ program)
    (hbound : ComputableInPolyTime bound (encProd operation encBits) encUnary)
    (hcoins : ∀ a, (program a).CallsIn fairPositions) :
    IsOraclePPTOn input out fun a => (program a).mapLens (truncLens bound) :=
  h.isOraclePPTOn_mapLens (truncLens_isAdmissible operation input out hbound)
    (replyBounded_truncLens bound) (truncLens_readsReplyPrefix bound)
    (ComputableInPolyTime.sumElim (.const 0) hbound) hcoins

end Silent

end PFunctor.DynSystem.DynComputation
