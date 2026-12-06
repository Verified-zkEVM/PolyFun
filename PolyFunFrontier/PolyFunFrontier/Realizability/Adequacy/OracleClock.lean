/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Tactic.PolyTime

public import PolyFunFrontier.Realizability.Adequacy.OracleDerivation
import CslibFrontier.Tactic.PolyTime

/-!
# The clocked oracle interface

A clocked oracle machine of cslib-frontier interacts in two ways: it flips a fair coin, and it
calls an operation on a word and reads a bounded prefix of the reply. The interface
`clockedOracle Operation` has exactly these positions. A coin is answered by a bit, and a call
`(request, budget)` names the request and how many bits of the reply it reads, and is answered by
a word.

The budget sits in the call because it may depend on the input: a machine run under a clock reads
at most as many reply bits as the clock allows, and the clock grows with the input. A bound on
replies fixed by the call alone, as in `replyBounded`, cannot express that.

The lens `clockLens` relabels a clocked program into cslib-frontier's word oracle. A coin becomes
the fair draw that `ProbComp.uniform Bool` makes, read back through the same enumeration of `Bool`
(`coinBit`), so the relabelled coin is `ProbOracleComp.sample (ProbComp.uniform Bool)`
(`mapLens_lift_coin`). A call becomes its request, and the reply comes back cut to the budget
(`mapLens_lift_call`). The lens has the four properties that oracle adequacy along a lens asks
for (`PolyRun.exists_wordRun_mapLens`): it is admissible from the clocked boundary into the
standard word boundary, it pulls back only the answers that `clockAllows` admits, it reads at most
the budget of each reply, and every position becomes a fair bit or a call.

## Main definitions

* `PFunctor.clockedOracle`: fair coins, and calls that name the number of reply bits they read.
* `PFunctor.DynSystem.DynComputation.clockAllows`: every coin, and the replies no longer than their
  call's budget.
* `PFunctor.DynSystem.DynComputation.clockBoundary`: the standard boundary of the clocked
  interface.
* `PFunctor.DynSystem.DynComputation.clockLens`: the lens into the word oracle.

## Main statements

* `PFunctor.DynSystem.DynComputation.clockLens_isAdmissible`,
  `PFunctor.DynSystem.DynComputation.clockLens_readsReplyPrefix`,
  `PFunctor.DynSystem.DynComputation.clockAllows_clockLens`,
  `PFunctor.DynSystem.DynComputation.clockLens_mem_fairPositions`: the four properties.
* `PFunctor.DynSystem.DynComputation.mapLens_lift_coin`,
  `PFunctor.DynSystem.DynComputation.mapLens_lift_call`: the relabelled coin and call are
  cslib-frontier's fair bit and cut query.
-/

@[expose] public section

open Turing.MultiTapeTM

/-- The interface of a clocked oracle machine: `Sum.inl ()` flips a fair coin, answered by a bit,
and `Sum.inr (request, budget)` calls the operation of `request` on its word and reads at most
`budget` bits of the reply, answered by a word. -/
abbrev PFunctor.clockedOracle (Operation : Type) : PFunctor.{0, 0} :=
  ⟨Unit ⊕ ((Operation × List Bool) × ℕ), Sum.elim (fun _ => Bool) fun _ => List Bool⟩

namespace PFunctor.DynSystem.DynComputation

open Cslib Cslib.Probability StepClass

variable {α β : Type} {Operation : Type}

/-! ## The standard boundary -/

section Boundary

/-- An index of the clocked interface as its position with its answer: a coin with its bit, or a
call with its reply. -/
def clockIndex :
    (clockedOracle Operation).Idx → Bool ⊕ (((Operation × List Bool) × ℕ) × List Bool)
  | ⟨Sum.inl _, bit⟩ => Sum.inl bit
  | ⟨Sum.inr call, reply⟩ => Sum.inr (call, reply)

theorem clockIndex_injective : Function.Injective (clockIndex (Operation := Operation)) := by
  rintro ⟨u | call, bit⟩ ⟨u' | call', bit'⟩ h
  · rcases u with ⟨⟩
    rcases u' with ⟨⟩
    exact Sigma.ext rfl (heq_of_eq (Sum.inl.inj h))
  · cases h
  · cases h
  · simp only [clockIndex, Sum.inr.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- The encoding of a position with its answer, given an encoding of the operations. -/
abbrev clockIndexWordEncoding (operation : Operation ↪ List Bool) :
    Bool ⊕ (((Operation × List Bool) × ℕ) × List Bool) ↪ List Bool :=
  encSum encBool (encPair (encPair (encPair operation encBits) encUnary) encBits)

/-- The encoding of the indices of the clocked interface. -/
def clockIndexEncoding (operation : Operation ↪ List Bool) :
    (clockedOracle Operation).Idx ↪ List Bool :=
  (⟨clockIndex, clockIndex_injective⟩ : (clockedOracle Operation).Idx ↪ _).trans
    (clockIndexWordEncoding operation)

/-- The encoding of the positions of the clocked interface, with each budget in unary. -/
abbrev clockPosEncoding (operation : Operation ↪ List Bool) :
    (clockedOracle Operation).A ↪ List Bool :=
  encSum encUnit (encPair (encPair operation encBits) encUnary)

/-- The standard boundary of the clocked interface: budgets in unary, and indices through
`clockIndex`. -/
def clockBoundary (operation : Operation ↪ List Bool) (input : α ↪ List Bool)
    (out : β ↪ List Bool) : Boundary multiTapePolyTime (clockedOracle Operation) α β :=
  ⟨input, out, clockPosEncoding operation, clockIndexEncoding operation⟩

/-- At the standard boundary the position of an answer index is read in polynomial time, as the
loop rules and the identity lens need (`Lens.isAdmissible_id_multiTapePolyTime`). -/
theorem clockBoundary.computableInPolyTime_fst (operation : Operation ↪ List Bool)
    (input : α ↪ List Bool) (out : β ↪ List Bool) :
    ComputableInPolyTime (fun index : (clockedOracle Operation).Idx => index.1)
      (clockBoundary operation input out).idx (clockBoundary operation input out).pos := by
  have hflat : ComputableInPolyTime
      (Sum.elim (fun _ : Bool => (Sum.inl () : Unit ⊕ ((Operation × List Bool) × ℕ)))
        fun reply : ((Operation × List Bool) × ℕ) × List Bool => Sum.inr reply.1)
      (clockIndexWordEncoding operation) (clockPosEncoding operation) := by
    polytime
  refine (hflat.comp (ComputableInPolyTime.of_eq (f := clockIndex) fun _ => rfl)).of_enc_eq ?_
  rintro ⟨⟨⟩ | _, _⟩ <;> rfl

end Boundary

/-! ## Allowed answers -/

/-- The answers a clocked run covers: every bit of a coin, and the replies to a call no longer than
its budget. -/
def clockAllows : ∀ position, (clockedOracle Operation).B position → Prop
  | Sum.inl _, _ => True
  | Sum.inr call, reply => (reply : List Bool).length ≤ call.2

/-! ## The lens into the word oracle -/

section Lens

/-- The bit of a fair draw, read through the enumeration of `Bool` that cslib-frontier's
`ProbComp.uniform Bool` uses. -/
noncomputable def coinBit (i : Fin (Fintype.card Bool - 1 + 1)) : Bool :=
  (Fintype.equivFin Bool).symm (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i)

/-- The lens from the clocked interface into the word oracle. A coin becomes the fair draw of
`ProbComp.uniform Bool`, read back by `coinBit`. A call becomes its request, and the reply comes
back cut to the call's budget. -/
noncomputable def clockLens : Lens (clockedOracle Operation) (wordOracle Operation) :=
  Sum.elim (fun _ => Sum.inl (Fintype.card Bool - 1)) (fun call => Sum.inr call.1) ⇆ fun
    | Sum.inl _ => coinBit
    | Sum.inr call => fun reply : List Bool => reply.take call.2

@[simp] theorem clockLens_toFunA_inl (u : Unit) :
    (clockLens (Operation := Operation)).toFunA (Sum.inl u) =
      Sum.inl (Fintype.card Bool - 1) := rfl

@[simp] theorem clockLens_toFunA_inr (call : (Operation × List Bool) × ℕ) :
    (clockLens (Operation := Operation)).toFunA (Sum.inr call) = Sum.inr call.1 := rfl

@[simp] theorem clockLens_toFunB_inr (call : (Operation × List Bool) × ℕ) (reply : List Bool) :
    (clockLens (Operation := Operation)).toFunB (Sum.inr call) reply = reply.take call.2 := rfl

/-- Every position of the clocked interface becomes a fair bit or a call. -/
theorem clockLens_mem_fairPositions (position : (clockedOracle Operation).A) :
    (clockLens (Operation := Operation)).toFunA position ∈ fairPositions := by
  rcases position with _ | call
  · intro n hn
    cases hn
    simp
  · intro n hn
    cases hn

/-- Every program over the clocked interface draws only fair bits once relabelled. -/
theorem callsIn_clockLens_fairPositions {γ : Type} (x : FreeM (clockedOracle Operation) γ) :
    x.CallsIn ((clockLens (Operation := Operation)).toFunA ⁻¹' fairPositions) :=
  (FreeM.callsIn_iff_forall_mayCall x).2 fun position _ => clockLens_mem_fairPositions position

/-- A reply pulled back along `clockLens` is allowed. -/
theorem clockAllows_clockLens (position : (clockedOracle Operation).A)
    (direction : (wordOracle Operation).B ((clockLens (Operation := Operation)).toFunA position)) :
    clockAllows position ((clockLens (Operation := Operation)).toFunB position direction) := by
  rcases position with _ | call
  · trivial
  · exact List.length_take_le _ _

/-- `clockLens` reads at most the budget of each reply. -/
theorem clockLens_readsReplyPrefix :
    (clockLens (Operation := Operation)).ReadsReplyPrefix
      fun position => position.elim (fun _ => 0) Prod.snd := by
  rintro (_ | call') call h reply
  · cases h
  · cases h
    exact (List.take_take ..).trans (congrArg (reply.take ·) (min_self _)) |>.symm

/-- The relabelled coin is cslib-frontier's fair bit. -/
theorem mapLens_lift_coin :
    (FreeM.lift (P := clockedOracle Operation) (Sum.inl ())).mapLens clockLens =
      ProbOracleComp.sample (spec := fun _ : Operation × List Bool => List Bool)
        (ProbComp.uniform Bool) :=
  rfl

/-- The relabelled call is cslib-frontier's query with its reply cut to the budget. -/
theorem mapLens_lift_call (call : (Operation × List Bool) × ℕ) :
    (FreeM.lift (P := clockedOracle Operation) (Sum.inr call)).mapLens clockLens =
      List.take call.2 <$> ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool)
        call.1 :=
  rfl

end Lens

/-! ## Admissibility at the standard boundaries -/

section Admissible

variable [DecidableEq Operation]

/-- The bit of a fair draw from its value as a number. -/
noncomputable def coinOfVal (v : ℕ) : Bool :=
  if v = 0 then coinBit 0 else coinBit 1

theorem coinOfVal_val (i : Fin (Fintype.card Bool - 1 + 1)) : coinOfVal i.val = coinBit i := by
  obtain ⟨v, hv⟩ := i
  have hv' : v < 2 := by simpa using hv
  interval_cases v
  · rfl
  · rfl

/-- The pullback of `clockLens` on a readout and an index read through `wordIndex`: a draw at the
coin's position pulls back to its bit, and a reply to the request of a call pulls back cut to the
call's budget. -/
noncomputable def clockPullFlat :
    (β ⊕ (Unit ⊕ ((Operation × List Bool) × ℕ))) ×
        ((ℕ × ℕ) ⊕ ((Operation × List Bool) × List Bool)) →
      Option (Bool ⊕ (((Operation × List Bool) × ℕ) × List Bool)) := fun x =>
  x.1.elim (fun _ => none) fun position => position.elim
    (fun _ => x.2.elim
      (fun draw => if draw.1 = Fintype.card Bool - 1 then some (Sum.inl (coinOfVal draw.2))
        else none)
      fun _ => none)
    (fun call => x.2.elim (fun _ => none) fun reply =>
      if reply.1 = call.1 then some (Sum.inr (call, reply.2.take call.2)) else none)

/-- The pullback of `clockLens`, read through `clockIndex` and `wordIndex`, is `clockPullFlat`. -/
theorem map_clockIndex_pullHeadIdx_clockLens
    (x : (β ⊕ (clockedOracle Operation).A) × (wordOracle Operation).Idx) :
    ((clockLens (Operation := Operation)).pullHeadIdx β x).map clockIndex =
      clockPullFlat (x.1, wordIndex x.2) := by
  obtain ⟨head, ⟨position, direction⟩⟩ := x
  rcases head with value | ⟨⟩ | call
  · rfl
  · rcases position with n | call'
    · by_cases h : n = Fintype.card Bool - 1
      · subst h
        simp only [Lens.pullHeadIdx, clockLens_toFunA_inl, Sum.elim_inr, ↓reduceDIte,
          clockPullFlat, Sum.elim_inl]
        change some (Sum.inl (coinBit direction)) =
          if Fintype.card Bool - 1 = Fintype.card Bool - 1 then
            some (Sum.inl (coinOfVal (Fin.val (n := Fintype.card Bool - 1 + 1) direction)))
          else none
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), coinOfVal_val]
      · simp only [Lens.pullHeadIdx, clockLens_toFunA_inl, Sum.elim_inr, Sum.inl.injEq, h,
          ↓reduceDIte, Option.map_none, clockPullFlat, Sum.elim_inl]
        change none = if n = Fintype.card Bool - 1 then
          some (Sum.inl (coinOfVal (Fin.val (n := n + 1) direction))) else none
        rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    · simp [Lens.pullHeadIdx, clockPullFlat]
      rfl
  · rcases position with n | request
    · simp [Lens.pullHeadIdx, clockPullFlat]
      rfl
    · by_cases h : request = call.1
      · subst h
        simp only [Lens.pullHeadIdx, clockLens_toFunA_inr, Sum.elim_inr, ↓reduceDIte,
          clockPullFlat]
        change some (Sum.inr (call, (direction : List Bool).take call.2)) =
          if call.1 = call.1 then some (Sum.inr (call, (direction : List Bool).take call.2))
          else none
        simp
      · simp only [Lens.pullHeadIdx, clockLens_toFunA_inr, Sum.elim_inr, Sum.inr.injEq, h,
          ↓reduceDIte, Option.map_none, clockPullFlat]
        change none = if request = call.1 then
          some (Sum.inr (call, (direction : List Bool).take call.2)) else none
        simp [h]

/-- `clockLens` is admissible from the clocked boundary into the standard word boundary. -/
theorem clockLens_isAdmissible (operation : Operation ↪ List Bool) (input : α ↪ List Bool)
    (out : β ↪ List Bool) :
    (clockLens (Operation := Operation)).IsAdmissible multiTapePolyTime
      (clockBoundary operation input out) (wordBoundary operation input out).pos
      (wordBoundary operation input out).idx where
  onPos := by
    change ComputableInPolyTime
      (Sum.elim (fun _ => Sum.inl (Fintype.card Bool - 1)) fun call => Sum.inr call.1)
      (clockPosEncoding operation) (encSum encUnary (encPair operation encBits))
    polytime
  onPull := by
    have hcoin : ComputableInPolyTime coinOfVal encUnary encBool := by
      unfold coinOfVal
      polytime
    have hflat : ComputableInPolyTime (clockPullFlat (β := β) (Operation := Operation))
        (encPair (encSum out (clockPosEncoding operation)) (wordIndexWordEncoding operation))
        (encOption (clockIndexWordEncoding operation)) := by
      unfold clockPullFlat
      polytime
    have hdecode : ComputableInPolyTime (wordIndex (Operation := Operation))
        (wordIndexEncoding operation) (wordIndexWordEncoding operation) :=
      .of_eq fun _ => rfl
    refine (hflat.comp ((ComputableInPolyTime.fst _ _).prod
      (hdecode.comp (ComputableInPolyTime.snd _ _)))).of_enc_eq fun x => ?_
    change encOption (clockIndexEncoding operation) ((clockLens).pullHeadIdx β x) =
      encOption (clockIndexWordEncoding operation) (clockPullFlat (x.1, wordIndex x.2))
    rw [← map_clockIndex_pullHeadIdx_clockLens]
    cases (clockLens (Operation := Operation)).pullHeadIdx β x <;> rfl

end Admissible

end PFunctor.DynSystem.DynComputation
