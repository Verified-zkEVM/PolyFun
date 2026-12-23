/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.Realizability.Adequacy.Oracle
import CslibFrontier.Tactic.PolyTime

/-!
# Oracle adequacy on a coin followed by a call

A machine over the word oracle interface with one operation draws a fair bit, calls the oracle on
the word that holds that bit, and returns the first bit of the reply. It satisfies every hypothesis
of `PolyRun.isOraclePPTOn` at once: its positions are already in cslib-frontier's request form, its
only draw is from `Fin 2`, and its transition reads one bit of each reply. The theorem then gives
the uniform oracle PPT certificate of its program.

The example fails if the hypotheses of `PolyRun.isOraclePPTOn` stop being jointly satisfiable by a
run that both draws and calls. The run does not meet a reply prefix limit of zero
(`not_coinCallRun_readsReplyPrefix_zero`), so the example also fails if the theorem comes to need
that limit.

Nothing in the run grows with the input: the input type is `Unit`, there is one operation, the state
type is finite, and the limit, rounds and space are constants. The example therefore still passes
if the theorem comes to need any of these.
-/

public section

namespace PolyFunFrontierTest.OracleAdequacy

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation Turing.MultiTapeTM
open Cslib Cslib.Probability

/-! ## The program and its machine -/

abbrev Word := wordOracle Unit

/-- Call the oracle on the word `[bit]` and return the first bit of the reply. -/
def callOn (bit : Bool) : Word.FreeM Bool :=
  FreeM.liftBind (Sum.inr ((), [bit])) fun reply => FreeM.pure (List.headD reply false)

/-- The rest of the program at each state of the machine below. -/
def coinCallFrom : Option (Bool ⊕ Bool) → Word.FreeM Bool
  | none => FreeM.liftBind (Sum.inl 1) fun i => callOn (i == 1)
  | some (Sum.inl bit) => callOn bit
  | some (Sum.inr result) => FreeM.pure result

/-- The program draws a fair bit, calls the oracle on it and returns the first bit of the reply. -/
def coinCall (_ : Unit) : FunctionOracleComp Unit Bool := coinCallFrom none

/-- The machine waits for the draw at `none`, for the reply to its call on `[bit]` at
`some (Sum.inl bit)`, and has returned `result` at `some (Sum.inr result)`. -/
@[expose] def coinCallMachine : DynComputation Word Unit Bool where
  State := Option (Bool ⊕ Bool)
  toDynSystem :=
    (fun
      | none => Sum.inl (Sum.inl 1)
      | some (Sum.inl bit) => Sum.inl (Sum.inr ((), [bit]))
      | some (Sum.inr result) => Sum.inr result) ⇆
    fun
      | none => fun (i : Fin 2) => some (Sum.inl (i == 1))
      | some (Sum.inl _) => fun (reply : List Bool) => some (Sum.inr (List.headD reply false))
      | some (Sum.inr _) => PEmpty.elim
  init _ := none

theorem coinCallMachine_implements : coinCallMachine.Implements coinCall := by
  refine implements_of_isSimulation coinCallMachine coinCall
    (fun state residual => residual = coinCallFrom state)
    { expose_eq := ?_, update_rel := ?_ } fun _ => rfl
  · rintro (_ | _ | _) _ rfl <;> rfl
  · rintro (_ | _ | _) _ rfl direction
    · rfl
    · rfl
    · exact PEmpty.elim direction

/-! ## Encodings and the realization -/

/-- An index as its position with its answer, a draw's answer read as a number. -/
def indexWord : Word.Idx → (ℕ × ℕ) ⊕ ((Unit × List Bool) × List Bool)
  | ⟨Sum.inl n, i⟩ => Sum.inl (n, Fin.val (n := n + 1) i)
  | ⟨Sum.inr call, reply⟩ => Sum.inr (call, reply)

theorem indexWord_injective : Function.Injective indexWord := by
  rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ h <;>
    simp only [indexWord, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, h⟩ := h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h))
  · obtain ⟨rfl, rfl⟩ := h
    rfl

/-- The encoding of the positions with their answers. -/
abbrev indexWordEncoding : (ℕ × ℕ) ⊕ ((Unit × List Bool) × List Bool) ↪ List Bool :=
  encSum (encProd encUnary encUnary) (encProd (encProd encUnit encBits) encBits)

def indexEncoding : Word.Idx ↪ List Bool :=
  (⟨indexWord, indexWord_injective⟩ : Word.Idx ↪ _).trans indexWordEncoding

def coinCallBoundary : Boundary StepClass.multiTapePolyTime Word Unit Bool :=
  ⟨encUnit, encBool, encSum encUnary (encProd encUnit encBits), indexEncoding⟩

/-- The encoding of the machine's states. -/
abbrev stateEncoding : Option (Bool ⊕ Bool) ↪ List Bool := encOption (encSum encBool encBool)

instance coinCallMachine.instFiniteState : Finite coinCallMachine.State :=
  inferInstanceAs (Finite (Option (Bool ⊕ Bool)))

/-- The transition at each state, on the position and answer of the index. At the first state, a
draw from `Fin 2` moves to the call on the drawn bit. At a call state, a reply to that call moves to
the first bit of the reply. Every other index is not a step. -/
def coinCallUpdate : Option (Bool ⊕ Bool) → (ℕ × ℕ) ⊕ ((Unit × List Bool) × List Bool) →
    Option coinCallMachine.State
  | none => Sum.elim
      (fun draw => if draw.1 == 1 then some (some (Sum.inl (draw.2 == 1))) else none)
      fun _ => none
  | some (Sum.inl bit) => Sum.elim (fun _ => none) fun call =>
      if call.1.2 == [bit] then some (some (Sum.inr (call.2.headD false))) else none
  | some (Sum.inr _) => fun _ => none

private theorem coinCallMachine_view_none : coinCallMachine.view none =
    Sum.inr ⟨Sum.inl 1, fun i : Fin 2 => some (Sum.inl (i == 1))⟩ := rfl

private theorem coinCallMachine_view_call (bit : Bool) : coinCallMachine.view (some (Sum.inl bit)) =
    Sum.inr ⟨Sum.inr ((), [bit]), fun reply : List Bool => some (Sum.inr (reply.headD false))⟩ :=
  rfl

private theorem coinCallMachine_view_done (result : Bool) :
    coinCallMachine.view (some (Sum.inr result)) = Sum.inl result := rfl

private theorem coinCallMachine_update? (state : Option (Bool ⊕ Bool)) (index : Word.Idx) :
    coinCallMachine.update? (state, index) = coinCallUpdate state (indexWord index) := by
  rcases state with _ | bit | result <;> rcases index with ⟨n | ⟨⟨⟩, word⟩, answer⟩ <;>
    simp only [DynComputation.update?, coinCallMachine_view_none, coinCallMachine_view_call,
      coinCallMachine_view_done, Sum.elim_inl, Sum.elim_inr, coinCallUpdate, indexWord,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, dite_false]
  · by_cases hn : n = 1
    · subst hn
      fin_cases answer <;> rfl
    · simp [hn]
  · by_cases hword : word = [bit]
    · subst hword
      simp
    · simp [hword]

/-- The states and the indices are read through their tagged encodings; each kind of state tests
the position of the index and reads its answer. -/
def coinCallRealization : Realization StepClass.multiTapePolyTime coinCallBoundary where
  machine := coinCallMachine
  state := stateEncoding
  init_mem := ComputableInPolyTime.const none
  head_mem := ComputableInPolyTime.of_finite _
  update_mem := by
    have hdecode : ComputableInPolyTime indexWord indexEncoding indexWordEncoding :=
      .of_eq fun _ => rfl
    refine (ComputableInPolyTime.finite_cases
      (tag := fun step : Option (Bool ⊕ Bool) × Word.Idx => step.1)
      (branch := fun state step => coinCallUpdate state (indexWord step.2))
      (ComputableInPolyTime.fst _ _) fun state => ?_).of_enc_eq
      fun step => congrArg _ (coinCallMachine_update? step.1 step.2)
    refine (?_ : ComputableInPolyTime (coinCallUpdate state) indexWordEncoding
      (encOption stateEncoding)).comp (hdecode.comp (ComputableInPolyTime.snd _ _))
    rcases state with _ | _ | _
    · exact ComputableInPolyTime.sumElim (by polytime) (.const none)
    · exact ComputableInPolyTime.sumElim (.const none) (ComputableInPolyTime.ite
        (ComputableInPolyTime.beq ((ComputableInPolyTime.snd _ _).comp
          (ComputableInPolyTime.fst _ _)) (.const _))
        ((ComputableInPolyTime.optionSome _).comp ((ComputableInPolyTime.optionSome _).comp
          ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.headD false).comp
            (ComputableInPolyTime.snd _ _)))))
        (.const none))
    · exact .const none

/-- The run takes two rounds, and every state is encoded in at most three bits. -/
def coinCallRun :
    PolyRun StepClass.multiTapePolyTime coinCallBoundary (fun _ _ => True) Set.univ where
  toRealization := coinCallRealization
  rounds _ := 2
  resolves _ _ _ _ _ _ := trivial
  rounds_poly := ⟨2, 0, fun _ => le_rfl⟩
  space _ := 3
  space_le _ _ state _ := by
    change (stateEncoding state).length ≤ 3
    rcases state with _ | _ | _ <;> simp
  space_poly := ⟨3, 0, fun _ => le_rfl⟩

/-! ## Oracle adequacy -/

/-- The positions are already in request form, and the reply and the coin encode as indices. -/
def coinCallAccess : WordAccess coinCallBoundary where
  operation := encUnit
  request := ComputableInPolyTime.id'
  reply := (ComputableInPolyTime.sumInr (encProd encUnary encUnary) _).of_enc_eq fun _ => rfl
  coin := ComputableInPolyTime.of_finite _

/-- The only draw is from `Fin 2`. -/
theorem coinCallRun_usesFairCoins : coinCallRun.UsesFairCoins := by
  rintro _ (_ | _ | _) n - hhead <;> cases hhead
  rfl

/-- The transition reads one bit of the reply. -/
theorem coinCallRun_readsReplyPrefix : coinCallRun.ReadsReplyPrefix fun _ => 1 := by
  intro _ state _ call reply
  refine (coinCallMachine_update? state _).trans
    (Eq.trans ?_ (coinCallMachine_update? state _).symm)
  rcases state with _ | _ | _ <;> rcases reply with _ | ⟨_, _⟩ <;> rfl

/-- No shorter prefix suffices: after drawing `false`, the replies `[true]` and `[]` to the call on
`[false]` lead to different states. -/
theorem not_coinCallRun_readsReplyPrefix_zero : ¬coinCallRun.ReadsReplyPrefix fun _ => 0 := by
  intro h
  have hreach : coinCallRun.machine.ReachableUnder (fun _ _ => True)
      (coinCallRun.machine.init ()) (some (Sum.inl false)) :=
    .step coinCallMachine_view_none 0 trivial (.refl _)
  have hupdate := (coinCallMachine_update? _ _).symm.trans
    ((h () _ hreach ((), [false]) [true]).trans (coinCallMachine_update? _ _))
  cases hupdate

/-- The program is strict oracle PPT by oracle adequacy. -/
theorem coinCall_isOraclePPTOn : IsOraclePPTOn encUnit encBool coinCall :=
  PolyRun.isOraclePPTOn coinCallRun coinCallAccess coinCallRun_usesFairCoins
    (ComputableInPolyTime.const 1) coinCallRun_readsReplyPrefix coinCallMachine_implements

end PolyFunFrontierTest.OracleAdequacy
