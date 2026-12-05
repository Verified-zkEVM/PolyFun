/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.Realizability.Adequacy.Sigma
import PolyFun.Realizability.PolyRunClosure
import PolyFunFrontier.PFunctor.Free.Realization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.PolyTime

/-!
# Machine adequacy on a coin, a parity run, a three-request interface and a call to a word procedure

A one-coin machine, built by hand, satisfies every hypothesis of `PolyRun.isPPTOn` at once: its
handler draws a fair bit, its states are optional bits, and its run makes one query. The adequacy
theorem then gives the uniform PPT certificate of the coin program. The example fails if the
hypotheses of `PolyRun.isPPTOn` stop being jointly satisfiable by a finite machine, for instance if
a hypothesis demands a bound that no run of one query meets.

A parity machine on words asks the coin once per input bit and returns the parity of the bits and
the coins. Its state is the unread suffix of the input with the parity so far, so its rounds and
its space grow linearly with the input, and its step maps test, read and drop the head of a word.
The adequacy theorem gives the certificate of the parity program. The example fails if
`PolyRun.isPPTOn` comes to need rounds or space bounded by a constant, or finitely many states.

A toy interface has three kinds of request: a word request, a coin and a second word request. It
is the indexed sum of one monomial per kind, and its handler is `Handler.sigma` of one procedure per
kind. The two word requests are answered by arbitrary strict PPT procedures on words, `chooser`
with a word and `guesser` with a bit, so each kind has its own payload and answer types.
`SigmaAccess.of_isPPTOn` gives the handler certificate from the three procedures. The example
fails if it stops accepting a different payload and answer type for each kind, or if its
certificate stops having the form of the handler hypothesis of `PolyRun.isPPTOn`.

A program asks the chooser at its input word, flips the coin and asks the guesser at the chosen
word. Its run is three `PolyRun.handledCall`s chained by `PolyRun.seqCompWithInput`, each given only
a polynomial-time payload map and a polynomial-time map on the input and the typed answer. The
example fails if `PolyRun.handledCall` comes to need more, or if `PolyRun.implements_handledCall`
stops naming the program that makes the request and applies the map to its answer.

A run built with `PolyRun.call` asks an arbitrary strict PPT procedure on words at the input word
and returns its answer. `Lens.isAdmissible_id_multiTapePolyTime` gives its tag test from the
projection that reads the request of an index, and `PolyRun.exists_size_answer_le_of_isPPTOn`
gives its bound on results from the handler certificate. `PolyRun.isPPTOn` then certifies the
program, and `MachineRealization.ofIsPPTOn` turns that certificate into a machine. The answers are
words of any length, so the example fails if `PolyRun.exists_size_answer_le_of_isPPTOn` comes to
need a bound on the answer type. It also fails if the conclusions of the two lemmas stop matching
the hypotheses `htag` and `out_le` of `PolyRun.call` at the answers the handler can give, or if
`MachineRealization.ofIsPPTOn` stops accepting the conclusion of `PolyRun.isPPTOn`.
-/

public section

namespace PolyFunFrontierTest.Adequacy

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation Turing.MultiTapeTM
open Cslib Cslib.Probability

/-! ## One fair coin -/

abbrev Coin := monomial Unit Bool

/-- The handler that answers the coin's only request with a fair bit. -/
noncomputable def fair : Handler ProbComp Coin where
  toFun _ := ProbComp.uniform Bool

/-- The coin program asks once and returns the answer. -/
def coinProgram (_ : Unit) : Coin.FreeM Bool := FreeM.lift ()

/-- The coin machine waits at `none` and has returned the bit `b` at `some b`. -/
def coinMachine : DynComputation Coin Unit Bool where
  State := Option Bool
  toDynSystem :=
    (fun
      | none => Sum.inl ()
      | some bit => Sum.inr bit) ⇆
    fun
      | none => fun bit => some bit
      | some _ => PEmpty.elim
  init _ := none

/-- Relate the machine's states to the residual programs. -/
inductive CoinResidual : Option Bool → Coin.FreeM Bool → Prop
  | start : CoinResidual none (coinProgram ())
  | done (bit : Bool) : CoinResidual (some bit) (FreeM.pure bit)

theorem coinMachine_implements : coinMachine.Implements coinProgram := by
  refine implements_of_isSimulation coinMachine coinProgram CoinResidual
    { expose_eq := ?_, update_rel := ?_ } fun _ => .start
  · intro state residual related
    cases related <;> rfl
  · intro state residual related direction
    cases related with
    | start => exact .done direction
    | done => exact PEmpty.elim direction

/-- An index is encoded by its answer bit. -/
def coinIndex : Coin.Idx ↪ List Bool :=
  ⟨fun index => [index.2], by
    rintro ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ h
    cases h
    rfl⟩

def coinBoundary : Boundary StepClass.multiTapePolyTime Coin Unit Bool :=
  ⟨encUnit, encBool, encUnit, coinIndex⟩

instance coinMachine.instFiniteState : Finite coinMachine.State :=
  inferInstanceAs (Finite (Option Bool))

instance instFiniteCoinIdx : Finite Coin.Idx := inferInstanceAs (Finite (Σ _ : Unit, Bool))

/-- Every map out of the finite state and index types is computed by a lookup machine. -/
def coinRealization : Realization StepClass.multiTapePolyTime coinBoundary where
  machine := coinMachine
  state := encOption encBool
  init_mem := ComputableInPolyTime.const none
  head_mem := ComputableInPolyTime.of_finite _
  update_mem := ComputableInPolyTime.of_finite _

/-- The coin run takes one round, and every state is encoded in at most two bits. -/
def coinRun : PolyRun StepClass.multiTapePolyTime coinBoundary
    fun position answer => answer ∈ (ProbComp.eval (fair position)).support where
  toRealization := coinRealization
  rounds _ := 1
  resolves _ _ _ := trivial
  rounds_poly := ⟨1, 0, fun _ => le_rfl⟩
  space _ := 2
  space_le _ state _ := by
    change (encOption encBool state).length ≤ 2
    rcases state with _ | _ <;> simp
  space_poly := ⟨2, 0, fun _ => le_rfl⟩

/-- The fair coin is strict PPT at the boundary's position and index encodings. -/
theorem fair_isPPTOn : IsPPTOn encUnit coinIndex fun position =>
    (fun answer => (⟨position, answer⟩ : Coin.Idx)) <$> fair position :=
  (isPPTOn_uniform_bool encUnit).map_with (ComputableInPolyTime.of_finite _)

/-- The coin program, handled by the fair coin, is strict PPT by machine adequacy. -/
theorem coinProgram_isPPTOn :
    IsPPTOn encUnit encBool fun input => (coinProgram input).liftM fair :=
  PolyRun.isPPTOn (bd := coinBoundary) fair fair_isPPTOn coinRun coinMachine_implements

/-! ## One coin per input bit -/

/-- From the unread bits and the parity so far, ask the coin once per bit and return the parity of
the accumulator, the bits and the coins. -/
def parityFrom : List Bool → Bool → Coin.FreeM Bool
  | [], acc => FreeM.pure acc
  | bit :: rest, acc => FreeM.liftBind () fun coin => parityFrom rest (xor acc (xor bit coin))

/-- The parity program asks the coin once per input bit. -/
def parityProgram (word : List Bool) : Coin.FreeM Bool := parityFrom word false

/-- The parity machine keeps the unread bits and the parity so far, and returns once no bits are
left. -/
def parityMachine : DynComputation Coin (List Bool) Bool where
  State := List Bool × Bool
  toDynSystem :=
    (fun
      | ([], acc) => Sum.inr acc
      | (_ :: _, _) => Sum.inl ()) ⇆
    fun
      | ([], _) => PEmpty.elim
      | (bit :: rest, acc) => fun coin => (rest, xor acc (xor bit coin))
  init word := (word, false)

theorem parityMachine_implements : parityMachine.Implements parityProgram := by
  refine implements_of_isSimulation parityMachine parityProgram
    (fun state residual => residual = parityFrom state.1 state.2)
    { expose_eq := ?_, update_rel := ?_ } fun _ => rfl
  · rintro ⟨_ | _, _⟩ _ rfl <;> rfl
  · rintro ⟨_ | _, _⟩ _ rfl direction
    · exact PEmpty.elim direction
    · rfl

/-- The machine returns the parity once no bits are left, and asks the coin otherwise. -/
private theorem parityMachine_head (state : List Bool × Bool) :
    parityMachine.head state = bif state.1.isEmpty then .inl state.2 else .inr () := by
  rcases state with ⟨_ | _, _⟩ <;> rfl

/-- The transition drops the next bit and folds it and the coin into the parity. -/
private theorem parityMachine_update? (state : List Bool × Bool) (index : Coin.Idx) :
    parityMachine.update? (state, index) =
      bif state.1.isEmpty then none
      else some (state.1.tail, xor state.2 (xor (state.1.headD false) index.2)) := by
  rcases state with ⟨_ | _, _⟩ <;> rfl

/-- Every reachable state keeps a suffix of the input as its unread bits. -/
private theorem parityMachine_suffix {allows : ∀ position, Coin.B position → Prop}
    {source target : parityMachine.State}
    (h : parityMachine.ReachableUnder allows source target) :
    (target : List Bool × Bool).1 <:+ (source : List Bool × Bool).1 := by
  induction h with
  | refl => exact List.suffix_refl _
  | @step source _ position next hview _ _ _ ih =>
      obtain ⟨_ | ⟨bit, rest⟩, acc⟩ := source
      · cases hview
      · obtain rfl := parityMachine.next_eq_of_view_query hview rfl
        exact ih.trans (List.suffix_cons _ _)

def parityBoundary : Boundary StepClass.multiTapePolyTime Coin (List Bool) Bool :=
  ⟨encBits, encBool, encUnit, coinIndex⟩

/-- The state is the unread bits paired with the parity. The readout and the transition test the
unread bits for emptiness, read their head and drop it. -/
def parityRealization : Realization StepClass.multiTapePolyTime parityBoundary where
  machine := parityMachine
  state := encPair encBits encBool
  init_mem := ComputableInPolyTime.id'.prod (.const false)
  head_mem := by
    refine (?_ : ComputableInPolyTime (fun state : List Bool × Bool =>
      bif state.1.isEmpty then (.inl state.2 : Bool ⊕ Unit) else .inr ()) _ _).of_enc_eq
      fun state => by rw [parityMachine_head]
    polytime
  update_mem := by
    have hbit : ComputableInPolyTime (fun index : Coin.Idx => index.2) coinIndex encBool :=
      .of_finite _
    refine (?_ : ComputableInPolyTime (fun step : (List Bool × Bool) × Coin.Idx =>
      bif step.1.1.isEmpty then none
      else some (step.1.1.tail, xor step.1.2 (xor (step.1.1.headD false) step.2.2)))
      (encPair (encPair encBits encBool) coinIndex) (encOption (encPair encBits encBool))).of_enc_eq
      fun step => congrArg _ (parityMachine_update? step.1 step.2)
    polytime

/-- Every allowed run returns once the unread bits run out. -/
private theorem parityMachine_resolvesInUnder (allows : ∀ position, Coin.B position → Prop) :
    ∀ (rest : List Bool) (acc : Bool),
      parityMachine.ResolvesInUnder allows rest.length ((rest, acc) : List Bool × Bool)
  | [], _ => trivial
  | _ :: rest, _ => fun _ _ => parityMachine_resolvesInUnder allows rest _

/-- The parity run takes one round per input bit. A reachable state is at most twice as long as
the input plus two, since its unread bits are a suffix of the input. -/
def parityRun : PolyRun StepClass.multiTapePolyTime parityBoundary
    fun position answer => answer ∈ (ProbComp.eval (fair position)).support where
  toRealization := parityRealization
  rounds word := word.length
  resolves word := parityMachine_resolvesInUnder _ word false
  rounds_poly := ⟨1, 1, fun word => by
    change word.length ≤ 1 * (word.length + 1) ^ 1
    rw [pow_one]
    omega⟩
  space word := 2 * word.length + 2
  space_le word state hreach := by
    have hsuffix : (state : List Bool × Bool).1.length ≤ word.length :=
      (parityMachine_suffix hreach).length_le
    have hlength := length_encPair (enc₁ := encBits) (enc₂ := encBool) (state : List Bool × Bool)
    change (encPair encBits encBool state).length ≤ 2 * word.length + 2
    rw [hlength]
    change 2 * (state : List Bool × Bool).1.length + 1 + 1 ≤ 2 * word.length + 2
    omega
  space_poly := ⟨2, 1, fun word => by
    change 2 * word.length + 2 ≤ 2 * (word.length + 1) ^ 1
    rw [pow_one]
    omega⟩

/-- The parity program, handled by the fair coin, is strict PPT by machine adequacy. -/
theorem parityProgram_isPPTOn :
    IsPPTOn encBits encBool fun word => (parityProgram word).liftM fair :=
  PolyRun.isPPTOn (bd := parityBoundary) fair fair_isPPTOn parityRun parityMachine_implements

/-! ## Three kinds of request -/

/-- The three kinds of request. -/
inductive Kind
  | choose
  | coin
  | guess
  deriving DecidableEq

instance Kind.instFinite : Finite Kind :=
  Finite.of_injective (β := Fin 3) (fun | .choose => 0 | .coin => 1 | .guess => 2) <| by
    intro a b h
    cases a <;> cases b <;> simp_all

/-- The payload each kind of request carries. -/
abbrev Payload : Kind → Type
  | .choose => List Bool
  | .coin => Unit
  | .guess => List Bool

/-- The answer each kind of request receives. -/
abbrev Answer : Kind → Type
  | .choose => List Bool
  | .coin => Bool
  | .guess => Bool

def payloadEncoding : ∀ t, Payload t ↪ List Bool
  | .choose => encBits
  | .coin => encUnit
  | .guess => encBits

def answerEncoding : ∀ t, Answer t ↪ List Bool
  | .choose => encBits
  | .coin => encBool
  | .guess => encBool

/-- `choose w` answers a word, `coin` answers a bit and `guess w` answers a bit. -/
abbrev Game : PFunctor.{0, 0} := PFunctor.sigma fun t => monomial (Payload t) (Answer t)

instance Payload.instDecidableEq : ∀ t, DecidableEq (Payload t)
  | .choose | .guess => inferInstanceAs (DecidableEq (List Bool))
  | .coin => inferInstanceAs (DecidableEq Unit)

instance : DecidableEq Game.A := inferInstanceAs (DecidableEq (Σ t, Payload t))

/-- A request is encoded by its kind and payload, and an answered request by the request and the
answer. -/
noncomputable def positionEncoding : Game.A ↪ List Bool := encSigma (encFinite Kind) payloadEncoding

noncomputable def indexEncoding : Game.Idx ↪ List Bool :=
  encSigmaIdx positionEncoding answerEncoding

variable (chooser : List Bool → ProbComp (List Bool)) (guesser : List Bool → ProbComp Bool)

/-- The chooser answers `choose`, a fair bit answers `coin` and the guesser answers `guess`. -/
noncomputable def procedure : ∀ t, Handler ProbComp (monomial (Payload t) (Answer t))
  | .choose => ⟨chooser⟩
  | .coin => ⟨fun _ => ProbComp.uniform Bool⟩
  | .guess => ⟨guesser⟩

noncomputable def gameHandler : Handler ProbComp Game := Handler.sigma (procedure chooser guesser)

/-- Everything a call over `Game` needs, once the chooser and the guesser are strict PPT. -/
theorem gameAccess (hchooser : IsPPTOn encBits encBits chooser)
    (hguesser : IsPPTOn encBits encBool guesser) :
    SigmaAccess payloadEncoding answerEncoding (gameHandler chooser guesser) positionEncoding
      indexEncoding :=
  .of_isPPTOn (encFinite Kind) fun
    | .choose => hchooser
    | .coin => isPPTOn_uniform_bool encUnit
    | .guess => hguesser

/-- The certificate is the handler hypothesis of `PolyRun.isPPTOn` for every polynomial run over
`Game` at these position and index encodings. -/
example {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hchooser : IsPPTOn encBits encBits chooser) (hguesser : IsPPTOn encBits encBool guesser)
    (run : PolyRun StepClass.multiTapePolyTime ⟨input, output, positionEncoding, indexEncoding⟩
      fun position answer =>
        answer ∈ (ProbComp.eval (gameHandler chooser guesser position)).support)
    {program : α → Game.FreeM β} (himplements : run.machine.Implements program) :
    IsPPTOn input output fun a => (program a).liftM (gameHandler chooser guesser) :=
  PolyRun.isPPTOn _ (gameAccess chooser guesser hchooser hguesser).isPPTOn run himplements

/-- Ask the chooser at the input word, flip the coin, ask the guesser at the chosen word, and
return whether the guess is the coin. -/
def gameProgram (word : List Bool) : Game.FreeM Bool :=
  (FreeM.lift (P := Game) (sigma.mk .choose word)).bind fun (chosen : List Bool) =>
    (FreeM.lift (P := Game) (sigma.mk .coin ())).bind fun (bit : Bool) =>
      (FreeM.lift (P := Game) (sigma.mk .guess chosen)).bind fun (guess : Bool) =>
        FreeM.pure (bit == guess)

/-- The game program, handled by the game handler, is strict PPT. Its run is three calls chained
by `PolyRun.seqCompWithInput`: each later call reads the results before it beside the input word. -/
theorem gameProgram_isPPTOn (hchooser : IsPPTOn encBits encBits chooser)
    (hguesser : IsPPTOn encBits encBool guesser) :
    IsPPTOn encBits encBool fun word => (gameProgram word).liftM (gameHandler chooser guesser) := by
  have access := gameAccess chooser guesser hchooser hguesser
  let bd : Boundary StepClass.multiTapePolyTime Game (List Bool) Bool :=
    ⟨encBits, encBool, positionEncoding, indexEncoding⟩
  let bd₁ := bd.withOut encBits
  let bd₂ := bd₁.strongMid encBool
  let bd₃ := bd₂.strongMid encBool
  -- Choose at the input word, flip the coin, and guess at the chosen word against the coin.
  have hpayload₃ : ComputableInPolyTime (fun input : Bool × List Bool × List Bool => input.2.1)
      bd₃.input encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hg₃ : ComputableInPolyTime
      (fun pair : (Bool × List Bool × List Bool) × Bool => pair.1.1 == pair.2)
      (encPair bd₃.input encBool) encBool :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).beq
      (ComputableInPolyTime.snd _ _)
  let R₁ := PolyRun.handledCall (bd := bd₁) access .choose (payload := id) .id'
    (ComputableInPolyTime.snd _ _)
  let R₂ := PolyRun.handledCall (bd := bd₂) access .coin (.const ()) (ComputableInPolyTime.snd _ _)
  let R₃ := PolyRun.handledCall (bd := bd₃) access .guess hpayload₃ hg₃
  exact PolyRun.isPPTOn (bd := bd) (program := gameProgram) _ access.isPPTOn
    (R₁.seqCompWithInput (R₂.seqCompWithInput R₃))
    (R₁.implements_seqCompWithInput _ (PolyRun.implements_handledCall _ _ _ _)
      (R₂.implements_seqCompWithInput R₃ (PolyRun.implements_handledCall _ _ _ _)
        (PolyRun.implements_handledCall _ _ _ _)))

/-! ## One call to a word procedure -/

/-- A request carries a word, and its answer is a word. -/
abbrev Ask := monomial (List Bool) (List Bool)

/-- An index is encoded as the pair of its request and its answer. -/
def askIndex : Ask.Idx ↪ List Bool :=
  (Equiv.sigmaEquivProd (List Bool) (List Bool)).toEmbedding.trans (encPair encBits encBits)

/-- The input, the result and each request are words, and an index is a pair of words. -/
def askBoundary : Boundary StepClass.multiTapePolyTime Ask (List Bool) (List Bool) :=
  ⟨encBits, encBits, encBits, askIndex⟩

/-- The handler that answers each request with the chooser's word. -/
def askHandler : Handler ProbComp Ask where
  toFun := chooser

/-- An index and the pair of its request and answer have the same encoding. -/
theorem computableInPolyTime_askIndex_pair :
    ComputableInPolyTime (fun index : Ask.Idx => (index.1, index.2)) askIndex
      (encPair encBits encBits) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The handler is strict PPT once the chooser is. -/
theorem askHandler_isPPTOn (hchooser : IsPPTOn encBits encBits chooser) :
    IsPPTOn encBits askIndex fun position =>
      (fun answer => (⟨position, answer⟩ : Ask.Idx)) <$> askHandler chooser position :=
  hchooser.map_with (ComputableInPolyTime.of_eq fun _ => rfl)

/-- The program that asks at its input word and returns the answer, handled by the chooser, is
strict PPT. The run is one `PolyRun.call`, whose tag test and bound on results come from the
projection that reads the request of an index and from the handler certificate. -/
theorem askProgram_isPPTOn (hchooser : IsPPTOn encBits encBits chooser) :
    IsPPTOn encBits encBits fun word =>
      ((FreeM.lift word : Ask.FreeM (List Bool)).bind FreeM.pure).liftM (askHandler chooser) := by
  have hquery : ComputableInPolyTime (id : List Bool → List Bool) encBits encBits := .id'
  have hanswer : ComputableInPolyTime (fun x : List Bool × Ask.Idx => x.2.2)
      (encPair encBits askIndex) encBits :=
    ((ComputableInPolyTime.snd _ _).comp computableInPolyTime_askIndex_pair).comp
      (ComputableInPolyTime.snd _ _)
  have hhandler := askHandler_isPPTOn chooser hchooser
  have htag := Lens.isAdmissible_id_multiTapePolyTime askBoundary
    ((ComputableInPolyTime.fst _ _).comp computableInPolyTime_askIndex_pair)
  have hout := PolyRun.exists_size_answer_le_of_isPPTOn askBoundary _ hhandler hquery hanswer
  exact PolyRun.isPPTOn (bd := askBoundary) _ hhandler (PolyRun.call hquery hanswer htag hout)
    (PolyRun.implements_call hquery hanswer htag hout)

/-- The machine adequacy proof gives a uniform fair-coin machine for the program. -/
noncomputable example (hchooser : IsPPTOn encBits encBits chooser) :
    FreeM.MachineRealization (askHandler chooser) encBits encBits fun word =>
      (FreeM.lift word : Ask.FreeM (List Bool)).bind FreeM.pure :=
  FreeM.MachineRealization.ofIsPPTOn (askProgram_isPPTOn chooser hchooser)

end PolyFunFrontierTest.Adequacy
