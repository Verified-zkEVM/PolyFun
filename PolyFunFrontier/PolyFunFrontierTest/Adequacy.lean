/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.Realizability.Adequacy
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

A toy interface has three kinds of request: a word request, a coin and a second word request. Its
handler gets its certificate from `Handler.isPPTOn_of_finite_cases`. The two word requests are
answered by arbitrary strict PPT procedures on words, `chooser` with a word and `guesser` with a
bit, so each kind has its own payload and answer types. The example fails if
`Handler.isPPTOn_of_finite_cases` stops accepting a different payload and answer type for each
kind, or if its conclusion stops having the form of the handler hypothesis of `PolyRun.isPPTOn`.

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

/-- `choose w` answers a word, `coin` answers a bit and `guess w` answers a bit. -/
abbrev Game : PFunctor.{0, 0} :=
  ⟨List Bool ⊕ (Unit ⊕ List Bool), Sum.elim (fun _ => List Bool) (Sum.elim (fun _ => Bool)
    fun _ => Bool)⟩

/-- The three kinds of request. -/
inductive Kind
  | choose
  | coin
  | guess

instance Kind.instFinite : Finite Kind :=
  Finite.of_injective (β := Fin 3) (fun | .choose => 0 | .coin => 1 | .guess => 2) <| by
    intro a b h
    cases a <;> cases b <;> simp_all

/-- A kind is encoded by its rank in a fixed enumeration. -/
noncomputable def kindEncoding : Kind ↪ List Bool := encFinite Kind

/-- The kind of a request. -/
def kind : Game.A → Kind := Sum.elim (fun _ => .choose) (Sum.elim (fun _ => .coin) fun _ => .guess)

/-- The payload each kind of request carries. -/
def Payload : Kind → Type
  | .choose => List Bool
  | .coin => Unit
  | .guess => List Bool

/-- The answer each kind of request receives. -/
def Answer : Kind → Type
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

def positionEncoding : Game.A ↪ List Bool := encSum encBits (encSum encUnit encBits)

/-- The word a request carries, with the empty word at a request of the other kind. -/
def chooseWord : Game.A → List Bool := Sum.elim id fun _ => []

def guessWord : Game.A → List Bool := Sum.elim (fun _ => []) (Sum.elim (fun _ => []) id)

/-- An index as a request with its answer, without the dependent pair. -/
def indexWord : Game.Idx → (List Bool × List Bool) ⊕ (Bool ⊕ (List Bool × Bool))
  | ⟨.inl word, answer⟩ => .inl (word, answer)
  | ⟨.inr (.inl ()), bit⟩ => .inr (.inl bit)
  | ⟨.inr (.inr word), bit⟩ => .inr (.inr (word, bit))

/-- Rebuild an index from a request and its answer. -/
def wordIndex : (List Bool × List Bool) ⊕ (Bool ⊕ (List Bool × Bool)) → Game.Idx
  | .inl (word, answer) => ⟨.inl word, answer⟩
  | .inr (.inl bit) => ⟨.inr (.inl ()), bit⟩
  | .inr (.inr (word, bit)) => ⟨.inr (.inr word), bit⟩

theorem indexWord_injective : Function.Injective indexWord :=
  Function.LeftInverse.injective (g := wordIndex) <| by rintro ⟨_ | _ | _, _⟩ <;> rfl

def indexEncoding : Game.Idx ↪ List Bool :=
  (⟨indexWord, indexWord_injective⟩ : Game.Idx ↪ _).trans
    (encSum (encPair encBits encBits) (encSum encBool (encPair encBits encBool)))

def payload : ∀ t, Game.A → Payload t
  | .choose => chooseWord
  | .coin => fun _ => ()
  | .guess => guessWord

def reply : ∀ t, Game.A → Answer t → Game.Idx
  | .choose => fun position (answer : List Bool) => ⟨.inl (chooseWord position), answer⟩
  | .coin => fun _ (bit : Bool) => ⟨.inr (.inl ()), bit⟩
  | .guess => fun position (bit : Bool) => ⟨.inr (.inr (guessWord position)), bit⟩

variable (chooser : List Bool → ProbComp (List Bool)) (guesser : List Bool → ProbComp Bool)

/-- The game handler: the chooser answers `choose`, a fair bit answers `coin` and the guesser
answers `guess`. -/
noncomputable def gameHandler : Handler ProbComp Game where
  toFun
    | .inl word => chooser word
    | .inr (.inl ()) => ProbComp.uniform Bool
    | .inr (.inr word) => guesser word

noncomputable def procedure : ∀ t, Payload t → ProbComp (Answer t)
  | .choose => chooser
  | .coin => fun _ => ProbComp.uniform Bool
  | .guess => guesser

/-- The game handler is strict PPT once the chooser and the guesser are. -/
theorem gameHandler_isPPTOn (hchooser : IsPPTOn encBits encBits chooser)
    (hguesser : IsPPTOn encBits encBool guesser) :
    IsPPTOn positionEncoding indexEncoding fun position =>
      (fun answer => (⟨position, answer⟩ : Game.Idx)) <$> gameHandler chooser guesser position := by
  have hchoose : ComputableInPolyTime chooseWord positionEncoding encBits :=
    ComputableInPolyTime.sumElim .id' (.const [])
  have hguess : ComputableInPolyTime guessWord positionEncoding encBits :=
    ComputableInPolyTime.sumElim (.const []) (ComputableInPolyTime.sumElim (.const []) .id')
  refine (gameHandler chooser guesser).isPPTOn_of_finite_cases (tagEncoding := kindEncoding)
    (payloadEncoding := payloadEncoding) (answerEncoding := answerEncoding) (tag := kind)
    (payload := payload) (procedure := procedure chooser guesser) (reply := reply)
    (ComputableInPolyTime.sumElim (.const _) (ComputableInPolyTime.sumElim (.const _) (.const _)))
    (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_
  · cases t
    · exact hchoose
    · exact ComputableInPolyTime.const ()
    · exact hguess
  · cases t
    · exact hchooser
    · exact isPPTOn_uniform_bool encUnit
    · exact hguesser
  · cases t
    · exact ((ComputableInPolyTime.sumInl _ (encSum encBool (encPair encBits encBool))).comp
        ((hchoose.comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
    · exact ((ComputableInPolyTime.sumInr (encPair encBits encBits) _).comp
        ((ComputableInPolyTime.sumInl _ (encPair encBits encBool)).comp
          (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
    · exact ((ComputableInPolyTime.sumInr (encPair encBits encBits) _).comp
        ((ComputableInPolyTime.sumInr encBool _).comp
          ((hguess.comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl
  · rintro (_ | ⟨⟩ | _) <;> rfl

/-- The certificate is the handler hypothesis of `PolyRun.isPPTOn` for every polynomial run over
`Game` at these position and index encodings. -/
example {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hchooser : IsPPTOn encBits encBits chooser) (hguesser : IsPPTOn encBits encBool guesser)
    (run : PolyRun StepClass.multiTapePolyTime ⟨input, output, positionEncoding, indexEncoding⟩
      fun position answer =>
        answer ∈ (ProbComp.eval (gameHandler chooser guesser position)).support)
    {program : α → Game.FreeM β} (himplements : run.machine.Implements program) :
    IsPPTOn input output fun a => (program a).liftM (gameHandler chooser guesser) :=
  PolyRun.isPPTOn _ (gameHandler_isPPTOn chooser guesser hchooser hguesser) run himplements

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
