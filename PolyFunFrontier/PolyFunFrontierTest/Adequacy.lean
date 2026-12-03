/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.Realizability.Adequacy
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling

/-!
# Machine adequacy on a coin and on a three-request interface

A one-coin machine, built by hand, satisfies every hypothesis of `PolyRun.isPPTOn` at once: its
handler draws a fair bit, its states are optional bits, and its run makes one query. The adequacy
theorem then gives the uniform PPT certificate of the coin program. The example fails if the
hypotheses of `PolyRun.isPPTOn` stop being jointly satisfiable by a finite machine, for instance if
a hypothesis demands a bound that no run of one query meets.

A toy interface with three kinds of request, shaped like an encryption game, gets its handler
certificate from `Handler.isPPTOn_of_finite_cases`. The first request sends a word to a chooser,
the second draws a fair bit and the third sends a word to a guesser. The chooser and the guesser
are arbitrary strict PPT procedures on their own word encodings, and each request has its own
payload and answer types.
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

theorem coinImplements : coinMachine.Implements coinProgram := by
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
  PolyRun.isPPTOn (bd := coinBoundary) fair fair_isPPTOn coinRun coinImplements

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

/-- A kind is encoded by a fixed word. -/
def kindEncoding : Kind ↪ List Bool :=
  ⟨fun
    | .choose => [false]
    | .coin => [true, false]
    | .guess => [true, true], by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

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

end PolyFunFrontierTest.Adequacy
