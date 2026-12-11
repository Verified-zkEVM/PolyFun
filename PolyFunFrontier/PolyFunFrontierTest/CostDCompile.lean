/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.Compile
public import PolyFunFrontier.IPFunctor.Scoped.CostD.Realization
public import PolyFunFrontier.Realizability.Adequacy.Derivation
public import PolyFunFrontier.Realizability.MultiTape.Loop
public import PolyFunFrontierTest.CostDLoop
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.PolyTime

/-!
# The hypotheses of `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` and of its PPT corollary
hold together

A loop over words without calls, `iter n (λ s. f s) x`, with a primitive `f` priced by `pr` and a
step priced by `st`, tests the hypotheses of `isPPTOn_den_of_costUnder_le` that do not concern
calls:

* copying (`f := id`), priced by length, with steps at no cost and a unary counter, meets every
  hypothesis (`Examples.copy_satisfies`). It fails if unary counts come to need a step price, or if
  the theorem gains a hypothesis that a loop without calls cannot meet;
* doubling (`f y := y ++ y`) at one unit meets every hypothesis except the price hypothesis, since
  no constant covers the length of `y ++ y` beyond one unit (`Examples.not_doubling_hprimOut`), and
  is not strict PPT (`Examples.not_isPPTOn_doubling`), so the price hypothesis cannot be dropped.
  The other hypotheses are `Examples.double_polyTime`, `Examples.costUnder_eval_doubling` and
  `Examples.doubling_polyBounded`, with the counter law `StepClass.isNatRep_encUnary` and a step at
  one unit.

Words with reversal as the one primitive, and one call from words to words whose allowed answers
are no longer than its argument. The loop `iter n (λ s. query () (reverse s)) x` calls once in
every round. At `StepClass.multiTapePolyTime`, with words in `encBits`, counters in unary, and the
calls and answer indices of `oneCall + y` in the silent encodings of `Boundary.withSilent`, it
meets every hypothesis of `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le`:

* the counter law is `StepClass.isNatRep_encUnary`, and the constant maps are
  `ComputableInPolyTime.const`;
* a step costs one unit;
* the tag test is `Lens.isAdmissible_id_multiTapePolyTime`, since the position of an answer index
  is read in polynomial time (`computableInPolyTime_fst_silent`);
* a call is tagged by the left injection, and its answer is read back from the answer index, with
  the empty word at the silent answer (`answer`);
* reversal is priced by the length of its argument and a call is charged the length of its
  argument, which cover the lengths of their results with the constant `0`, so `n` rounds from `x`
  cost at most `n * (1 + 2 * |x|)` over the allowed answers (`costUnder_eval_callLoop_le`), a
  polynomial in the size of the input.

The example applies `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` to these witnesses, so it
checks them against the theorem's own binders and gives the loop a polynomial run with silent calls
on every input. It fails if `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` gains a hypothesis
that these encodings cannot meet together with the others, or if a hypothesis changes so that the
loop fails it.

The same loop, handled by a fair coin that answers a call with its argument or the empty word,
meets every hypothesis of `isPPTOn_den_of_costUnder_le`, so it is strict PPT once handled. The
handler certificate and the bound on answers hold there at an operation the loop calls; the
copying loop has no operations, so it meets them vacuously. This example fails if that theorem
gains a hypothesis that a handler with calls cannot meet together with the others, or if a
hypothesis on the handler changes so that this one fails it.

Neither loop grows its state: copying keeps it, and reversal followed by an answer at most as long
as its argument does not lengthen it. The loop `iter n (λ s. s ++ [true]) x`, with appending priced
by the length of its result, lengthens its state by one in every round, and costs at most
`n * (2 + |x| + n)`. It meets every hypothesis of `isPPTOn_den_of_costUnder_le`, so this example
fails if that theorem gains a hypothesis that a loop whose state grows cannot meet, such as
primitives that never lengthen their argument.

With binary counters (`StepClass.isNatRep_encNat`), a count is not at most its length, so the
step price must bound the rounds, and a loop over the counter costs at least the count, which is
exponential in the number of digits of the input. None of these loops meets the cost hypothesis
there, and no term whose result depends on the counter does. Reversal of the word, which does not
read the counter and costs the length of the word, meets every hypothesis of
`isPPTOn_den_of_costUnder_le` at binary counters, handled by the coin. The last example fails if
that theorem stops accepting a representation of counts whose size is not the count.
-/
public section

namespace PolyFunFrontierTest.CostDCompile

open IPFunctor IPFunctor.CostD IPFunctor.ScopedSignature PFunctor PFunctor.StepClass
  PFunctor.DynSystem.DynComputation Turing.MultiTapeTM PolyFunFrontierTest.CostDLoop
open Cslib (ProbComp)
open Cslib.Probability (IsPPTOn isPPTOn_uniform_bool)

/-! ## A loop without calls

One loop over words, `iter n (λ s. f s) x`, with a primitive `f` priced by `pr` and a step priced by
`st`, is `CostDLoop.loop` over words. It makes no calls, and its tick cost is
`∑ i < n, (st + pr (f^[i] x))` (`Examples.costUnder_eval_loop`). -/

namespace Examples

/-- An exponential eventually exceeds a polynomial. -/
theorem exists_mul_pow_lt_two_pow (c d : ℕ) : ∃ n, c * (2 * n + 1 + 1 + 1) ^ d < 2 ^ n := by
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two (α := ℝ))).const_mul
    ((c : ℝ) * 5 ^ d)
  rw [mul_zero] at hlim
  obtain ⟨n, hn, hn1⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
    (Filter.eventually_ge_atTop 1)).exists
  refine ⟨n, ?_⟩
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hreal : (c : ℝ) * 5 ^ d * (n : ℝ) ^ d < 2 ^ n := by
    rwa [mul_div_assoc', div_lt_one hpos] at hn
  have hle : c * (2 * n + 1 + 1 + 1) ^ d ≤ c * 5 ^ d * n ^ d := by
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  exact_mod_cast hle.trans_lt (by exact_mod_cast hreal)

variable (f : List Bool → List Bool) (pr : List Bool → ℕ∞)

/-- Words, with one primitive `f`. -/
abbrev words : Ground.{0} :=
  Ground.ofBase Unit (fun _ => List Bool) (fun _ _ => Unit) fun _ x => f x

/-- `iter n (λ s. f s) x`, without calls. -/
@[expose] def loop : Tm (noCalls (words f)) [.nat, .base ()] (.base ()) :=
  CostDLoop.loop (B := words f) (g := ()) ()

/-- A step at `st`, the primitive at `pr`. -/
@[expose] def priceOf (st : ℕ∞) : Price (words f) ℕ∞ := Price.ofBase st fun _ x => pr x

theorem den_loop (n : ℕ) (x : List Bool) : (loop f).den (counterEnv n x) = pure (f^[n] x) := by
  have h : (loop f).den (counterEnv n x) =
      iterT (Runner.untimed (noCalls (words f))) (Price.unit (words f)) (c := .base ())
        (fun s : List Bool =>
          (pure (f s) : PFunctor.FreeM (noCalls (words f)).toPFunctor (List Bool))) x n :=
    rfl
  rw [h]
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterT]
    rw [ih, Function.iterate_succ_apply']
    rfl

/-- The tick cost of the loop, along any answers of the calls, of which it makes none:
`CostDLoop.costUnder_eval_loop` over words. -/
theorem costUnder_eval_loop
    {allows : (x : (noCalls (words f)).toPFunctor.A) → (noCalls (words f)).toPFunctor.B x → Prop}
    (st : ℕ∞) (n : ℕ) (x : List Bool) :
    FreeM.costUnder (Sum.elim (fun _ => 0) id) (allowsLeft allows)
      ((loop f).eval (priceOf f pr st) (counterEnv n x)) =
      ∑ i ∈ Finset.range n, (st + pr (f^[i] x)) :=
  CostDLoop.costUnder_eval_loop _ allows (priceOf f pr st) () n x

/-! ### Copying without a step price meets every hypothesis -/

/-- Copying, priced by length and with steps at no cost, meets every hypothesis of
`isPPTOn_den_of_costUnder_le` with a unary counter, whose counts are at most their lengths. -/
theorem copy_satisfies :
    IsPPTOn (encPair encUnary encBits) encBits
      fun p : ℕ × List Bool =>
        ((loop id).den (counterEnv p.1 p.2)).liftM (noHandler (words id)) :=
  isPPTOn_den_of_costUnder_le (fun _ => encBits) isNatRep_encUnary (noHandler (words id))
    (loop id) (loop_firstOrder _) (fun e => e.elim)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => ComputableInPolyTime.id') p)
    (priceOf id (fun x => x.length) 0) (fun _ => 0) (.inr fun n => (size_encUnary n).ge)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => ⟨0, fun x =>
      show ((x.length : ℕ) : ℕ∞) ≤ ((x.length : ℕ) : ℕ∞) + ((0 : ℕ) : ℕ∞) by simp⟩) p)
    (fun e => e.elim)
    (bound := fun p => p.1 * (1 + p.2.length))
    (PolyBounded.mul (PolyBounded.self.mono fun p => by simp; omega)
      (PolyBounded.self.mono fun p => by simp))
    (fun p => by
      rw [costUnder_eval_loop]
      simp [mul_add])

/-! ### Doubling at one unit is not strict PPT -/

theorem length_iterate_double (n : ℕ) (x : List Bool) :
    ((fun y : List Bool => y ++ y)^[n] x).length = 2 ^ n * x.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', List.length_append, ih]; ring

/-- The doubling primitive is polynomial-time. -/
theorem double_polyTime :
    ComputableInPolyTime (fun x : List Bool => x ++ x) encBits encBits := by
  polytime

theorem costUnder_eval_doubling
    {allows : (x : (noCalls (words fun y => y ++ y)).toPFunctor.A) →
      (noCalls (words fun y => y ++ y)).toPFunctor.B x → Prop} (p : ℕ × List Bool) :
    FreeM.costUnder (Sum.elim (fun _ => (0 : ℕ∞)) id) (allowsLeft allows)
      ((loop (fun y => y ++ y)).eval (priceOf _ (fun _ => 1) 1) (counterEnv p.1 p.2)) =
      ((2 * p.1 : ℕ) : ℕ∞) := by
  rw [costUnder_eval_loop]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem doubling_polyBounded :
    PolyBounded (fun p => (encPair encUnary encBits p).length)
      fun p : ℕ × List Bool => 2 * p.1 :=
  PolyBounded.self.mono fun p => by simp; omega

/-- The price hypothesis fails for doubling at one unit: no constant covers the length of the
result beyond the price. -/
theorem not_doubling_hprimOut :
    ¬ ∃ c : ℕ, ∀ x : List Bool,
      ((encBits ((words fun y => y ++ y).apply (a := .base ()) (b := .base ()) () x)).length :
          ℕ∞) ≤
        (priceOf (fun y => y ++ y) (fun _ => 1) 1).prim (a := .base ()) (b := .base ()) () x +
          c := by
  rintro ⟨c, h⟩
  have := h (List.replicate (c + 1) true)
  simp only [priceOf, Price.ofBase, Ground.BasePrim.elim_base, Ground.baseApply, encBits,
    Function.Embedding.coe_refl, id, List.length_append, List.length_replicate] at this
  norm_cast at this
  omega

theorem not_isPPTOn_doubling :
    ¬ IsPPTOn (encPair encUnary encBits) encBits fun p : ℕ × List Bool =>
      ((loop fun y => y ++ y).den (counterEnv p.1 p.2)).liftM (noHandler _) := by
  intro h
  obtain ⟨c, d, hlen⟩ := h.length_le
  obtain ⟨n, hn⟩ := exists_mul_pow_lt_two_pow c d
  have hmem := hlen (n, [true]) ((fun y : List Bool => y ++ y)^[n] [true]) (by
    simp [den_loop, PFunctor.FreeM.liftM_pure])
  simp only [encBits, Function.Embedding.coe_refl, id, length_iterate_double, length_encPair,
    encUnary_apply, List.length_replicate, List.length_singleton] at hmem
  omega

end Examples

/-! ## The loop -/

/-- Words, with reversal as the one primitive. -/
abbrev words : Ground.{0} :=
  Ground.ofBase Unit (fun _ => List Bool) (fun _ _ => Unit) fun _ x => x.reverse

/-- One call, from words to words. -/
abbrev oneCall : Effect words := Effect.ofBase Unit (fun _ => ()) (fun _ => ())

/-- `iter n (λ s. query () (reverse s)) x`. -/
def callLoop : Tm oneCall [.nat, .base ()] (.base ()) :=
  Tm.iter (Tm.var .zero) (Tm.lam (Tm.query () (Tm.prim (a := .base ()) () (Tm.var .zero))))
    (Tm.var (.succ .zero))

theorem callLoop_firstOrder : callLoop.FirstOrder := by
  unfold callLoop
  refine .iterLam trivial (.var _) ?_ (.var _)
  apply Tm.FirstOrder.query
  apply Tm.FirstOrder.prim
  exact .var _

/-! ## Encodings -/

/-- Words, counters in unary and the unit. -/
def leafRepr : LeafRepr multiTapePolyTime.{0} words := ⟨fun _ => encBits, encUnary, encUnit⟩

/-- A call is its argument. -/
def callEquiv : oneCall.toPFunctor.A ≃ List Bool where
  toFun x := x.2
  invFun w := ⟨(), w⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An answer index is the argument of its call and the answer. -/
def indexEquiv : oneCall.toPFunctor.Idx ≃ List Bool × List Bool where
  toFun i := (i.1.2, i.2)
  invFun w := ⟨⟨(), w.1⟩, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encodings of the calls and the answer indices of `oneCall`, with the silent summand. -/
def interface : InterfaceBoundary multiTapePolyTime.{0} (oneCall.toPFunctor + PFunctor.y) :=
  ⟨encSilentPos (encOfEquiv callEquiv encBits),
    encSilentIdx (encOfEquiv indexEquiv (encPair encBits encBits))⟩

/-- The position of an answer index of `oneCall` is read in polynomial time. -/
theorem hfst : ComputableInPolyTime (fun index : oneCall.toPFunctor.Idx => index.1)
    (encOfEquiv indexEquiv (encPair encBits encBits)) (encOfEquiv callEquiv encBits) :=
  ((ComputableInPolyTime.fst encBits encBits).comp
    (ComputableInPolyTime.of_eq (f := indexEquiv) fun _ => rfl)).of_enc_eq fun _ => rfl

/-- The answer of a call, read from its argument and an answer index of `oneCall + y`, with the
empty word at the silent answer. -/
def answer : List Bool × (oneCall.toPFunctor + PFunctor.y).Idx → List Bool
  | (_, ⟨.inl _, d⟩) => d
  | (_, ⟨.inr _, _⟩) => []

theorem answer_polyTime : ComputableInPolyTime answer (encPair encBits interface.idx) encBits := by
  have hleft : ComputableInPolyTime (fun index : oneCall.toPFunctor.Idx => index.2)
      (encOfEquiv indexEquiv (encPair encBits encBits)) encBits :=
    ((ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.of_eq (f := indexEquiv) fun _ => rfl)).of_enc_eq fun _ => rfl
  have hsum := ((ComputableInPolyTime.sumElim hleft
      (ComputableInPolyTime.const (encIn := encUnit) ([] : List Bool))).comp
    (ComputableInPolyTime.of_eq (f := silentIdxEquiv)
      (encIn := encSilentIdx (encOfEquiv indexEquiv (encPair encBits encBits))) fun _ => rfl)).comp
    (ComputableInPolyTime.snd encBits interface.idx)
  refine hsum.of_enc_eq ?_
  rintro ⟨_, _ | _, _⟩ <;> rfl

/-! ## Prices, charges and the cost of the loop -/

/-- Every step at one unit, reversal at the length of its argument. -/
def lengthPrice : Price words ℕ∞ := Price.ofBase 1 fun _ x => x.length

/-- A call is charged the length of its argument. -/
def lengthCharge (x : oneCall.toPFunctor.A) : ℕ∞ := x.2.length

/-- An answer is no longer than the argument of its call. -/
def shorter (x : oneCall.toPFunctor.A) (d : oneCall.toPFunctor.B x) : Prop :=
  d.length ≤ x.2.length

/-- The body of the loop, `query () (reverse s)`. -/
abbrev body : Tm oneCall [.base (), .nat, .base ()] (.base ()) :=
  Tm.query () (Tm.prim (a := .base ()) () (Tm.var .zero))

/-- From a word of length at most `m`, every allowed answer is again of length at most `m`, so
each round costs at most `1 + 2 * m`. -/
theorem costUnder_iterT_le {β : Type} (η : Env (Val words (Ticked oneCall.toPFunctor ℕ∞))
    [.nat, .base ()]) (m : ℕ) (K : ℕ∞)
    (k : List Bool → PFunctor.FreeM (Ticked oneCall.toPFunctor ℕ∞) β)
    (hk : ∀ s : List Bool, s.length ≤ m →
      FreeM.costUnder (Sum.elim lengthCharge id) (allowsLeft shorter) (k s) ≤ K) :
    ∀ (n : ℕ) (s : List Bool), s.length ≤ m →
    FreeM.costUnder (Sum.elim lengthCharge id) (allowsLeft shorter)
        (iterT (Runner.timed oneCall ℕ∞) lengthPrice (c := .base ())
          (fun x => body.eval lengthPrice (Env.cons x η)) s n >>= k) ≤
      ((n * (1 + 2 * m) : ℕ) : ℕ∞) + K := by
  intro n
  induction n with
  | zero => intro s hs; simpa [iterT] using hk s hs
  | succ n ih =>
    intro s hs
    rw [iterT_succ', bind_assoc, bind_assoc]
    change FreeM.costUnder _ _ (FreeM.liftBind (P := Ticked oneCall.toPFunctor ℕ∞) (Sum.inr 1)
      fun _ => FreeM.liftBind (P := Ticked oneCall.toPFunctor ℕ∞) (Sum.inr (s.length : ℕ∞))
        fun _ => FreeM.liftBind (P := Ticked oneCall.toPFunctor ℕ∞) (Sum.inl ⟨(), s.reverse⟩)
          fun d => iterT (Runner.timed oneCall ℕ∞) lengthPrice (c := .base ())
            (fun x => body.eval lengthPrice (Env.cons x η)) d n >>= k) ≤ _
    rw [FreeM.costUnder_liftBind_const ⟨PUnit.unit, trivial⟩,
      FreeM.costUnder_liftBind_const ⟨PUnit.unit, trivial⟩, FreeM.costUnder_liftBind]
    simp only [Sum.elim_inr, Sum.elim_inl, id, lengthCharge]
    have harith : 1 + s.length + s.length + n * (1 + 2 * m) ≤ (n + 1) * (1 + 2 * m) := by
      nlinarith
    calc _ ≤ (1 : ℕ∞) + (s.length + (s.reverse.length + (((n * (1 + 2 * m) : ℕ) : ℕ∞) + K))) := by
          gcongr
          exact iSup₂_le fun d hd =>
            ih d ((show d.length ≤ s.reverse.length from hd).trans (by simpa using hs))
      _ = ((1 + s.length + s.length + n * (1 + 2 * m) : ℕ) : ℕ∞) + K := by
          rw [List.length_reverse]; push_cast; ring
      _ ≤ _ := by gcongr

theorem eval_callLoop (n : ℕ) (x : List Bool) :
    callLoop.eval lengthPrice (counterEnv n x) =
      iterT (Runner.timed oneCall ℕ∞) lengthPrice (c := .base ())
        (fun s => body.eval lengthPrice (Env.cons s (counterEnv n x))) x n >>= pure := by
  rw [bind_pure]
  rfl

theorem costUnder_eval_callLoop_le (p : ℕ × List Bool) :
    FreeM.costUnder (Sum.elim lengthCharge id) (allowsLeft shorter)
      (callLoop.eval lengthPrice (counterEnv p.1 p.2)) ≤
        ((p.1 * (1 + 2 * p.2.length) : ℕ) : ℕ∞) := by
  rw [eval_callLoop]
  simpa using costUnder_iterT_le _ p.2.length 0 pure (fun _ _ => by simp) p.1 p.2 le_rfl

theorem isPolyBounded_bound : IsPolyBounded (C := multiTapePolyTime.{0}) (encPair encUnary encBits)
    fun p : ℕ × List Bool => p.1 * (1 + 2 * p.2.length) := ⟨1, 2, fun p => by
  change _ ≤ 1 * ((encPair encUnary encBits p).length + 1) ^ 2
  rw [length_encPair]
  simp only [encUnary_apply, List.length_replicate, encBits_apply]
  nlinarith⟩

/-- Reversal is polynomial-time. -/
theorem reverse_polyTime :
    ComputableInPolyTime (fun x : List Bool => x.reverse) encBits encBits := by
  polytime

/-! ## Every hypothesis at once -/

example : IsPolyRealizableWithSilentOn multiTapePolyTime.{0}
    (⟨encPair encUnary encBits, encBits, interface.pos, interface.idx⟩ :
      Boundary multiTapePolyTime.{0} (oneCall.toPFunctor + PFunctor.y) (ℕ × List Bool)
        (List Bool))
    shorter Set.univ fun p => callLoop.den (counterEnv p.1 p.2) :=
  Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le multiTapePolyTime.{0} leafRepr interface
    isNatRep_encUnary
    (fun _ _ value => ComputableInPolyTime.const value)
    (fun _ _ => Lens.isAdmissible_id_multiTapePolyTime _ (computableInPolyTime_fst_silent hfst))
    (fun _ => ((ComputableInPolyTime.sumInl _ encUnit).comp
      (ComputableInPolyTime.of_eq (f := callEquiv.symm) fun _ => rfl)).of_enc_eq fun _ => rfl)
    (fun _ => ⟨answer, answer_polyTime, fun _ _ => rfl⟩)
    lengthPrice lengthCharge shorter (.inl le_rfl)
    (fun _ => ⟨0, fun x d hd =>
      show ((d.length : ℕ) : ℕ∞) ≤ (x.length : ℕ∞) + ((0 : ℕ) : ℕ∞) by
        simpa [shorter] using hd⟩)
    callLoop callLoop_firstOrder
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => reverse_polyTime) p)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => ⟨0, fun x =>
      show ((x.reverse.length : ℕ) : ℕ∞) ≤ (x.length : ℕ∞) + ((0 : ℕ) : ℕ∞) by simp⟩) p)
    isPolyBounded_bound costUnder_eval_callLoop_le

/-! ## Strict PPT after handling -/

/-- A call is answered with its argument or the empty word, by a fair coin. -/
noncomputable def coinAnswer : Handler ProbComp oneCall.toPFunctor where
  toFun x := (fun bit : Bool => if bit then x.2 else []) <$> ProbComp.uniform Bool

theorem coinAnswer_isPPTOn (e : oneCall.E) :
    IsPPTOn encBits encBits fun x => coinAnswer ⟨e, x⟩ := by
  have hselect : ComputableInPolyTime (fun pair : List Bool × Bool => if pair.2 then pair.1 else [])
      (encPair encBits encBool) encBits := by
    polytime
  exact (isPPTOn_uniform_bool encBits).map_with
    (f := fun (x : List Bool) (bit : Bool) => if bit then x else []) hselect

/-- Reversal, priced by the length of its argument, covers the length of its result. -/
theorem hreverse : ∀ {a b : FOTy words.G} (p : words.Prim a b), ∃ c : ℕ, ∀ x : a.den words.den,
    ((encData (B := words) (fun _ => encBits) b (words.apply p x)).length : ℕ∞) ≤
      lengthPrice.prim p x + c :=
  fun p => Ground.BasePrim.elim (fun _ _ _ => ⟨0, fun x =>
    show ((x.reverse.length : ℕ) : ℕ∞) ≤ (x.length : ℕ∞) + ((0 : ℕ) : ℕ∞) by simp⟩) p

/-- Every answer the coin can give is no longer than the argument of its call. -/
theorem shorter_of_mem_support (x : oneCall.toPFunctor.A) (d : List Bool)
    (hd : d ∈ (ProbComp.eval (coinAnswer x)).support) : shorter x d := by
  change d ∈ (ProbComp.eval ((fun bit : Bool => if bit then x.2 else []) <$>
    ProbComp.uniform Bool)).support at hd
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hd
  obtain ⟨bit, -, rfl⟩ := hd
  cases bit <;> simp [shorter]

/-- Over the answers the coin can give, `n` rounds from `x` cost at most `n * (1 + 2 * |x|)`, as
over the answers no longer than the argument. -/
theorem costUnder_handled_le (p : ℕ × List Bool) :
    FreeM.costUnder (Sum.elim lengthCharge id)
        (allowsLeft fun x y => y ∈ (ProbComp.eval (coinAnswer x)).support)
        (callLoop.eval lengthPrice (counterEnv p.1 p.2)) ≤
      ((p.1 * (1 + 2 * p.2.length) : ℕ) : ℕ∞) := by
  refine le_trans (FreeM.costUnder_mono_allows ?_ _) (costUnder_eval_callLoop_le p)
  rintro (x | w) d hd
  · exact shorter_of_mem_support x d hd
  · trivial

example : IsPPTOn (encPair encUnary encBits) encBits
    fun p : ℕ × List Bool => (callLoop.den (counterEnv p.1 p.2)).liftM coinAnswer :=
  isPPTOn_den_of_costUnder_le (B := words) (E := oneCall) (fun _ => encBits) isNatRep_encUnary
    coinAnswer callLoop callLoop_firstOrder (fun e _ => coinAnswer_isPPTOn e)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => reverse_polyTime) p) lengthPrice lengthCharge
    (.inl le_rfl) (fun p _ => hreverse p)
    (fun e _ => ⟨0, fun x d hd =>
      show ((d.length : ℕ) : ℕ∞) ≤ (x.length : ℕ∞) + ((0 : ℕ) : ℕ∞) by
        simpa [shorter] using shorter_of_mem_support ⟨e, x⟩ d hd⟩)
    (let ⟨c, d, h⟩ := isPolyBounded_bound; PolyBounded.of_forall_le c d h) costUnder_handled_le

/-! ## A state that grows -/

/-- Appending `true`. -/
abbrev snoc (s : List Bool) : List Bool := s ++ [true]

/-- After `i` rounds the state is `i` symbols longer. -/
theorem length_iterate_snoc (i : ℕ) (x : List Bool) : (snoc^[i] x).length = x.length + i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', List.length_append, ih]; rfl

/-- Appending, priced by the length of its result: `n` rounds from `x` cost at most
`n * (2 + |x| + n)`. -/
theorem costUnder_eval_snocLoop_le
    {allows : (x : (noCalls (Examples.words snoc)).toPFunctor.A) →
      (noCalls (Examples.words snoc)).toPFunctor.B x → Prop} (p : ℕ × List Bool) :
    FreeM.costUnder (Sum.elim (fun _ => 0) id) (allowsLeft allows)
      ((Examples.loop snoc).eval (Examples.priceOf snoc (fun s => ((s.length + 1 : ℕ) : ℕ∞)) 1)
        (counterEnv p.1 p.2)) ≤ ((p.1 * (2 + p.2.length + p.1) : ℕ) : ℕ∞) := by
  rw [Examples.costUnder_eval_loop]
  calc ∑ i ∈ Finset.range p.1, (1 + (((snoc^[i] p.2).length + 1 : ℕ) : ℕ∞))
      ≤ ∑ _i ∈ Finset.range p.1, ((2 + p.2.length + p.1 : ℕ) : ℕ∞) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [length_iterate_snoc, Finset.mem_range] at *
        exact_mod_cast (show 1 + (p.2.length + i + 1) ≤ 2 + p.2.length + p.1 by omega)
    _ = ((p.1 * (2 + p.2.length + p.1) : ℕ) : ℕ∞) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

example : IsPPTOn (encPair encUnary encBits) encBits
    fun p : ℕ × List Bool =>
      ((Examples.loop snoc).den (counterEnv p.1 p.2)).liftM (noHandler (Examples.words snoc)) :=
  isPPTOn_den_of_costUnder_le (fun _ => encBits) isNatRep_encUnary
    (noHandler (Examples.words snoc)) (Examples.loop snoc) (loop_firstOrder _) (fun e => e.elim)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ =>
      show ComputableInPolyTime (fun s : List Bool => s ++ [true]) encBits encBits by polytime) p)
    (Examples.priceOf snoc (fun s => ((s.length + 1 : ℕ) : ℕ∞)) 1) (fun _ => 0) (.inl le_rfl)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => ⟨0, fun x =>
      show (((x ++ [true]).length : ℕ) : ℕ∞) ≤ ((x.length + 1 : ℕ) : ℕ∞) + ((0 : ℕ) : ℕ∞) by
        simp⟩) p)
    (fun e => e.elim)
    (PolyBounded.of_forall_le 1 2 fun p => by
      rw [length_encPair]
      simp only [encUnary_apply, List.length_replicate, encBits_apply]
      nlinarith)
    costUnder_eval_snocLoop_le

/-! ## Binary counters -/

/-- `reverse x`, which does not read the counter. -/
def revTerm : Tm oneCall [.nat, .base ()] (.base ()) :=
  Tm.prim (B := words) (a := .base ()) (b := .base ()) () (Tm.var (.succ .zero))

theorem revTerm_firstOrder : revTerm.FirstOrder :=
  .prim _ (.var _)

/-- Reversal costs the length of the word, along any answers of the calls, of which it makes none.
-/
theorem costUnder_eval_revTerm
    {allows : (x : oneCall.toPFunctor.A) → oneCall.toPFunctor.B x → Prop} (p : ℕ × List Bool) :
    FreeM.costUnder (Sum.elim lengthCharge id) (allowsLeft allows)
      (revTerm.eval lengthPrice (counterEnv p.1 p.2)) = (p.2.length : ℕ∞) := by
  rw [revTerm, Tm.eval_prim, Tm.eval_var, pure_bind, costUnder_tick_bind,
    FreeM.costUnder_pure, add_zero]
  rfl

example : IsPPTOn (encPair encNat encBits) encBits
    fun p : ℕ × List Bool => (revTerm.den (counterEnv p.1 p.2)).liftM coinAnswer :=
  isPPTOn_den_of_costUnder_le (B := words) (E := oneCall) (fun _ => encBits) isNatRep_encNat
    coinAnswer revTerm revTerm_firstOrder (fun e _ => coinAnswer_isPPTOn e)
    (fun p _ => Ground.BasePrim.elim (fun _ _ _ => reverse_polyTime) p) lengthPrice lengthCharge
    (.inl le_rfl) (fun p _ => hreverse p)
    (fun e _ => ⟨0, fun x d hd =>
      show ((d.length : ℕ) : ℕ∞) ≤ (x.length : ℕ∞) + ((0 : ℕ) : ℕ∞) by
        simpa [shorter] using shorter_of_mem_support ⟨e, x⟩ d hd⟩)
    (bound := fun p => p.2.length) (PolyBounded.self.mono fun p => by simp)
    fun p => (costUnder_eval_revTerm p).le

end PolyFunFrontierTest.CostDCompile
