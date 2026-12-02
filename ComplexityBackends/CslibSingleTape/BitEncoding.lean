/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ComplexityBackends.CslibSingleTape.BasicMachines
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log

/-!
# Pinned Fixed-Width Bit Encodings and Uniform Machine Families

This file defines bit-string representations for polynomial-time statements over the cslib
backend and defines families of polynomial-time machine witnesses with uniform bounds. All
representations are indexed by a size parameter `n`. A `StrEncFam` is a family of injective
variable-width encodings with a polynomial length bound, the representation freedom left to a
machine's internal state. A `BitEncFam` is its fixed-width refinement, the pinned *boundary*
representation for inputs, outputs and interaction interfaces. An `EncPolyTimeFam` is the
reusable unit "this function family is computed by polynomial machines relative to these
encodings". Base machines produce these families, the closure combinators compose them, and a
client supplies one certificate for each function family it implements.

## Main definitions

- `ComplexityBackends.CslibSingleTape.StrEncFam`: a family of injective raw `List Bool`
  encodings with a polynomial length bound.
- `ComplexityBackends.CslibSingleTape.BitEncFam`: a family of encodings where every value at
  parameter `n` has exactly `wid n` bits, with `wid` polynomially bounded.
- `ComplexityBackends.CslibSingleTape.BitEncFam.const`,
  `ComplexityBackends.CslibSingleTape.BitEncFam.unit`,
  `ComplexityBackends.CslibSingleTape.BitEncFam.bool`,
  `ComplexityBackends.CslibSingleTape.BitEncFam.fin`: the fixed-width binary index of a finite
  type or of a `Fin (k n + 1)` family.
- `ComplexityBackends.CslibSingleTape.BitEncFam.bitVec`,
  `ComplexityBackends.CslibSingleTape.BitEncFam.bitVecX`: raw bits.
- `ComplexityBackends.CslibSingleTape.BitEncFam.pair`: append of two fixed-width encodings.
  The widths are fixed. No tags or alphabets are needed.
- `ComplexityBackends.CslibSingleTape.BitEncFam.option`: a tag bit followed by the fixed-width
  payload for `some`, or by an equal-width block of zeros for `none`.
- `ComplexityBackends.CslibSingleTape.BitEncFam.pad`: encode the sole `PUnit` value as a block
  of zeros of the specified width.
- `ComplexityBackends.CslibSingleTape.StrEncFam.pairVar`,
  `ComplexityBackends.CslibSingleTape.BitEncFam.pairFix`: append of a variable-width and a
  fixed-width encoding, in either order. The fixed-width part determines the split point.
- `ComplexityBackends.CslibSingleTape.StrEncFam.option`,
  `ComplexityBackends.CslibSingleTape.StrEncFam.sum`: tag-bit encodings of optional values and
  sums.
- `ComplexityBackends.CslibSingleTape.EncPolyTimeFam`: one `EncPolyTime` witness per parameter.
  One polynomial in the parameter plus the input length bounds time. A polynomial in the
  parameter alone bounds description size.
- `ComplexityBackends.CslibSingleTape.EncPolyTimeFam.comp`,
  `ComplexityBackends.CslibSingleTape.EncPolyTimeFam.id`,
  `ComplexityBackends.CslibSingleTape.EncPolyTimeFam.const`,
  `ComplexityBackends.CslibSingleTape.EncPolyTimeFam.ofFintype`: the closure combinators.

## Implementation notes

Encodings must be pinned. "Computable in polynomial time relative to *some* encoding" is
vacuous: an encoding `enc x := std x ++ block (f x)` caches any function `f` inside the
representation, and a machine witness for `f` can just read the cached value. Polynomial time is
only well-defined relative to a *fixed, trusted* representation. A syntactic framework fixes one
implicitly through the value representation of its programming language. A machine-grounded
framework must fix it explicitly, and this file provides that representation.

`BitEncFam` does not itself certify that an encoding is canonical. A call site must pin a
trusted constructor or an explicitly reviewed encoding. The polynomial width bound ensures that
every boundary value has `poly(n)` length. Machine-family bounds charge `n` separately, and
therefore do not require the input width to grow with `n`.

Everything here is raw `α → List Bool`, with no intermediate alphabet types and no one-hot
symbol relabeling. Encodings are binary from the start. Encoded lengths are therefore the
bit-lengths the polynomial bounds speak about.
-/

public section

universe u v w u' v'

open Cslib.Turing.SingleTapeTM

namespace ComplexityBackends.CslibSingleTape

/-! ## Fixed-width binary strings for natural numbers -/

/-- The `w` low bits of `m`, least significant first. -/
def natToBits (w m : ℕ) : List Bool := (List.range w).map m.testBit

/-- Characterize `natToBits` through the standard range-and-map construction. -/
theorem natToBits_eq_map_range (w m : ℕ) :
    natToBits w m = (List.range w).map m.testBit := by
  simp [natToBits]

@[simp] theorem length_natToBits (w m : ℕ) : (natToBits w m).length = w := by
  rw [natToBits_eq_map_range]
  simp

/-- Distinct numbers below `2 ^ w` have distinct `w`-bit strings. -/
theorem natToBits_inj {w m₁ m₂ : ℕ} (h₁ : m₁ < 2 ^ w) (h₂ : m₂ < 2 ^ w)
    (h : natToBits w m₁ = natToBits w m₂) : m₁ = m₂ := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases lt_or_ge i w with hi | hi
  · have := List.map_inj_left.mp (by simpa [natToBits] using h) i (List.mem_range.mpr hi)
    exact this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h₁ (Nat.pow_le_pow_right (by omega) hi)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h₂ (Nat.pow_le_pow_right (by omega) hi))]

/-! ## Variable-width bounded string encodings -/

/-- A size-parameter-indexed family of injective raw bit-string encodings with a
polynomial length bound: the representation freedom left to a machine's internal
state. Injectivity is the only semantic demand. The length bound keeps resource
accounting polynomial. -/
structure StrEncFam (α : ℕ → Type u) : Type u where
  /-- The raw bit-string encoding at each parameter. -/
  enc : (n : ℕ) → α n → List Bool
  /-- The encoding is injective at each parameter. -/
  enc_injective : ∀ n, Function.Injective (enc n)
  /-- Polynomial bound on encoded lengths (over *all* values, not only reachable ones). -/
  bound : Polynomial ℕ
  /-- All encodings respect the length bound. -/
  len_le : ∀ n x, (enc n x).length ≤ bound.eval n

/-! ## Pinned fixed-width boundary encodings -/

/-- A size-parameter-indexed family of **fixed-width** raw bit-string encodings.
At parameter `n` every value encodes to exactly `wid n` bits, and `wid` is bounded by a
polynomial in `n`. Every boundary value therefore has length polynomial in the size parameter.
Fixed widths make pairing literal append and let the split point of any concatenation be
recovered positionally, with no alphabets, tags, or self-delimiting machinery. Fixed width alone
does not rule out a malicious encoding that caches a function value. Sound statements therefore
pin a trusted encoding rather than existentially selecting one. -/
structure BitEncFam (α : ℕ → Type u) : Type u where
  /-- The exact encoded width at each parameter. -/
  wid : ℕ → ℕ
  /-- Polynomial bound on the widths, as a function of the size parameter `n`. -/
  widBound : Polynomial ℕ
  /-- The widths respect the bound. -/
  wid_le : ∀ n, wid n ≤ widBound.eval n
  /-- The raw bit-string encoding at each parameter. -/
  enc : (n : ℕ) → α n → List Bool
  /-- Every encoding has exactly the fixed width. -/
  len_eq : ∀ n x, (enc n x).length = wid n
  /-- The encoding is injective at each parameter. -/
  enc_injective : ∀ n, Function.Injective (enc n)

namespace BitEncFam

variable {α : ℕ → Type u} {β : ℕ → Type v}

/-- Forget the fixed width, keeping the polynomial length bound. -/
def toStrEncFam (e : BitEncFam α) : StrEncFam α where
  enc := e.enc
  enc_injective := e.enc_injective
  bound := e.widBound
  len_le n x := (e.len_eq n x).le.trans (e.wid_le n)

@[simp] theorem toStrEncFam_enc (e : BitEncFam α) : e.toStrEncFam.enc = e.enc := by
  simp [toStrEncFam]

@[simp] theorem toStrEncFam_bound (e : BitEncFam α) : e.toStrEncFam.bound = e.widBound := by
  simp [toStrEncFam]

/-- The canonical encoding of a constant finite type: the fixed-width binary encoding
of the enumeration index, width `⌈log₂ card γ⌉`. `Unit` gets width `0`, `Bool` width
`1`, `Fin k` width `⌈log₂ k⌉`. -/
noncomputable def const (γ : Type u) [Fintype γ] : BitEncFam (fun _ => γ) where
  wid _ := Nat.clog 2 (Fintype.card γ)
  widBound := .C (Nat.clog 2 (Fintype.card γ))
  wid_le _ := by simp
  enc _ x := natToBits (Nat.clog 2 (Fintype.card γ)) (Fintype.equivFin γ x)
  len_eq _ _ := length_natToBits _ _
  enc_injective n x y h := by
    have hlt : ∀ z : γ, ((Fintype.equivFin γ) z : ℕ) < 2 ^ Nat.clog 2 (Fintype.card γ) :=
      fun z => lt_of_lt_of_le (Fintype.equivFin γ z).isLt (Nat.le_pow_clog one_lt_two _)
    exact (Fintype.equivFin γ).injective (Fin.val_injective (natToBits_inj (hlt x) (hlt y) h))

/-- The canonical `Unit` boundary: width `0`. -/
noncomputable abbrev unit : BitEncFam (fun _ => PUnit.{u + 1}) := const PUnit

/-- The canonical `Bool` boundary: width `1`. -/
noncomputable abbrev bool : BitEncFam (fun _ => Bool) := const Bool

/-- The canonical encoding of a `Fin (k n + 1)` family (for example a round counter): the
binary index in exactly `k n` bits, using `i ≤ k n < 2 ^ (k n)`. -/
noncomputable def fin (k : ℕ → ℕ) (p : Polynomial ℕ) (hk : ∀ n, k n ≤ p.eval n) :
    BitEncFam (fun n => Fin (k n + 1)) where
  wid := k
  widBound := p
  wid_le := hk
  enc n i := natToBits (k n) i
  len_eq n i := length_natToBits _ _
  enc_injective n i j h := by
    have hlt : ∀ m : Fin (k n + 1), (m : ℕ) < 2 ^ k n :=
      fun m => lt_of_lt_of_le m.isLt (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    exact Fin.val_injective (natToBits_inj (hlt i) (hlt j) h)

/-- The canonical encoding of a bitvector family: the raw bits, least significant
first, width exactly `w n`. The width is linear in the number of bits, where a unary
enumeration would be exponential. -/
noncomputable def bitVec (w : ℕ → ℕ) (p : Polynomial ℕ) (hw : ∀ n, w n ≤ p.eval n) :
    BitEncFam (fun n => BitVec (w n)) where
  wid := w
  widBound := p
  wid_le := hw
  enc n v := (List.range (w n)).map v.getLsbD
  len_eq n v := by simp
  enc_injective n v₁ v₂ h := by
    refine BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => ?_
    exact List.map_inj_left.mp h i (List.mem_range.mpr hi)

/-- The canonical `BitVec n` boundary. -/
noncomputable def bitVecX : BitEncFam (fun n => BitVec n) :=
  bitVec id .X fun n => (Polynomial.eval_X (x := n)).ge

/-- Pair two fixed-width boundaries by literal append: the widths are fixed, so the
split point is positional and no separator is needed. Widths add. -/
noncomputable def pair (e₁ : BitEncFam α) (e₂ : BitEncFam β) : BitEncFam (fun n => α n × β n) where
  wid n := e₁.wid n + e₂.wid n
  widBound := e₁.widBound + e₂.widBound
  wid_le n := by
    have := e₁.wid_le n; have := e₂.wid_le n
    simp only [Polynomial.eval_add]; omega
  enc n p := e₁.enc n p.1 ++ e₂.enc n p.2
  len_eq n p := by rw [List.length_append, e₁.len_eq, e₂.len_eq]
  enc_injective n p q h := by
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [e₁.len_eq, e₁.len_eq])
    exact Prod.ext (e₁.enc_injective n h₁) (e₂.enc_injective n h₂)

/-- The canonical optional boundary: one tag bit, then the payload (zero-padded for
`none`), width `1 + wid`. This is the shape of a machine's optional readout. -/
noncomputable def option (e : BitEncFam α) : BitEncFam (fun n => Option (α n)) where
  wid n := e.wid n + 1
  widBound := e.widBound + .C 1
  wid_le n := by have := e.wid_le n; simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
  enc n
    | Option.none => false :: List.replicate (e.wid n) false
    | Option.some x => true :: e.enc n x
  len_eq n x := by cases x <;> simp [e.len_eq]
  enc_injective n x y h := by
    cases x <;> cases y <;> simp only [List.cons.injEq] at h
    · rfl
    · exact absurd h.1 (by simp)
    · exact absurd h.1 (by simp)
    · exact congrArg _ (e.enc_injective n h.2)

end BitEncFam

/-! ## Variable-left, fixed-right pairing -/

namespace StrEncFam

variable {σ : ℕ → Type u} {β : ℕ → Type v}

/-- Pair a variable-width encoding with a fixed-width one by append: injective because
the fixed-width right component determines the split point from the right. This is the
input shape of a machine's state/answer update. -/
noncomputable def pairVar (s : StrEncFam σ) (e : BitEncFam β) :
    StrEncFam (fun n => σ n × β n) where
  enc n p := s.enc n p.1 ++ e.enc n p.2
  enc_injective n p q h := by
    obtain ⟨h₁, h₂⟩ := List.append_inj' h (by rw [e.len_eq, e.len_eq])
    exact Prod.ext (s.enc_injective n h₁) (e.enc_injective n h₂)
  bound := s.bound + e.widBound
  len_le n p := by
    rw [List.length_append, e.len_eq]
    have := s.len_le n p.1; have := e.wid_le n
    simp only [Polynomial.eval_add]; omega

@[simp] theorem pairVar_enc (s : StrEncFam σ) (e : BitEncFam β) (n : ℕ) (p : σ n × β n) :
    (s.pairVar e).enc n p = s.enc n p.1 ++ e.enc n p.2 := by
  simp [pairVar]

/-- Optional values for a variable-width encoding: `false` represents `none`,
while `true :: payload` represents `some payload`. -/
noncomputable def option (s : StrEncFam σ) : StrEncFam (fun n => Option (σ n)) where
  enc n
    | none => [false]
    | some value => true :: s.enc n value
  enc_injective n left right equality := by
    cases left <;> cases right <;> simp only [List.cons.injEq] at equality
    · rfl
    · exact absurd equality.1 (by simp)
    · exact absurd equality.1 (by simp)
    · exact congrArg some (s.enc_injective n equality.2)
  bound := s.bound + .C 1
  len_le n value := by
    cases value with
    | none => simp
    | some value =>
        have := s.len_le n value
        simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_C]
        omega

@[simp] theorem option_enc_none (s : StrEncFam σ) (n : ℕ) :
    s.option.enc n none = [false] := by
  simp [option]

@[simp] theorem option_enc_some (s : StrEncFam σ) (n : ℕ) (value : σ n) :
    s.option.enc n (some value) = true :: s.enc n value := by
  simp [option]

/-- Tag-bit sum of raw string encodings: `false ::` the left payload, `true ::` the
right payload. The state shape of a two-phase (`⊕`-state) machine. -/
noncomputable def sum {τ : ℕ → Type v} (s₁ : StrEncFam σ) (s₂ : StrEncFam τ) :
    StrEncFam (fun n => σ n ⊕ τ n) where
  enc n := Sum.elim (fun x => false :: s₁.enc n x) (fun y => true :: s₂.enc n y)
  enc_injective n x y h := by
    cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr, List.cons.injEq] at h
    · exact congrArg Sum.inl (s₁.enc_injective n h.2)
    · exact absurd h.1 (by simp)
    · exact absurd h.1 (by simp)
    · exact congrArg Sum.inr (s₂.enc_injective n h.2)
  bound := s₁.bound + s₂.bound + .C 1
  len_le n x := by
    cases x with
    | inl x =>
      have := s₁.len_le n x
      simp only [Sum.elim_inl, List.length_cons, Polynomial.eval_add, Polynomial.eval_C]
      omega
    | inr y =>
      have := s₂.len_le n y
      simp only [Sum.elim_inr, List.length_cons, Polynomial.eval_add, Polynomial.eval_C]
      omega

@[simp] theorem sum_enc_inl {τ : ℕ → Type v} (s₁ : StrEncFam σ) (s₂ : StrEncFam τ)
    (n : ℕ) (x : σ n) : (s₁.sum s₂).enc n (Sum.inl x) = false :: s₁.enc n x := by
  simp [sum]

@[simp] theorem sum_enc_inr {τ : ℕ → Type v} (s₁ : StrEncFam σ) (s₂ : StrEncFam τ)
    (n : ℕ) (y : τ n) : (s₁.sum s₂).enc n (Sum.inr y) = true :: s₂.enc n y := by
  simp [sum]

end StrEncFam

namespace BitEncFam

variable {γ : ℕ → Type u} {σ : ℕ → Type v}

/-- Pair a fixed-width encoding on the left with a variable-width one on the right by
append, the mirror of `StrEncFam.pairVar`. Injective because the fixed-width left
component determines the split point from the left. This is the state shape of a
machine carrying a fixed-width value alongside a running machine's state. -/
noncomputable def pairFix (e : BitEncFam γ) (s : StrEncFam σ) :
    StrEncFam (fun n => γ n × σ n) where
  enc n p := e.enc n p.1 ++ s.enc n p.2
  enc_injective n p q h := by
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [e.len_eq, e.len_eq])
    exact Prod.ext (e.enc_injective n h₁) (s.enc_injective n h₂)
  bound := e.widBound + s.bound
  len_le n p := by
    rw [List.length_append, e.len_eq]
    have := s.len_le n p.2; have := e.wid_le n
    simp only [Polynomial.eval_add]; omega

@[simp] theorem pairFix_enc (e : BitEncFam γ) (s : StrEncFam σ) (n : ℕ) (p : γ n × σ n) :
    (e.pairFix s).enc n p = e.enc n p.1 ++ s.enc n p.2 := by
  simp [pairFix]

/-- The all-zero padding block of a prescribed fixed width: a `PUnit` boundary whose
encoding is `wid n` zero bits, the `none`-payload shape of `BitEncFam.option`. -/
noncomputable def pad (w : ℕ → ℕ) (p : Polynomial ℕ)
    (hw : ∀ n, w n ≤ p.eval n) :
    BitEncFam (fun _ => PUnit.{u + 1}) where
  wid := w
  widBound := p
  wid_le := hw
  enc n _ := List.replicate (w n) false
  len_eq n _ := List.length_replicate
  enc_injective _ x y _ := by cases x; cases y; rfl

@[simp] theorem pad_enc (w : ℕ → ℕ) (p : Polynomial ℕ) (hw : ∀ n, w n ≤ p.eval n)
    (n : ℕ) (x : PUnit) : (pad w p hw).enc n x = List.replicate (w n) false := by
  simp [pad]

end BitEncFam

/-! ## Uniform polynomial-time machine families -/

/-- A family of encoded polynomial-time machine witnesses with **uniform** polynomial
bounds: one machine per size parameter computing `f n` relative to the given
string encodings, a single polynomial bounding all running times (in `n` plus the
input length), and a single polynomial bounding all description sizes (the advice
bound). Without the advice bound, per-parameter table machines could hide unbounded advice in
their states. This is a reusable unit of encoded machine computability: base machines produce
certificates, and combinators compose them without fixing a particular client interface.

Like `EncPolyTime`, the structure imposes nothing on the encodings themselves; its
certifying power comes from the call site pinning the injective families
(`BitEncFam`, `StrEncFam`). -/
structure EncPolyTimeFam {α : ℕ → Type u} {β : ℕ → Type v}
    (ea : (n : ℕ) → α n → List Bool) (eb : (n : ℕ) → β n → List Bool)
    (f : (n : ℕ) → α n → β n) : Type (max (u + 1) (v + 1)) where
  /-- The machine witness at each parameter. -/
  wit : (n : ℕ) → EncPolyTime (ea n) (eb n) (f n)
  /-- Uniform polynomial bound on running times, in `n` plus the input length. -/
  time : Polynomial ℕ
  /-- Every witness runs within the uniform time bound. -/
  time_le : ∀ n k, ((wit n).time).eval k ≤ time.eval (n + k)
  /-- Uniform polynomial bound on description sizes: the advice bound. -/
  size : Polynomial ℕ
  /-- Every witness's machine description is within the advice bound. -/
  size_le : ∀ n, (wit n).size ≤ size.eval n

namespace EncPolyTimeFam

variable {α : ℕ → Type u} {β : ℕ → Type v} {γ : ℕ → Type w}
  {ea : (n : ℕ) → α n → List Bool} {eb : (n : ℕ) → β n → List Bool}
  {ec : (n : ℕ) → γ n → List Bool}

/-- Transport a witness family along string-equal encodings on both sides: the machines,
time polynomial, and advice bound are untouched (`EncPolyTime.recode` per parameter).
Use it for pure re-bracketings of encoded data: `cons`/append associativity and
pair/sum reshuffles cost no machine content. -/
def recode {α' : ℕ → Type u'} {β' : ℕ → Type v'} {ea' : (n : ℕ) → α' n → List Bool}
    {eb' : (n : ℕ) → β' n → List Bool} {f : (n : ℕ) → α n → β n}
    (h : EncPolyTimeFam ea eb f) (φ : (n : ℕ) → α' n → α n) (g : (n : ℕ) → α' n → β' n)
    (hin : ∀ n x, ea' n x = ea n (φ n x))
    (hout : ∀ n x, eb' n (g n x) = eb n (f n (φ n x))) :
    EncPolyTimeFam ea' eb' g where
  wit n := (h.wit n).recode (φ n) (g n) (hin n) (hout n)
  time := h.time
  time_le n k := by simpa only [EncPolyTime.time_recode] using h.time_le n k
  size := h.size
  size_le n := by simpa only [EncPolyTime.size_recode] using h.size_le n

/-- The identity family: one state, unit time. -/
noncomputable def id (ea : (n : ℕ) → α n → List Bool) :
    EncPolyTimeFam ea ea (fun _ => _root_.id) where
  wit n := .id (ea n)
  time := .C 1
  time_le n k := by
    simp only [EncPolyTime.time_id, Polynomial.eval_C]
    exact le_rfl
  size := .C 1
  size_le n := by simp

/-- Transport a family along pointwise-equal functions. -/
def copy {f : (n : ℕ) → α n → β n} (h : EncPolyTimeFam ea eb f)
    (f' : (n : ℕ) → α n → β n) (hf : ∀ n x, f n x = f' n x) :
    EncPolyTimeFam ea eb f' where
  wit n := (h.wit n).copy (f' n) (hf n)
  time := h.time
  time_le n k := by simpa only [EncPolyTime.time_copy] using h.time_le n k
  size := h.size
  size_le n := by simpa using h.size_le n

/-- Composition of uniform families. The witnesses compose by `EncPolyTime.comp`, the
uniform time bound composes through the output-length envelope, and description
sizes add.

The composed time bound substitutes one polynomial into another. A fixed number of
compositions gives a polynomial bound, while degrees may grow multiplicatively with the
number of compositions. To bound a polynomial-length run, add the time of each step after
bounding the lengths of its inputs. -/
noncomputable def comp {f : (n : ℕ) → α n → β n} {g : (n : ℕ) → β n → γ n}
    (h : EncPolyTimeFam ea eb f) (h' : EncPolyTimeFam eb ec g) :
    EncPolyTimeFam ea ec (fun n => g n ∘ f n) where
  wit n := (h.wit n).comp (h'.wit n)
  time := h.time + h'.time.comp (.C 1 + .X + h.time)
  time_le n k := by
    rw [EncPolyTime.comp_time_eval]
    have h1 : ((h.wit n).time).eval k ≤ h.time.eval (n + k) := h.time_le n k
    have h2 : ((h'.wit n).time).eval (1 + k + ((h.wit n).time).eval k) ≤
        h'.time.eval (n + (1 + k + ((h.wit n).time).eval k)) := h'.time_le n _
    have h3 : h'.time.eval (n + (1 + k + ((h.wit n).time).eval k)) ≤
        h'.time.eval (1 + (n + k) + h.time.eval (n + k)) :=
      Polynomial.eval_mono _ (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X,
      Polynomial.eval_C]
    omega
  size := h.size + h'.size
  size_le n := by
    rw [EncPolyTime.size_comp]
    have := h.size_le n; have := h'.size_le n
    simp only [Polynomial.eval_add]; omega

/-- The constant family, from a length bound on the encoded constants: the machine
erases its input and writes the constant. -/
noncomputable def const (ea : (n : ℕ) → α n → List Bool)
    {eb : (n : ℕ) → β n → List Bool}
    (c : (n : ℕ) → β n) (B : Polynomial ℕ) (hB : ∀ n, (eb n (c n)).length ≤ B.eval n) :
    EncPolyTimeFam ea eb (fun n _ => c n) where
  wit n := .const (ea n) (eb n) (c n)
  time := .X + B + .C 2
  time_le n k := by
    have hlen := hB n
    have hmono : B.eval n ≤ B.eval (n + k) := Polynomial.eval_mono _ (Nat.le_add_right n k)
    rw [EncPolyTime.time_const]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  size := B + .C 2
  size_le n := by
    refine (EncPolyTime.size_const_le _ _ _).trans ?_
    have := hB n
    simp only [Polynomial.eval_add, Polynomial.eval_C]; omega

/-- Build lookup-table witnesses for a function family on finite domains with injective input
encodings. Polynomial bounds on domain cardinality and on encoded input and output lengths give
the uniform time and description bounds. -/
noncomputable def ofFintype [∀ n, Fintype (α n)] {ea : (n : ℕ) → α n → List Bool}
    (hea : ∀ n, Function.Injective (ea n)) {eb : (n : ℕ) → β n → List Bool}
    (f : (n : ℕ) → α n → β n)
    (cardIn : Polynomial ℕ) (hcard : ∀ n, Fintype.card (α n) ≤ cardIn.eval n)
    (lenIn : Polynomial ℕ) (hlenIn : ∀ n x, (ea n x).length ≤ lenIn.eval n)
    (lenOut : Polynomial ℕ) (hlenOut : ∀ n x, (eb n (f n x)).length ≤ lenOut.eval n) :
    EncPolyTimeFam ea eb f where
  wit n := .ofFintype (ea n) (hea n) (eb n) (f n)
  time := .X + lenOut + .C 1
  time_le n k := by
    refine (EncPolyTime.time_ofFintype_eval_le (hea n) (hlenOut n) k).trans ?_
    have : lenOut.eval n ≤ lenOut.eval (n + k) := Polynomial.eval_mono _ (Nat.le_add_right n k)
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
  size := cardIn * (lenIn + .C 1 + lenOut) + .C 1
  size_le n := by
    refine (EncPolyTime.size_ofFintype_le_of_bounds (hea n) (hcard n) (hlenIn n)
      (hlenOut n)).trans ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    exact le_rfl

end EncPolyTimeFam

end ComplexityBackends.CslibSingleTape
