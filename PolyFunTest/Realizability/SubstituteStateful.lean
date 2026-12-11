/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.CacheMeter
public import PolyFun.Realizability.Substitute.Stateful
public import PolyFunTest.Realizability.Substitute

/-!
# Stateful substitution checks

On the fixture `polySize` of `PolyFunTest/Realizability/PolyRunClosure.lean`, over its interface
whose positions and answers are natural numbers, the stateful handler `slotCache` keeps one
answered call. At a request it has recorded, it returns the recorded answer without a call. At any
other request it forwards the request once and records the answer in place of the old one. It
makes zero or one call, so it is not a `StatefulLens`. Under the answers `allows`, at most the
position, a slot that satisfies `slotInv` holds an allowed answer, so the answers of `slotCache`
from such slots are allowed. A slot has as size the sum of its entries, so each answer grows the
slot by at most twice the request.

With these, `IsPolyRealizableOn.substituteStateful` substitutes `slotCache` into the call `n` that
returns `n` plus its answer, from a slot that already records `n`. These checks fail if the rule
gains a hypothesis that this class cannot meet together with the others, or if it stops accepting
a handler that answers some requests without a call. Over the interface beside the silent one,
`IsPolyRealizableWithSilentOn.substituteStateful` gives the program run through `slotCache` itself,
without the call after each answer. The same rule substitutes the library's
memoizing handler `Handler.cache` from the empty cache, with the sum of the entries plus one per
entry as the size of a cache. At this class every function with polynomially bounded sizes is
admissible, so the lookup in the cache is one step.

The handler `doubling` doubles its state at each request. Each step is polynomial in the state
before, but no growth function makes it grow additively. That check fails if
`Handler.Stateful.GrowsAdditively` is weakened to a polynomial bound on the next state in terms of
the state before, which does not iterate to a polynomial space bound.

The state check reaches the bound of `Handler.Stateful.leavesSatisfyUnder_run_of_callsIn` exactly:
from an empty slot, the call `n` answered by `n`, with the call `0` after it, ends in a slot of size
`2 * n`, one call times the growth `2 * n`. It fails if the bound grows a term, or if it stops
carrying from the answers of `slotCache` to those of `slotCache.thenTick 0`.
-/

@[expose] public section

namespace PFunctor.SubstituteStatefulTest

open DynSystem DynSystem.DynComputation StepClass PolyRunClosureTest PolyRunLoopTest
  DerivationTest SubstituteTest

/-! ## A one-slot cache -/

/-- A linear bound in the shape of `IsPolyBounded`. -/
theorem le_mul_succ_pow_one {c n m : ℕ} (h : n ≤ c * (m + 1)) : n ≤ c * (m + 1) ^ 1 := by
  rwa [pow_one]

/-- The recorded answer to the request `n`, if the slot records `n`. -/
def slotLookup (n : ℕ) : Option (ℕ × ℕ) → Option ℕ
  | some (a, b) => if a = n then some b else none
  | none => none

/-- Keep one answered call: answer a recorded request from the slot, and forward any other request
once, recording its answer. -/
def slotCache : Handler.Stateful (FreeM counter) (Option (ℕ × ℕ)) counter where
  toFun n := StateT.mk fun slot =>
    match slotLookup n slot with
    | some b => pure (b, slot)
    | none => FreeM.lift (P := counter) n >>= fun b => pure (b, some (n, b))

/-- A slot holds an allowed answer. -/
def slotInv : Option (ℕ × ℕ) → Prop := fun slot => ∀ a b, slot = some (a, b) → b ≤ a

/-- A slot has as size the sum of its entries, and an empty slot size zero. -/
abbrev slotSize : polySize.Str (Option (ℕ × ℕ)) := fun slot => slot.elim 0 fun x => x.1 + x.2

/-- The recorded answer of a slot of `slotInv` is allowed. -/
theorem slotLookup_le {n b : ℕ} {slot : Option (ℕ × ℕ)} (hslot : slotInv slot)
    (h : slotLookup n slot = some b) : b ≤ n := by
  rcases slot with _ | ⟨a, b'⟩
  · cases h
  · simp only [slotLookup] at h
    split at h
    · cases h
      subst a
      exact hslot _ _ rfl
    · cases h

/-- The run of `slotCache` from a slot, by whether the slot records the request. -/
theorem run_slotCache (n : ℕ) (slot : Option (ℕ × ℕ)) :
    (slotCache n).run slot = match slotLookup n slot with
      | some b => pure (b, slot)
      | none => FreeM.lift (P := counter) n >>= fun b => pure (b, some (n, b)) := rfl

/-- From a slot of `slotInv`, every answer of `slotCache` is allowed and comes with a slot of
`slotInv` at most twice the request larger. -/
theorem slotCache_growsAdditively :
    slotCache.GrowsAdditively slotInv allows slotSize fun n => 2 * n := by
  refine (Handler.Stateful.growsAdditively_iff _ _ _ _ _).2 fun n slot hslot => ?_
  rw [run_slotCache]
  split
  · exact ⟨hslot, Nat.le_add_right _ _⟩
  · intro b hb
    refine ⟨fun a b' h => ?_, ?_⟩
    · cases h
      exact hb
    · change n + b ≤ slotSize slot + 2 * n
      exact ((Nat.add_le_add_left hb n).trans (two_mul n).ge).trans (Nat.le_add_left _ _)

/-- From a slot of `slotInv`, every answer of `slotCache` is at most the request. -/
theorem slotCache_le (n : ℕ) {slot : Option (ℕ × ℕ)} (hslot : slotInv slot) :
    ((slotCache n).run slot).LeavesSatisfyUnder allows fun result => result.1 ≤ n := by
  rw [run_slotCache]
  split
  · next b hb => exact slotLookup_le hslot hb
  · exact fun _ hb => hb

/-- Under `allows`, the answers of `slotCache` from slots of `slotInv` are at most the request. -/
theorem answersUnder_slotCache (n : counter.A) (b : counter.B n)
    (h : slotCache.answersUnder slotInv allows n b) : allows n b := by
  obtain ⟨slot, hslot, slot', hreach⟩ := (Handler.Stateful.answersUnder_iff _ _ _ _ _).1 h
  exact (FreeM.leavesSatisfyUnder_iff_forall_reachable _ _ _).1 (slotCache_le n hslot) _ hreach

/-- A slot that records the request `n` with the answer `b`. -/
theorem eq_of_slotLookup_eq_some {n b : ℕ} {slot : Option (ℕ × ℕ)}
    (h : slotLookup n slot = some b) : slot = some (n, b) := by
  rcases slot with _ | ⟨a, b'⟩
  · cases h
  · simp only [slotLookup] at h
    split at h
    · cases h
      subst a
      rfl
    · cases h

/-! ## The implementation family

The implementation family of `slotCache` branches on whether the slot records the request: it
returns the recorded answer index with the slot, or makes the call and records its answer. -/

/-- The recorded answer index with the slot, or the request with the slot. -/
def slotTest (x : ℕ × Option (ℕ × ℕ)) : (counter.Idx × Option (ℕ × ℕ)) ⊕ (ℕ × Option (ℕ × ℕ)) :=
  match slotLookup x.1 x.2 with
  | some b => Sum.inl (⟨x.1, b⟩, x.2)
  | none => Sum.inr x

/-- The test grows a size at most twofold: a recorded answer is part of the slot. -/
theorem hslotTest : polySize.Hom (HasProd.prod id slotSize)
    (HasSum.sum (HasProd.prod idxSize slotSize) (HasProd.prod id slotSize)) slotTest :=
  ⟨2, 1, fun x => le_mul_succ_pow_one (by
    change Sum.elim (HasProd.prod idxSize slotSize) (HasProd.prod id slotSize) (slotTest x) ≤
      2 * (x.1 + slotSize x.2 + 1)
    unfold slotTest
    split
    · next b hb =>
        rw [eq_of_slotLookup_eq_some hb]
        change (x.1 + b) + (x.1 + b) ≤ 2 * (x.1 + (x.1 + b) + 1)
        omega
    · change x.1 + slotSize x.2 ≤ 2 * (x.1 + slotSize x.2 + 1)
      omega)⟩

/-- The request of a request with a slot. -/
theorem hqueryFst : polySize.Hom (HasProd.prod id slotSize) id fun x : ℕ × Option (ℕ × ℕ) =>
    (x.1 : counter.A) :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (Nat.le_add_right x.1 (slotSize x.2))⟩

/-- The answer index of the call, with the slot that records it. -/
theorem hrecord : polySize.Hom (HasProd.prod (HasProd.prod id slotSize) idxSize)
    (HasProd.prod idxSize slotSize) fun z : (ℕ × Option (ℕ × ℕ)) × counter.Idx =>
      ((⟨z.1.1, z.2.2⟩ : counter.Idx), some (z.1.1, z.2.2)) :=
  ⟨2, 1, fun z => le_mul_succ_pow_one (by
    change (z.1.1 + z.2.2) + (z.1.1 + z.2.2) ≤
      2 * ((z.1.1 + slotSize z.1.2) + (z.2.1 + z.2.2) + 1)
    omega)⟩

/-- The implementation family of `slotCache`, which returns the answer index with the next slot,
has a polynomial run on every request paired with a slot of `slotInv`. -/
theorem himplSlot : IsPolyRealizableOn polySize (bd.statefulImplementation slotSize bd.pos bd.idx)
    allows {x | x.1 ∈ Set.univ ∧ slotInv x.2} fun x =>
      (fun y => ((⟨x.1, y.1⟩ : counter.Idx), y.2)) <$> (slotCache x.1).run x.2 :=
  (((isPolyRealizableOn_ofFn (bd := bdOf (HasProd.prod idxSize slotSize)
      (HasProd.prod idxSize slotSize)) (s := Set.univ) (allows := allows) (f := id)
      (polySize.id_mem _)).branch
    (isPolyRealizableOn_call (bd := bdOf (HasProd.prod id slotSize)
        (HasProd.prod idxSize slotSize)) (s := Set.univ) hqueryFst hrecord (htagOf _ _)
      ⟨fun x => 4 * (x.1 + slotSize x.2), ⟨4, 1, fun x => le_mul_succ_pow_one (by
        change 4 * (x.1 + slotSize x.2) ≤ 4 * (x.1 + slotSize x.2 + 1)
        omega)⟩, fun x _ direction h => by
        change (x.1 + direction) + (x.1 + direction) ≤ 4 * (x.1 + slotSize x.2)
        exact (Nat.add_le_add (Nat.add_le_add_left h x.1) (Nat.add_le_add_left h x.1)).trans
          (by omega)⟩) hslotTest).congr fun x => by
    rw [run_slotCache]
    unfold slotTest
    cases slotLookup x.1 x.2 <;> rfl).mono fun x _ => by
    change Sum.elim (· ∈ Set.univ) (· ∈ Set.univ) (slotTest x)
    cases slotTest x <;> exact Set.mem_univ _

/-! ## The substitution rule -/

/-- The call `n` that returns `n` plus its answer, over the answers of `slotCache`. -/
theorem hprogramSlot : IsPolyRealizableOn polySize bd (slotCache.answersUnder slotInv allows)
    Set.univ fun n => FreeM.lift (P := counter) n >>= fun direction => pure (n + direction) :=
  (isPolyRealizableOn_call hquery hanswer htag out_le).mono_allows answersUnder_slotCache

/-- The slot that records `n` with the answer `0`. -/
theorem hinitSlot : polySize.Hom bd.input slotSize fun n : ℕ => some (n, 0) :=
  ⟨1, 1, fun n => le_one_mul_succ_pow_one (le_refl (n + 0))⟩

/-- Substituting `slotCache` from the slot that records `n`, with the call `0` after each answer.
The composite returns the value with the last slot. -/
example : IsPolyRealizableOn polySize
    ((bd.withOut (HasProd.prod bd.out slotSize)).withInterface bd.pos bd.idx) allows Set.univ
    fun n => (slotCache.thenTick 0).run
      (FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)) (some (n, 0)) :=
  IsPolyRealizableOn.substituteStateful hprogramSlot himplSlot (fun _ _ => FreeM.callsIn_univ _)
    hinitSlot (fun n _ a b h => by cases h; exact Nat.zero_le _)
    ⟨2, 1, fun n => le_mul_succ_pow_one (Nat.mul_le_mul_left 2 (Nat.le_succ n))⟩
    slotCache_growsAdditively (fun _ => hzero _) (htagOf _ _)

/-- The same substitution over the interface beside the silent one, with the silent call after
each answer. The conclusion names the program run through `slotCache`. -/
example : IsPolyRealizableWithSilentOn polySize
    ((bd.withOut (HasProd.prod bd.out slotSize)).withInterface silentPos silentIdx) allows
    Set.univ fun n => slotCache.run
      (FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)) (some (n, 0)) :=
  IsPolyRealizableWithSilentOn.substituteStateful hprogramSlot himplSlot
    (fun _ _ => FreeM.callsIn_univ _) hinitSlot (fun n _ a b h => by cases h; exact Nat.zero_le _)
    ⟨2, 1, fun n => le_mul_succ_pow_one (Nat.mul_le_mul_left 2 (Nat.le_succ n))⟩
    slotCache_growsAdditively (hinl _ _) (fun _ => ⟨0, 0, fun _ => Nat.zero_le _⟩)
    (htagSilent _ _)

/-! ## The memoizing handler

`Handler.cache` keeps a list of answered calls. On `counter` under `allows`, its invariant is that
every recorded answer is allowed, and a list has as size the sum of its entries plus one per entry.
Each answer then grows the list by at most `2 * n + 1` at the request `n`. The
substitution check fails if the rule stops accepting the library's memoizing handler at this
class. -/

/-- An answered call of `counter`, an entry of the cache of `Handler.cache`. -/
abbrev Entry : Type := Σ a : counter.A, counter.B a

/-- Every recorded answer is at most its request. -/
def cacheInv (c : List Entry) : Prop := ∀ e ∈ c, e.2 ≤ e.1

/-- The sum of the entries of a list, plus one per entry. -/
abbrev cacheSize : polySize.Str (List Entry) := fun c => (c.map fun e => e.1 + e.2 + 1).sum

theorem cacheSize_cons (e : Entry) (c : List Entry) :
    cacheSize (e :: c) = e.1 + e.2 + 1 + cacheSize c :=
  List.sum_cons

theorem le_cacheSize_of_mem {e : Entry} {c : List Entry} (h : e ∈ c) :
    e.1 + e.2 + 1 ≤ cacheSize c :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

/-- The growth of the cache at one forwarded call. -/
theorem cache_step_le {n b c : ℕ} (h : b ≤ n) : n + b + 1 + c ≤ c + (2 * n + 1) := by
  omega

/-- The size of the answer index and the cache after one forwarded call. -/
theorem cache_call_le {a d c : ℕ} (h : d ≤ a) : (a + d) + (a + d + 1 + c) ≤ 4 * a + c + 1 := by
  omega

theorem cacheInv_cons {e : Entry} {c : List Entry} (he : e.2 ≤ e.1)
    (hc : cacheInv c) : cacheInv (e :: c) := by
  intro e' he'
  rcases List.mem_cons.1 he' with rfl | he'
  · exact he
  · exact hc e' he'

theorem cache_growsAdditively :
    Handler.cache.GrowsAdditively cacheInv allows cacheSize fun n => 2 * n + 1 := by
  refine (Handler.Stateful.growsAdditively_iff _ _ _ _ _).2 fun n c hc => ?_
  cases hlook : c.dlookup n with
  | some b =>
    rw [Handler.cache.run_apply_of_dlookup_eq_some hlook]
    exact ⟨hc, Nat.le_add_right _ _⟩
  | none =>
    rw [Handler.cache.run_apply_of_dlookup_eq_none hlook]
    intro b hb
    refine ⟨cacheInv_cons hb hc, ?_⟩
    change cacheSize (⟨n, b⟩ :: c) ≤ cacheSize c + (2 * n + 1)
    rw [cacheSize_cons]
    exact cache_step_le hb

theorem cache_le (n : ℕ) {c : List Entry} (hc : cacheInv c) :
    ((Handler.cache n).run c).LeavesSatisfyUnder allows fun result => result.1 ≤ n := by
  cases hlook : c.dlookup n with
  | some b =>
    rw [Handler.cache.run_apply_of_dlookup_eq_some hlook]
    exact hc _ (List.of_mem_dlookup (Option.mem_def.2 hlook))
  | none =>
    rw [Handler.cache.run_apply_of_dlookup_eq_none hlook]
    exact fun _ hb => hb

theorem answersUnder_cache (n : counter.A) (b : counter.B n)
    (h : Handler.cache.answersUnder cacheInv allows n b) : allows n b := by
  obtain ⟨c, hc, c', hreach⟩ := (Handler.Stateful.answersUnder_iff _ _ _ _ _).1 h
  exact (FreeM.leavesSatisfyUnder_iff_forall_reachable _ _ _).1 (cache_le n hc) _ hreach

/-- The recorded answer index with the list, or the request with the list. -/
def cacheTest (x : ℕ × List Entry) : (counter.Idx × List Entry) ⊕ (ℕ × List Entry) :=
  match x.2.dlookup x.1 with
  | some b => Sum.inl (⟨x.1, b⟩, x.2)
  | none => Sum.inr x

theorem hcacheTest : polySize.Hom (HasProd.prod id cacheSize)
    (HasSum.sum (HasProd.prod idxSize cacheSize) (HasProd.prod id cacheSize)) cacheTest :=
  ⟨2, 1, fun x => le_mul_succ_pow_one (by
    change Sum.elim (HasProd.prod idxSize cacheSize) (HasProd.prod id cacheSize) (cacheTest x) ≤
      2 * (x.1 + cacheSize x.2 + 1)
    unfold cacheTest
    split
    · next b hb =>
        have hle := le_cacheSize_of_mem (List.of_mem_dlookup (Option.mem_def.2 hb))
        change (x.1 + b) + cacheSize x.2 ≤ 2 * (x.1 + cacheSize x.2 + 1)
        dsimp only at hle
        omega
    · change x.1 + cacheSize x.2 ≤ 2 * (x.1 + cacheSize x.2 + 1)
      omega)⟩

theorem hqueryCache : polySize.Hom (HasProd.prod id cacheSize) id fun x : ℕ × List Entry =>
    (x.1 : counter.A) :=
  ⟨1, 1, fun x => le_one_mul_succ_pow_one (Nat.le_add_right x.1 (cacheSize x.2))⟩

theorem hrecordCache : polySize.Hom (HasProd.prod (HasProd.prod id cacheSize) idxSize)
    (HasProd.prod idxSize cacheSize) fun z : (ℕ × List Entry) × counter.Idx =>
      ((⟨z.1.1, z.2.2⟩ : counter.Idx), (⟨z.1.1, z.2.2⟩ : Entry) :: z.1.2) :=
  ⟨2, 1, fun z => le_mul_succ_pow_one (by
    change (z.1.1 + z.2.2) + cacheSize ((⟨z.1.1, z.2.2⟩ : Entry) :: z.1.2) ≤
      2 * ((z.1.1 + cacheSize z.1.2) + (z.2.1 + z.2.2) + 1)
    rw [cacheSize_cons]
    change (z.1.1 + z.2.2) + (z.1.1 + z.2.2 + 1 + cacheSize z.1.2) ≤
      2 * ((z.1.1 + cacheSize z.1.2) + (z.2.1 + z.2.2) + 1)
    omega)⟩

/-- The implementation family of `Handler.cache` has a polynomial run on every request paired
with a list of `cacheInv`. -/
theorem himplCache : IsPolyRealizableOn polySize
    (bd.statefulImplementation cacheSize bd.pos bd.idx) allows
    {x | x.1 ∈ Set.univ ∧ cacheInv x.2} fun x =>
      (fun y => ((⟨x.1, y.1⟩ : counter.Idx), y.2)) <$> (Handler.cache x.1).run x.2 :=
  (((isPolyRealizableOn_ofFn (bd := bdOf (HasProd.prod idxSize cacheSize)
      (HasProd.prod idxSize cacheSize)) (s := Set.univ) (allows := allows) (f := id)
      (polySize.id_mem _)).branch
    (isPolyRealizableOn_call (bd := bdOf (HasProd.prod id cacheSize)
        (HasProd.prod idxSize cacheSize)) (s := Set.univ) hqueryCache hrecordCache (htagOf _ _)
      ⟨fun x => 4 * x.1 + cacheSize x.2 + 1, ⟨5, 1, fun x => le_mul_succ_pow_one (by
        change 4 * x.1 + cacheSize x.2 + 1 ≤ 5 * (x.1 + cacheSize x.2 + 1)
        omega)⟩, fun x _ direction h => by
        change (x.1 + direction) + cacheSize ((⟨x.1, direction⟩ : Entry) :: x.2) ≤
          4 * x.1 + cacheSize x.2 + 1
        rw [cacheSize_cons]
        exact cache_call_le h⟩) hcacheTest).congr fun x => by
    unfold cacheTest
    cases hlook : x.2.dlookup x.1 with
    | some b =>
      rw [Handler.cache.run_apply_of_dlookup_eq_some hlook]
      rfl
    | none =>
      rw [Handler.cache.run_apply_of_dlookup_eq_none hlook]
      rfl).mono fun x _ => by
    change Sum.elim (· ∈ Set.univ) (· ∈ Set.univ) (cacheTest x)
    cases cacheTest x <;> exact Set.mem_univ _

/-- Substituting `Handler.cache` from the empty cache into the call `n` that returns `n` plus its
answer, with the call `0` after each answer. The composite returns the value with the last cache. -/
example : IsPolyRealizableOn polySize
    ((bd.withOut (HasProd.prod bd.out cacheSize)).withInterface bd.pos bd.idx) allows Set.univ
    fun n => ((Handler.cache (P := counter)).thenTick 0).run
      (FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)) [] :=
  IsPolyRealizableOn.substituteStateful
    ((isPolyRealizableOn_call hquery hanswer htag out_le).mono_allows answersUnder_cache)
    himplCache (fun _ _ => FreeM.callsIn_univ _)
    (isPolyBounded_const (C := sizes) bd.input 0) (fun _ _ e he => by cases he)
    ⟨3, 1, fun (n : ℕ) => le_mul_succ_pow_one (by
      change 2 * n + 1 ≤ 3 * (n + 1)
      omega)⟩
    cache_growsAdditively (fun _ => hzero _) (htagOf _ _)

/-! ## Additive growth

A handler that doubles its state is polynomial in each step, but no growth function bounds it
additively, so `Handler.Stateful.GrowsAdditively` rules it out. -/

/-- Forward each request and double the state. -/
def doubling : Handler.Stateful (FreeM counter) ℕ counter where
  toFun n := StateT.mk fun state => FreeM.lift (P := counter) n >>= fun b => pure (b, 2 * state)

/-- No growth function makes `doubling` grow additively: from the state `growth 0 + 1`, the
request `0` doubles it beyond `growth 0` more. -/
example (growth : counter.A → ℕ) : ¬ doubling.GrowsAdditively (fun _ => True) allows id growth := by
  intro h
  have hleaf := (Handler.Stateful.growsAdditively_iff _ _ _ _ _).1 h 0 (growth 0 + 1) trivial 0
    (le_refl 0)
  have hle : 2 * (growth 0 + 1) ≤ growth 0 + 1 + growth 0 := hleaf.2
  omega

/-! ## The state bound

From an empty slot, the call `n` that returns `n` plus its answer, run through `slotCache` with the
call `0` after each answer, makes one call at a position of growth `2 * n`. Its last slot has size
at most `1 * (2 * n)`, and the answer `n` reaches a slot of exactly that size. The bound along the
answers of `slotCache` carries to those of `slotCache.thenTick 0`. -/

/-- The program makes one call along the answers of `slotCache`. -/
theorem program_isChargeBoundUnder (n : ℕ) :
    (FreeM.lift (P := counter) n >>= fun direction => pure (n + direction)).IsChargeBoundUnder
      (fun _ => 1) (slotCache.answersUnder slotInv allows) 1 :=
  ⟨le_refl 1, fun _ _ => le_refl 1⟩

example (n : ℕ) :
    ((slotCache.thenTick 0).run (FreeM.lift (P := counter) n >>= fun direction =>
      pure (n + direction)) none).LeavesSatisfyUnder allows
        (fun result => slotInv result.2 ∧ slotSize result.2 ≤ slotSize none + 1 * (2 * n)) ∧
    (n + n, some (n, n)) ∈ ((slotCache.thenTick 0).run (FreeM.lift (P := counter) n >>=
      fun direction => pure (n + direction)) none).reachableUnder allows ∧
    slotSize (some (n, n)) = slotSize none + 1 * (2 * n) := by
  refine ⟨Handler.Stateful.leavesSatisfyUnder_run_of_callsIn
      (slotCache_growsAdditively.thenTick 0)
      ((program_isChargeBoundUnder n).mono_allows fun _ _ =>
        Handler.Stateful.answersUnder_of_thenTick)
      ((FreeM.callsIn_liftBind_iff _ _).2 ⟨le_refl (2 * n), fun _ => FreeM.callsIn_pure _⟩)
      (fun a b h => by cases h), ?_, ?_⟩
  · exact ⟨n, le_refl n, 0, le_refl 0, rfl⟩
  · change n + n = 0 + 1 * (2 * n)
    omega

/-! ## Universes

This check fails if the handler-level declarations tie the position universes of the handled
interface and of the target interface together. -/

/-- A stateful handler and its target interface may have unrelated position universes. -/
example {p : PFunctor.{2, 0}} {r : PFunctor.{3, 0}} {σ : Type} (h : Handler.Stateful (FreeM r) σ p)
    (tick : r.A) (inv : σ → Prop) (allows : ∀ position, r.B position → Prop) :
    ∀ position, p.B position → Prop :=
  (h.thenTick tick).answersUnder inv allows

end PFunctor.SubstituteStatefulTest
