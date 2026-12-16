/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.TwoParty.Role
public import PolyFun.PFunctor.Display.Selected
public import PolyFun.PFunctor.Free.Measure.Positions

/-!
# Round-by-round and state-restoration soundness over a protocol with roles: regression tests

A protocol is a program over an interface `P` whose requests have owners `role : P.A → Role`. The
receiver draws its moves from `ν`.

* **A strategy and a tape.** A strategy of the sender is a selected tree that marks one move at a
  request of the sender and every move at a request of the receiver. A tape of the receiver is a
  selected tree of the other display. The marks of the two displays meet in one move at every
  request, so a strategy and a tape play one path.
* **Round-by-round soundness.** The game reads a request of the sender as the best move and a
  request of the receiver as the mean over its move. A state on cursors that fails at the root,
  that the sender cannot make hold, that a move of the receiver makes hold with probability at
  most `ε` there, and that holds at every accepted end bounds the probability of acceptance by
  the sum of `ε` over the requests of the receiver along the run, read by the game. With one `ε`
  and at most `q` requests of the receiver on every run, the bound is `q * ε`. It holds for
  every strategy of the sender.
* **State restoration.** An adversary queries a challenge oracle: a request names a cursor of the
  protocol at a request of the receiver, and the answer is a fresh move there. It returns a path
  of the protocol. If the path is accepted and every move of the receiver on it was the answer to
  a query, some query made the state hold. So an adversary with at most `q` queries wins with
  probability at most `q * ε`.
-/

@[expose] public section

namespace PolyFunTest.RoundByRound

open PFunctor PFunctor.Display PFunctor.FreeM Interaction.TwoParty MeasureTheory
open scoped ENNReal

universe uA uB v

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-! ## A strategy and a tape -/

section Play

/-- Every move marked, with configurations in the universe of moves. -/
def every (P : PFunctor.{uA, uB}) : Display.{uA, uB, uB, 0} P :=
  ofMarks (fun _ => PUnit) fun _ _ _ => True

/-- The display of the party `me` at a request owned by `owner`: one move at its own requests, and
every move at the requests of the other party. -/
def partyDisplay (P : PFunctor.{uA, uB}) : Role → Role → Display.{uA, uB, uB, 0} P
  | .sender, .sender => single P
  | .receiver, .receiver => single P
  | .sender, .receiver => every P
  | .receiver, .sender => every P

/-- The display of the party `me` over a protocol whose requests have owners `role`. -/
def view (role : P.A → Role) (me : Role) : Display.{uA, uB, uB, 0} P where
  position a := (partyDisplay P me (role a)).position a
  direction a := (partyDisplay P me (role a)).direction a

/-- Two selected trees of displays whose marks meet at every request play one path of the
program, with the values both trees hold at its end. -/
def play {S T : Display P} {F G : α → Type*}
    (meet : (a : P.A) → (c : S.position a) → (d : T.position a) →
      Σ' b : P.B a, S.direction a c b × T.direction a d b) :
    (x : FreeM P α) → Selected S F x → Selected T G x →
      Σ p : Path x, F (output x p) × G (output x p)
  | .pure _, s, t => ⟨⟨⟩, s.down, t.down⟩
  | .liftBind a next, ⟨c, k⟩, ⟨d, k'⟩ =>
    let r := play meet (next (meet a c d).1) (k _ (meet a c d).2.1) (k' _ (meet a c d).2.2)
    ⟨⟨(meet a c d).1, r.1⟩, r.2⟩

/-- At each request, the mover's mark is a marked move of the other party. -/
def meetStep : (r : Role) → (a : P.A) → (c : (partyDisplay P .sender r).position a) →
    (d : (partyDisplay P .receiver r).position a) →
    Σ' b : P.B a, (partyDisplay P .sender r).direction a c b ×
      (partyDisplay P .receiver r).direction a d b
  | .sender, _, c, _ => ⟨c, ⟨rfl⟩, ⟨trivial⟩⟩
  | .receiver, _, _, d => ⟨d, ⟨trivial⟩, ⟨rfl⟩⟩

/-- A strategy of the sender and a tape of the receiver play one path. -/
def playStrategy (role : P.A → Role) {F G : α → Type*} (x : FreeM P α)
    (strategy : Selected (view role .sender) F x) (tape : Selected (view role .receiver) G x) :
    Σ p : Path x, F (output x p) × G (output x p) :=
  play (fun a => meetStep (role a) a) x strategy tape

end Play

/-! ## The game and the value of a strategy -/

section Game

variable [∀ a, MeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a))

/-- The reading of a request owned by `r`: the best move for the sender, and the mean over its
move for the receiver. -/
noncomputable def gameStep : Role → (a : P.A) → (P.B a → ℝ≥0∞) → ℝ≥0∞
  | .sender, _, k => ⨆ b, k b
  | .receiver, a, k => ∫⁻ b, k b ∂ν a

/-- The game of a protocol: the sender plays its best move and the receiver draws from `ν`. -/
noncomputable def game (role : P.A → Role) : OpSpec P ℝ≥0∞ :=
  fun a k => gameStep ν (role a) a k

variable (role : P.A → Role)

theorem game_monotone : (game ν role).Monotone := fun a _ _ h => by
  change gameStep ν (role a) a _ ≤ gameStep ν (role a) a _
  cases role a
  · exact iSup_mono h
  · exact lintegral_mono h

theorem game_subadditive [∀ a, DiscreteMeasurableSpace (P.B a)] : (game ν role).Subadditive :=
  fun a k₁ k₂ => by
    change gameStep ν (role a) a _ ≤ gameStep ν (role a) a _ + gameStep ν (role a) a _
    cases role a
    · exact iSup_le fun b => add_le_add (le_iSup k₁ b) (le_iSup k₂ b)
    · exact (lintegral_add_left Measurable.of_discrete _).le

theorem game_const_le [∀ a, IsSubprobabilityMeasure (ν a)] (a : P.A) (t : ℝ≥0∞) :
    game ν role a (fun _ => t) ≤ t := by
  change gameStep ν (role a) a _ ≤ t
  cases role a
  · exact iSup_const_le
  · rw [gameStep, lintegral_const]
    exact mul_le_of_le_one_right' (measure_univ_le (ν a))

/-- The reading of one request by a strategy of the sender. -/
noncomputable def valueStep : (r : Role) → (a : P.A) → (c : (partyDisplay P .sender r).position a) →
    ((b : P.B a) → (partyDisplay P .sender r).direction a c b → ℝ≥0∞) → ℝ≥0∞
  | .sender, _, c, k => k c ⟨rfl⟩
  | .receiver, a, _, k => ∫⁻ b, k b ⟨trivial⟩ ∂ν a

/-- The value of a strategy of the sender, against moves of the receiver drawn from `ν`. -/
noncomputable def value (post : α → ℝ≥0∞) :
    (x : FreeM P α) → Selected (view role .sender) (fun _ => PUnit.{1}) x → ℝ≥0∞
  | .pure y, _ => post y
  | .liftBind a next, ⟨c, k⟩ => valueStep ν (role a) a c fun b d => value post (next b) (k b d)

theorem valueStep_le : (r : Role) → (a : P.A) → (c : (partyDisplay P .sender r).position a) →
    (k : (b : P.B a) → (partyDisplay P .sender r).direction a c b → ℝ≥0∞) →
    (g : P.B a → ℝ≥0∞) → (∀ b d, k b d ≤ g b) → valueStep ν r a c k ≤ gameStep ν r a g
  | .sender, _, c, _, _, h => le_iSup_of_le c (h c ⟨rfl⟩)
  | .receiver, _, _, _, _, h => lintegral_mono fun b => h b ⟨trivial⟩

/-- No strategy of the sender is worth more than the game. -/
theorem value_le_wpFold_game (post : α → ℝ≥0∞) :
    (x : FreeM P α) → (s : Selected (view role .sender) (fun _ => PUnit.{1}) x) →
    value ν role post x s ≤ wpFold (game ν role) x post
  | .pure _, _ => le_rfl
  | .liftBind a next, ⟨c, k⟩ =>
    valueStep_le ν (role a) a c _ _ fun b d => value_le_wpFold_game post (next b) (k b d)

theorem ite_lintegral_eq [∀ a, DiscreteMeasurableSpace (P.B a)] {a : P.A} (s : Set (P.B a))
    (f : P.B a → Bool) (hs : s = {b | f b = true}) :
    ∫⁻ b, (if f b then 1 else 0) ∂ν a = ν a s := by
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := s))]
  refine lintegral_congr fun b => ?_
  subst hs
  cases h : f b <;> simp [h]

end Game

/-! ## Round-by-round soundness -/

section RoundByRound

variable [∀ a, MeasurableSpace (P.B a)] [∀ a, DiscreteMeasurableSpace (P.B a)]
  (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsSubprobabilityMeasure (ν a)] (role : P.A → Role)

/-- A request of the receiver uses up one unit of the budget. -/
def receiverCost : Role → ℕ → ℕ
  | .sender, n => n
  | .receiver, n => n - 1

/-- The charge of a request: `ε` at a request of the receiver. -/
def receiverCharge (ε : ℝ≥0∞) : Role → ℝ≥0∞
  | .sender => 0
  | .receiver => ε

/-- The charge of a cursor: `ε cursor` at a request of the receiver, and zero elsewhere. -/
def errorCharge {x : FreeM P α} (ε : Cursor x → ℝ≥0∞) (cursor : Cursor x) : ℝ≥0∞ :=
  headCharge (fun a => receiverCharge (ε cursor) (role a)) cursor.residual

/-- **Round-by-round soundness.** Let `state` fail at the root, fail after every move of the
sender from a cursor where it fails, hold after a move of the receiver from such a cursor with
probability at most `ε` there, and hold at the end of every accepted run. Then the game accepts
with probability at most the game's reading of the sum of `ε` over the requests of the receiver
along the run. -/
theorem wpFold_game_le_cursorSum (x : FreeM P α) (state : Cursor x → Bool) (accept : α → Bool)
    (ε : Cursor x → ℝ≥0∞) (hroot : state (Cursor.root x) = false)
    (hsender : ∀ a next (spine : Cursor.Spine x (FreeM.liftBind a next)), role a = .sender →
      state ⟨_, spine⟩ = false → ∀ b, state (spine.snoc b) = false)
    (hreceiver : ∀ a next (spine : Cursor.Spine x (FreeM.liftBind a next)), role a = .receiver →
      state ⟨_, spine⟩ = false → ν a {b | state (spine.snoc b) = true} ≤ ε ⟨_, spine⟩)
    (haccept : ∀ path, accept (output x path) = true → state (Cursor.ofPath x path) = true) :
    wpFold (game ν role) x (fun y => if accept y then 1 else 0) ≤
      cursorSum (game ν role) x (errorCharge role ε) := by
  rw [← wpFold_withPath_output]
  refine (wpFold_mono (game_monotone ν role) _ fun path => ?_).trans <|
    (wpFold_withPath_le_cursorSum_ahead (game_monotone ν role) (game_subadditive ν role)
      (game_const_le ν role) x state 1 hroot).trans <|
    cursorSum_mono (game_monotone ν role) x fun cursor => ?_
  · cases h : accept (output x path)
    · exact zero_le
    · rw [ite_eq_left (haccept path h)]
      exact le_rfl
  · obtain ⟨_ | ⟨a, next⟩, spine⟩ := cursor
    · split <;> exact zero_le
    · cases hs : state ⟨_, spine⟩
      · rw [ite_eq_right (by simp)]
        change gameStep ν (role a) a _ ≤ receiverCharge (ε ⟨_, spine⟩) (role a)
        cases hr : role a
        · refine iSup_le fun b => ?_
          change (if state (spine.snoc b) then 1 else 0) ≤ 0
          rw [hsender a next spine hr hs b]
          exact le_rfl
        · rw [gameStep, ite_lintegral_eq ν _ _ rfl]
          exact hreceiver a next spine hr hs
      · rw [ite_eq_left rfl]
        exact zero_le

/-- With the same error `ε` at every request of the receiver, and at most `q` requests of the
receiver on every run, the game accepts with probability at most `q * ε`. -/
theorem wpFold_game_le (x : FreeM P α) (state : Cursor x → Bool) (accept : α → Bool) (ε : ℝ≥0∞)
    (q : ℕ) (hroot : state (Cursor.root x) = false)
    (hsender : ∀ a next (spine : Cursor.Spine x (FreeM.liftBind a next)), role a = .sender →
      state ⟨_, spine⟩ = false → ∀ b, state (spine.snoc b) = false)
    (hreceiver : ∀ a next (spine : Cursor.Spine x (FreeM.liftBind a next)), role a = .receiver →
      state ⟨_, spine⟩ = false → ν a {b | state (spine.snoc b) = true} ≤ ε)
    (haccept : ∀ path, accept (output x path) = true → state (Cursor.ofPath x path) = true)
    (hq : IsRollBound x q (fun a n => role a = .receiver → 0 < n)
      (fun a n => receiverCost (role a) n)) :
    wpFold (game ν role) x (fun y => if accept y then 1 else 0) ≤ q * ε := by
  refine (wpFold_game_le_cursorSum ν role x state accept (fun _ => ε) hroot hsender hreceiver
    haccept).trans <|
    cursorSum_le_of_isRollBound (B := ℕ) (game_monotone ν role) _ _
      (fun a => receiverCharge ε (role a)) (fun n => (n : ℝ≥0∞) * ε) (fun a n hn => ?_) x _
      (fun _ => le_rfl) q hq
  change receiverCharge ε (role a) + gameStep ν (role a) a _ ≤ _
  revert hn
  cases role a
  · exact fun _ => (zero_add _).trans_le iSup_const_le
  · intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn rfl; omega⟩
    change ε + ∫⁻ _, ((m + 1 - 1 : ℕ) : ℝ≥0∞) * ε ∂ν a ≤ ((m + 1 : ℕ) : ℝ≥0∞) * ε
    rw [lintegral_const, Nat.add_sub_cancel]
    refine (add_le_add le_rfl (mul_le_of_le_one_right' (measure_univ_le (ν a)))).trans
      (le_of_eq ?_)
    push_cast
    ring

/-- Round-by-round soundness holds against every strategy of the sender. -/
theorem value_le (x : FreeM P α) (state : Cursor x → Bool) (accept : α → Bool) (ε : ℝ≥0∞)
    (q : ℕ) (hroot : state (Cursor.root x) = false)
    (hsender : ∀ a next (spine : Cursor.Spine x (FreeM.liftBind a next)), role a = .sender →
      state ⟨_, spine⟩ = false → ∀ b, state (spine.snoc b) = false)
    (hreceiver : ∀ a next (spine : Cursor.Spine x (FreeM.liftBind a next)), role a = .receiver →
      state ⟨_, spine⟩ = false → ν a {b | state (spine.snoc b) = true} ≤ ε)
    (haccept : ∀ path, accept (output x path) = true → state (Cursor.ofPath x path) = true)
    (hq : IsRollBound x q (fun a n => role a = .receiver → 0 < n)
      (fun a n => receiverCost (role a) n))
    (s : Selected (view role .sender) (fun _ => PUnit.{1}) x) :
    value ν role (fun y => if accept y then 1 else 0) x s ≤ q * ε :=
  (value_le_wpFold_game ν role _ x s).trans
    (wpFold_game_le ν role x state accept ε q hroot hsender hreceiver haccept hq)

end RoundByRound

/-! ## Every accepted run passes a move of the receiver that makes the state hold -/

/-- If the state fails at the root and the sender cannot make it hold, then every run at whose end
it holds passes a move of the receiver after which it first holds. -/
theorem exists_receiver_flip (role : P.A → Role) :
    (x : FreeM P α) → (state : Cursor x → Bool) → state (Cursor.root x) = false →
    (∀ a next (spine : Cursor.Spine x (FreeM.liftBind a next)), role a = .sender →
      state ⟨_, spine⟩ = false → ∀ b, state (spine.snoc b) = false) →
    (path : Path x) → state (Cursor.ofPath x path) = true →
    ∃ (a : P.A) (next : P.B a → FreeM P α) (spine : Cursor.Spine x (FreeM.liftBind a next))
      (b : P.B a) (rest : Path (next b)), role a = .receiver ∧ state ⟨_, spine⟩ = false ∧
        state (spine.snoc b) = true ∧ (spine.snoc b).plug rest = path
  | .pure _, _, hroot, _, _, h => absurd (hroot.symm.trans h) Bool.false_ne_true
  | .liftBind a next, state, hroot, hsender, ⟨b, path⟩, h => by
    cases hb : state (Cursor.down b (Cursor.root (next b)))
    · obtain ⟨a', next', spine, b', rest, hr, h₁, h₂, hp⟩ :=
        exists_receiver_flip role (next b) (fun c => state (Cursor.down b c)) hb
          (fun a' next' spine hs h₀ b' => hsender a' next' (Cursor.Spine.down b spine) hs h₀ b')
          path h
      exact ⟨a', next', Cursor.Spine.down b spine, b', rest, hr, h₁, h₂, by rw [← hp]; rfl⟩
    · cases hr : role a
      · exact absurd ((hsender a next (Cursor.Spine.root _) hr hroot b).symm.trans hb)
          Bool.false_ne_true
      · exact ⟨a, next, Cursor.Spine.root _, b, path, hr, hroot, hb, rfl⟩

/-! ## State restoration -/

section StateRestoration

variable (role : P.A → Role) (x : FreeM P α)

/-- A request of the receiver in the protocol `x`: a cursor at a request that the receiver owns. -/
structure Site where
  /-- The request. -/
  a : P.A
  /-- The rest of the protocol after each move. -/
  next : P.B a → FreeM P α
  /-- The cursor at the request. -/
  spine : Cursor.Spine x (FreeM.liftBind a next)
  /-- The receiver owns the request. -/
  owner : role a = .receiver

/-- The challenge oracle of the protocol `x`: a request names a request of the receiver, and the
answer is a move there. -/
abbrev challengeOracle : PFunctor :=
  ⟨Site role x, fun s => P.B s.a⟩

/-- A query flips the state when the state fails at its cursor and holds after its answer. -/
def flips (state : Cursor x → Bool) (i : (challengeOracle role x).Idx) : Bool :=
  !state ⟨_, i.1.spine⟩ && state (i.1.spine.snoc i.2)

/-- Every move of the receiver along `path` is the answer to a query in `log`. -/
def Explored (log : TraceList (challengeOracle role x)) (path : Path x) : Prop :=
  ∀ (s : Site role x) (b : P.B s.a) (rest : Path (s.next b)), (s.spine.snoc b).plug rest = path →
    (⟨s, b⟩ : (challengeOracle role x).Idx) ∈ log.toList

variable [∀ a, MeasurableSpace (P.B a)] [∀ a, DiscreteMeasurableSpace (P.B a)]
  (ν : (a : P.A) → Measure (P.B a)) [∀ a, IsSubprobabilityMeasure (ν a)]

/-- **State-restoration soundness.** Let `state` be as for round-by-round soundness. An adversary
with at most `q` queries to fresh moves of the receiver, at cursors of its choice, returns a path
that is accepted and whose moves of the receiver it queried with probability at most `q * ε`. -/
theorem wpFold_stateRestoration_le (state : Cursor x → Bool) (accept : α → Bool) (ε : ℝ≥0∞)
    (hroot : state (Cursor.root x) = false)
    (hsender : ∀ a next (spine : Cursor.Spine x (FreeM.liftBind a next)), role a = .sender →
      state ⟨_, spine⟩ = false → ∀ b, state (spine.snoc b) = false)
    (hreceiver : ∀ s : Site role x, state ⟨_, s.spine⟩ = false →
      ν s.a {b | state (s.spine.snoc b) = true} ≤ ε)
    (haccept : ∀ path, accept (output x path) = true → state (Cursor.ofPath x path) = true)
    (adversary : FreeM (challengeOracle role x) (Path x)) {q : ℕ}
    (hq : IsTotalRollBound adversary q) :
    wpFold (OpSpec.lintegral fun s : Site role x => ν s.a) (withPath adversary)
      (Set.indicator {log | accept (output x (output adversary log)) = true ∧
        Explored role x (Path.trace adversary log) (output adversary log)} 1) ≤ q * ε := by
  let bad : Cursor adversary → Bool := fun c => c.trace.toList.any (flips role x state)
  have hbad (c : Cursor adversary) : bad c = c.trace.toList.any (flips role x state) := rfl
  refine (wpFold_mono (OpSpec.lintegral_mono _) _ fun log => ?_).trans <|
    (wpFold_lintegral_withPath_le_sum_range _ adversary bad (fun _ => ε) hq rfl
      fun s next spine h => ?_).trans (by simp)
  · by_cases hlog : log ∈ {log | accept (output x (output adversary log)) = true ∧
        Explored role x (Path.trace adversary log) (output adversary log)}
    · obtain ⟨a, next, spine, b, rest, hr, h₁, h₂, hp⟩ := exists_receiver_flip role x state hroot
        hsender _ (haccept _ hlog.1)
      have hmem := hlog.2 ⟨a, next, spine, hr⟩ b rest hp
      have hflip : bad (Cursor.ofPath adversary log) = true := by
        rw [hbad, Cursor.trace_ofPath, List.any_eq_true]
        refine ⟨_, hmem, ?_⟩
        change (!state ⟨_, spine⟩ && state (spine.snoc b)) = true
        rw [h₁, h₂]
        rfl
      rw [Set.indicator_of_mem hlog, ite_eq_left hflip]
      rfl
    · rw [Set.indicator_of_notMem hlog]
      exact zero_le
  · have hsnoc (b : P.B s.a) : bad (spine.snoc b) = flips role x state ⟨s, b⟩ := by
      rw [hbad, Cursor.Spine.trace_snoc, FreeMonoid.toList_mul, List.any_append]
      change (_ || (flips role x state ⟨s, b⟩ || false)) = _
      rw [Bool.or_false]
      exact (congrArg (· || _) h).trans (Bool.false_or _)
    simp only [hsnoc, flips]
    cases hs : state ⟨_, s.spine⟩
    · simp only [Bool.not_false, Bool.true_and]
      rw [ite_lintegral_eq ν _ (fun b => state (s.spine.snoc b)) rfl]
      exact hreceiver s hs
    · simp

end StateRestoration

end PolyFunTest.RoundByRound
