import Compression.Encoders.Zlib.Medium
import Compression.Encoders.Zlib.WindowLaws

/-!
# What zlib-rs finds in its window adds up to the input (`deflate_medium`)

A step has two matches: one for the string at `strstart`, and one for the string behind it, which the next step begins with. When the second one is moved to the left, over bytes of the first one, these are the same `distance` before too, so
both still are the same bytes one after the other. That holds for what is left of the first one as well, which is one byte then, a literal, or nothing.

The second match is found with as much input as there is for the first one, so it can go over the end of what has been read. That is only so when less than 262 bytes are left behind the first one, and then the window is filled and the second
match forgotten.
-/

namespace Compression.Encoders.Zlib

open Compression.Deflate (Symbol Adds Rules IsMatch)

variable {rules : Rules} {reaches : Nat → Nat → Bool} {head : List Bool} {old all : ByteArray} {off : Nat}

/-- What a match says of the input `all`, whose bytes the window has from `off` on: nothing at all, one byte, or 4 to 258 that are a match of the input when it has all of them. -/
structure Match.Right (reaches : Nat → Nat → Bool) (all : ByteArray) (off : Nat) (m : Match) : Prop where
  size : m.length ≤ 1 ∨ 4 ≤ m.length ∧ m.length ≤ 258 ∧ (off + m.start + m.length ≤ all.size → IsMatch reaches all (off + m.start) m.length m.distance)

theorem Match.Right.most {m : Match} (h : m.Right reaches all off) : m.length ≤ 258 := by
  rcases h.size with h | h <;> omega

/-! ## Finding -/

/-- `State.find` gives one byte, or a match for the string at `i`. -/
theorem find_spec (hreach : ReachesAll reaches) {s : State} (hw : Window all off s.window s.start s.ahead) (c : Config) (i : Nat) :
    ∃ chains, (s.find c i).1 = { s with chains } ∧ (s.find c i).2.start = i ∧ (s.find c i).2.length ≠ 0 ∧ (s.find c i).2.length ≤ max 1 s.ahead ∧ (s.find c i).2.Right reaches all off := by
  unfold State.find
  dsimp only
  generalize hashAt c.hash s.window i = hash
  generalize s.chains.head[hash]! = first
  generalize s.chains.insertNew hash i = chains
  have read := hw.read
  have small : maxDistance = 32506 := rfl
  generalize hv : (if (first ≠ 0 && first < i && i - first ≤ maxDistance) = true then longestMatch s.window chains.prev i (i - maxDistance) (min c.nice s.ahead) c.chain first 2 0 else (1, 0) : Nat × Nat) = both
  obtain ⟨best, distance⟩ := both
  refine ⟨chains, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only; split <;> omega
  · dsimp only; split <;> omega
  · by_cases h4 : min best s.ahead < 4
    · exact ⟨.inl (by dsimp only; rw [ite_eq_left h4]; exact Nat.le_refl _)⟩
    · split at hv
      · next h =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨_, h1⟩, h2⟩ := h
        have spec := longestMatch_spec (window := s.window) (prev := chains.prev) (start := i) (limit := i - maxDistance) (nice := min c.nice s.ahead) c.chain first 2 0 (by omega)
        rw [hv] at spec
        rcases spec with spec | ⟨_, spec⟩
        · have : best = 2 := congrArg Prod.fst spec
          omega
        · dsimp only at spec
          obtain ⟨n1, n2, _, n3⟩ := spec.near
          have most := spec.most
          refine ⟨.inr ?_⟩
          dsimp only
          rw [ite_eq_right h4]
          refine ⟨by omega, by omega, fun inside => ⟨by omega, by omega, ⟨by omega, by omega, by omega⟩, hreach _ _ (by omega), by omega, fun k hk => ?_⟩⟩
          have e := spec.same k (by omega)
          rw [hw.same _ (by omega), hw.same _ (by omega)] at e
          rw [Nat.add_assoc, ← e]
          congr 1
          omega
      · have : best = 1 := (congrArg Prod.fst hv).symm
        omega

/-! ## Moving a match to the left -/

/-- One byte before a match that is the same there makes it longer; what the match before it has gets shorter by as much. -/
theorem moveLeft_spec (hreach : ReachesAll reaches) {window : ByteArray} {start ahead : Nat} (hw : Window all off window start ahead) {current : Nat} (limit : Nat) : ∀ (fuel length : Nat) (m : Match),
    current + length = m.start → m.length ≤ 258 → (off + m.start + m.length ≤ all.size → IsMatch reaches all (off + m.start) m.length m.distance) →
    (moveLeft window limit fuel length m).1 ≤ length ∧ current + (moveLeft window limit fuel length m).1 = (moveLeft window limit fuel length m).2.start ∧
      (moveLeft window limit fuel length m).2.start + (moveLeft window limit fuel length m).2.length = m.start + m.length ∧ (moveLeft window limit fuel length m).2.length ≤ 258 ∧
      (off + (moveLeft window limit fuel length m).2.start + (moveLeft window limit fuel length m).2.length ≤ all.size →
        IsMatch reaches all (off + (moveLeft window limit fuel length m).2.start) (moveLeft window limit fuel length m).2.length (moveLeft window limit fuel length m).2.distance)
  | 0, length, m, hc, h258, hm => ⟨Nat.le_refl _, hc, rfl, h258, hm⟩
  | fuel + 1, length, m, hc, h258, hm => by
    have read := hw.read
    unfold moveLeft
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩ := h
      have moved : off + (m.start - 1) + (m.length + 1) ≤ all.size → IsMatch reaches all (off + (m.start - 1)) (m.length + 1) m.distance := fun inside => by
        obtain ⟨m1, m2, ⟨m3, m4, m5⟩, m6, m7, m8⟩ := hm (by omega)
        refine ⟨by omega, by omega, ⟨m3, m4, by omega⟩, hreach _ _ m4, by omega, fun i hi => ?_⟩
        by_cases h0 : i = 0
        · subst h0
          have e := eq_of_beq h3
          rw [hw.same _ (by omega), hw.same _ (by omega)] at e
          rw [show off + (m.start - 1) + 0 = off + (m.start - 1) by omega, show off + (m.start - 1) - m.distance + 0 = off + (m.start - m.distance - 1) by omega]
          exact e.symm
        · have e := m8 (i - 1) (by omega)
          rw [show off + (m.start - 1) + i = off + m.start + (i - 1) by omega, show off + (m.start - 1) - m.distance + i = off + m.start - m.distance + (i - 1) by omega]
          exact e
      have ⟨r1, r2, r3, r4, r5⟩ := moveLeft_spec hreach hw (current := current) limit fuel (length - 1) { m with start := m.start - 1, length := m.length + 1 } (by dsimp only; omega) (by dsimp only; omega) moved
      dsimp only at r3
      exact ⟨by omega, r2, by omega, r4, r5⟩
    · exact ⟨Nat.le_refl _, hc, rfl, h258, hm⟩

/-- `fizzle_matches` leaves the two matches one behind the other, up to the same end. -/
theorem fizzle_spec (hreach : ReachesAll reaches) {window : ByteArray} {start ahead : Nat} (hw : Window all off window start ahead) {current next : Match} (hc : current.Right reaches all off) (hn : next.Right reaches all off)
    (h4 : 4 ≤ next.length) (hs : current.start + current.length = next.start) :
    (fizzle window current next).1.start = current.start ∧ (fizzle window current next).1.length ≤ current.length ∧ (fizzle window current next).1.Right reaches all off ∧
      (fizzle window current next).2.Right reaches all off ∧ (fizzle window current next).1.start + (fizzle window current next).1.length = (fizzle window current next).2.start ∧
      (fizzle window current next).2.start + (fizzle window current next).2.length = next.start + next.length := by
  have here : (current, next).1.start = current.start ∧ (current, next).1.length ≤ current.length ∧ (current, next).1.Right reaches all off ∧ (current, next).2.Right reaches all off ∧
      (current, next).1.start + (current, next).1.length = (current, next).2.start ∧ (current, next).2.start + (current, next).2.length = next.start + next.length := ⟨rfl, Nat.le_refl _, hc, hn, hs, rfl⟩
  have ⟨_, n2, n3⟩ := hn.size.resolve_left (by omega)
  unfold fizzle
  dsimp only
  split
  · exact here
  · next hg =>
    have ⟨r1, r2, r3, r4, r5⟩ := moveLeft_spec hreach hw (current := current.start) (next.start - maxDistance) current.length current.length next hs n2 n3
    generalize moveLeft window (next.start - maxDistance) current.length current.length next = both at *
    obtain ⟨length, moved⟩ := both
    dsimp only at r1 r2 r3 r4 r5 ⊢
    split
    · exact here
    · next hl =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hl
      exact ⟨rfl, r1, ⟨.inl (Nat.not_lt.1 hl.2)⟩, ⟨.inr ⟨by dsimp only; omega, r4, r5⟩⟩, r2, r3⟩

/-! ## A step -/

/-- `emit_match` writes the bytes of a match, or its one byte, or nothing. -/
theorem emit_good (hr : 30 ≤ rules.distanceCodes) {s : State} (h : s.Good rules reaches head old all) (ho : s.isOpen = false) (low : s.start ≤ 65274) (hoff : Window all off s.window s.start s.ahead) {m : Match}
    (hm : m.Right reaches all off) (hs : m.start = s.start) (hl : m.length ≤ s.ahead) :
    (s.emit m).Good rules reaches head old all ∧ (s.emit m).isOpen = false ∧ (s.emit m).ahead = s.ahead - m.length ∧ (s.emit m).start = s.start + m.length := by
  obtain ⟨off', hw, hsent, hwait⟩ := h.is
  -- The window can only begin at one place of the input.
  have same : off' = off := by have := hw.read; have := hoff.read; omega
  subst same
  have read := hw.read
  have fits := hw.fits
  have most := hm.most
  unfold State.emit
  dsimp only
  by_cases h0 : m.length = 0
  · rw [ite_eq_left h0]
    exact ⟨h, ho, by omega, by omega⟩
  · rw [ite_eq_right h0]
    rw [ho, show off' + s.start - false.toNat = off' + s.start from rfl] at hsent
    have hw' : Window all off' s.window (s.start + m.length) (s.ahead - m.length) := ⟨hw.size, by omega, fun i hi => hw.same i (by omega), by omega, by omega⟩
    -- With one more symbol, and with a block when there are enough.
    have go : ∀ (symbol : Symbol), Sent rules reaches head old all off' (off' + (s.start + m.length)) s.blockStart (s.symbols.push symbol) s.out s.given →
        (State.flushFull { s with start := s.start + m.length, ahead := s.ahead - m.length, symbols := s.symbols.push symbol }).Good rules reaches head old all ∧
        (State.flushFull { s with start := s.start + m.length, ahead := s.ahead - m.length, symbols := s.symbols.push symbol }).isOpen = false ∧
        (State.flushFull { s with start := s.start + m.length, ahead := s.ahead - m.length, symbols := s.symbols.push symbol }).ahead = s.ahead - m.length ∧
        (State.flushFull { s with start := s.start + m.length, ahead := s.ahead - m.length, symbols := s.symbols.push symbol }).start = s.start + m.length := by
      intro symbol sent'
      obtain ⟨symbols, blockStart, out, gone, room, h1, h2⟩ := flushFull_spec hr (s := { s with start := s.start + m.length, ahead := s.ahead - m.length, symbols := s.symbols.push symbol }) hw' sent'
      rw [h1]
      refine ⟨⟨off', hw', ?_, ?_⟩, ho, rfl, rfl⟩
      · show Sent rules reaches head old all off' (off' + (s.start + m.length) - s.isOpen.toNat) blockStart symbols out gone
        rw [ho]; exact h2
      · refine ⟨fun hopen => ?_, fun hl => ?_⟩
        · have : s.isOpen = true := hopen
          rw [ho] at this; cases this
        · have := (hwait.found hl).1
          rw [ho] at this; cases this
    split
    · next h4 =>
      have h1 : m.length = 1 := by rcases hm.size with h | h <;> omega
      refine go (.literal s.window[s.start]!) (hsent.more (by omega) fun hs => ?_)
      have := Adds_literal hs (by omega) (b := s.window[s.start]!) (hw.same _ (by omega))
      rwa [h1, ← Nat.add_assoc]
    · next h4 =>
      have ⟨_, _, hm⟩ := hm.size.resolve_left (by omega)
      have hm := hm (by omega)
      rw [hs] at hm
      refine go (.copy m.length m.distance) (hsent.more (by omega) fun hs => ?_)
      have := Adds_copy hs hm
      rwa [← Nat.add_assoc]

/-- `insert_match` changes the chains and nothing else. -/
theorem insertMatch_same (c : Config) (s : State) (m : Match) : ∃ chains, s.insertMatch c m = { s with chains } := by
  unfold State.insertMatch
  dsimp only
  split
  · exact ⟨s.chains, rfl⟩
  · split <;> exact ⟨_, rfl⟩

/-- The next match of a step, when there is one: it is for the string where the next step begins, which has enough input behind it. -/
def Match.IsNext (reaches : Nat → Nat → Bool) (all : ByteArray) (s : State) (next : Match) : Prop :=
  next.length ≠ 0 → 262 ≤ s.ahead ∧ next.start = s.start ∧ ∀ off, Window all off s.window s.start s.ahead → next.Right reaches all off

/-- What a step begins with is the match of the string at `strstart`. -/
theorem current_spec (hreach : ReachesAll reaches) (c : Config) {s : State} (hw : Window all off s.window s.start s.ahead) (ha : 1 ≤ s.ahead) {next : Match} (hn : next.IsNext reaches all s) :
    ∃ chains current, s.current c next = ({ s with chains }, current) ∧ current.start = s.start ∧ current.length ≠ 0 ∧ current.length ≤ s.ahead ∧ next.length ≤ current.length ∧ current.Right reaches all off := by
  unfold State.current
  split
  · next h0 =>
    have ⟨n1, n2, n3⟩ := hn (by omega)
    have := (n3 off hw).most
    exact ⟨s.chains, next, rfl, n2, by omega, by omega, Nat.le_refl _, n3 off hw⟩
  · split
    · next h4 =>
      obtain ⟨chains, f1, f2, f3, f4, f5⟩ := find_spec hreach hw c s.start
      exact ⟨chains, _, by rw [← f1], f2, f3, by omega, by omega, f5⟩
    · exact ⟨s.chains, _, rfl, rfl, (by decide : 1 ≠ 0), ha, by omega, ⟨.inl (Nat.le_refl _)⟩⟩

/-- What it looks ahead at begins where that one ends. -/
theorem lookAhead_spec (hreach : ReachesAll reaches) (c : Config) {s : State} (hw : Window all off s.window s.start s.ahead) {current : Match} (h0 : current.length ≠ 0) (hc : current.Right reaches all off) :
    ∃ chains current' next', s.lookAhead c current = ({ s with chains }, current', next') ∧ current'.start = current.start ∧ current'.length ≤ current.length ∧ current'.Right reaches all off ∧ next'.length ≤ 258 ∧
      (next'.length ≠ 0 → 262 < s.ahead ∧ next'.Right reaches all off ∧ current'.start + current'.length = next'.start) ∧ (current'.length = 0 → current.length < next'.length) := by
  have w3 : minLookahead = 262 := rfl
  unfold State.lookAhead
  dsimp only
  split
  · next hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨chains, f1, f2, f3, _, f4⟩ := find_spec hreach hw c (current.start + current.length)
    rw [f1]
    generalize (s.find c (current.start + current.length)).2 = found at *
    by_cases h4 : found.length < 4
    · rw [ite_eq_left h4]
      exact ⟨chains, current, _, rfl, rfl, Nat.le_refl _, hc, f4.most, fun _ => ⟨by omega, f4, f2.symm⟩, fun h => absurd h h0⟩
    · rw [ite_eq_right h4]
      have ⟨g1, g2, g3, g4, g5, g6⟩ := fizzle_spec hreach hw hc f4 (by omega) f2.symm
      dsimp only
      generalize fizzle s.window current found = both at *
      exact ⟨chains, both.1, both.2, rfl, g1, g2, g3, g4.most, fun _ => ⟨by omega, g4, g5⟩, fun h => by omega⟩
  · exact ⟨s.chains, current, {}, rfl, rfl, Nat.le_refl _, hc, Nat.zero_le _, fun h => absurd rfl h, fun h => absurd h h0⟩

/-- spec 062 FR17: a step of `deflate_medium` loses no byte. It writes something, or else the next match has taken all that it had and is longer than the one that it began with. -/
theorem mediumStep_good (hr : 30 ≤ rules.distanceCodes) (hreach : ReachesAll reaches) (c : Config) {s : State} (h : s.Good rules reaches head old all) (ho : s.isOpen = false) (ha : 1 ≤ s.ahead) (low : s.start ≤ 65274)
    {next : Match} (hn : next.IsNext reaches all s) :
    (s.mediumStep c next).1.Good rules reaches head old all ∧ (s.mediumStep c next).1.isOpen = false ∧ (s.mediumStep c next).2.IsNext reaches all (s.mediumStep c next).1 ∧ (s.mediumStep c next).2.length ≤ 258 ∧
      ((s.mediumStep c next).1.ahead < s.ahead ∨ (s.mediumStep c next).1.ahead = s.ahead ∧ (s.mediumStep c next).1.out = s.out ∧ (s.mediumStep c next).1.room = s.room ∧ next.length < (s.mediumStep c next).2.length) := by
  obtain ⟨off, hw, _⟩ := h.is
  have read := hw.read
  have w3 : minLookahead = 262 := rfl
  obtain ⟨chains₁, current, hcur, k1, k2, k3, k4, k5⟩ := current_spec hreach c hw ha hn
  obtain ⟨chains₂, hins⟩ := insertMatch_same c { s with chains := chains₁ } current
  obtain ⟨chains₃, current', next', hahead, l1, l2, l3, l4, l5, l6⟩ := lookAhead_spec hreach c (s := { s with chains := chains₂ }) hw k2 k5
  have ⟨e1, e2, e3, e4⟩ := emit_good hr (h.with_chains chains₃) ho low hw l3 (l1.trans k1) (by dsimp only; omega)
  -- Nothing left of the first match changes nothing.
  have e5 : current'.length = 0 → ({ s with chains := chains₃ } : State).emit current' = { s with chains := chains₃ } := fun h0 => by unfold State.emit; dsimp only; rw [ite_eq_left h0]
  dsimp only at e3 e4 l5
  unfold State.mediumStep
  rw [hcur]
  dsimp only
  rw [hins]
  dsimp only
  rw [hahead]
  dsimp only
  generalize ({ s with chains := chains₃ } : State).emit current' = after at *
  refine ⟨e1, e2, fun hnext => ?_, ?_, ?_⟩
  · by_cases hl : after.ahead < minLookahead
    · rw [ite_eq_left hl] at hnext; exact absurd rfl hnext
    · rw [ite_eq_right hl] at hnext ⊢
      obtain ⟨m1, m2, m3⟩ := l5 hnext
      refine ⟨by omega, by rw [e4, ← m3, l1, k1], fun off' hw' => ?_⟩
      have : off' = off := by have := hw'.read; omega
      subst this
      exact m2
  · split
    · exact Nat.zero_le _
    · exact l4
  · by_cases h0 : current'.length = 0
    · have more := l6 h0
      have ⟨m1, _, _⟩ := l5 (by omega)
      have e5 := e5 h0
      subst e5
      refine .inr ⟨rfl, rfl, rfl, ?_⟩
      rw [ite_eq_right (by dsimp only; omega)]
      omega
    · exact .inl (by omega)

/-- spec 062 FR17: the loop of `deflate_medium` loses no byte. It has read all of the input unless there is no more room for the output, and at the end of the input it has nothing left. -/
theorem medium_good (hr : 30 ≤ rules.distanceCodes) (hreach : ReachesAll reaches) (c : Config) (input : ByteArray) (isLast : Bool) : ∀ (fuel pos : Nat) (all : ByteArray) (s : State) (next : Match),
    s.Good rules reaches head old all → s.isOpen = false → next.IsNext reaches all s → next.length ≤ 258 → pos ≤ input.size → 259 * (s.ahead + (input.size - pos)) + (258 - next.length) < fuel →
    let r := medium c input isLast fuel pos s next
    pos ≤ r.1 ∧ r.1 ≤ input.size ∧ r.2.Good rules reaches head old (all ++ input.extract pos r.1) ∧ r.2.isOpen = false ∧ (r.2.room ≠ 0 → r.1 = input.size ∧ (isLast = true → r.2.ahead = 0)) ∧
      (r.2.ahead + (input.size - r.1) < s.ahead + (input.size - pos) ∨ r.2.ahead + (input.size - r.1) = s.ahead + (input.size - pos) ∧ r.2.out = s.out ∧ r.2.room = s.room)
  | 0, _, _, _, _, _, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, pos, all, s, next, h, ho, hn, h258, hp, hf => by
    have w3 : minLookahead = 262 := rfl
    obtain ⟨pos₁, s₁, value, p1, p2, good, o1, _, o3, count, ends, low, open_, still⟩ := filled_good c input h hp
    -- When the window was filled there is no next match.
    have next₁ : next.IsNext reaches (all ++ input.extract pos pos₁) s₁ := fun h0 => by
      have ⟨n1, n2, n3⟩ := hn h0
      obtain ⟨q1, q2⟩ := still n1
      subst q1 q2
      rw [ByteArray.extract_same, ByteArray.append_empty]
      exact ⟨n1, n2, n3⟩
    unfold medium
    rw [value]
    dsimp only
    split
    · next hs =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
      have all_ : pos₁ = input.size := ends (by omega)
      have none : isLast = true → s₁.ahead = 0 := fun hl => hs.resolve_left fun h => by rw [hl] at h; cases h.2
      exact ⟨p1, p2, good, open_.trans ho, fun _ => ⟨all_, none⟩, .inr ⟨count, o1, o3⟩⟩
    · next hs =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hs
      have ⟨g1, g2, g3, g4, g5⟩ := mediumStep_good hr hreach c good (open_.trans ho) (by omega) low next₁
      generalize s₁.mediumStep c next = both at *
      obtain ⟨s₂, next₂⟩ := both
      dsimp only at g1 g2 g3 g4 g5 ⊢
      split
      · next h0 => exact ⟨p1, p2, g1, g2, fun h => absurd h0 h, g5.imp (fun h => by dsimp only; omega) fun ⟨a, b, d, _⟩ => ⟨by dsimp only; omega, b.trans o1, d.trans o3⟩⟩
      · next h0 =>
        have ⟨r1, r2, r3, r4, r5, r6⟩ := medium_good hr hreach c input isLast fuel pos₁ _ _ next₂ g1 g2 g3 g4 p2 (by omega)
        refine ⟨by omega, r2, ?_, r4, r5, ?_⟩
        · rwa [ByteArray.append_assoc, extract_two _ p1 r1] at r3
        · rcases g5 with g5 | ⟨a, b, d, _⟩
          · exact .inl (by omega)
          · exact r6.imp (fun h => by omega) fun ⟨x, y, z⟩ => ⟨by omega, (y.trans b).trans o1, (z.trans d).trans o3⟩

end Compression.Encoders.Zlib
