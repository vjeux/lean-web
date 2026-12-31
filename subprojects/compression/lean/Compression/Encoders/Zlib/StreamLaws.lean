import Compression.Encoders.Zlib.MediumLaws
import Compression.Encoders.Zlib.Stream

/-!
# Every call of zlib keeps the stream right (`deflate`)

However much room each call has, and in however many calls the input comes: what has come out so far, with what still waits, is the beginning of one stream for all of the input that has been read. A call with room gets further, so whoever calls until
nothing is left has a stream that decodes to the input.
-/

namespace Compression.Encoders.Zlib

open Compression.Deflate (Rules)

variable {rules : Rules} {reaches : Nat → Nat → Bool} {head : List Bool} {old all : ByteArray}

/-! ## What waits comes out -/

theorem State.Good.give {s : State} (h : s.Good rules reaches head old all) : s.give.Good rules reaches head old all := by
  obtain ⟨off, hw, hsent, hwait⟩ := h.is
  exact ⟨off, hw, hsent.give (Nat.min_le_right _ _), hwait⟩

/-- When there is room left, nothing waits. -/
theorem give_all {s : State} (h : s.give.room ≠ 0) : s.give.out.bytes.size = 0 := by
  unfold State.give at h ⊢
  dsimp only at h ⊢
  rw [ByteArray.size_extract]
  omega

/-- What came out in one call is what came out before the next one. -/
theorem State.Good.next {s : State} (h : s.Good rules reaches head old all) (room : Nat) : ({ s with given := .empty, room } : State).Good rules reaches head (old ++ s.given) all := by
  obtain ⟨off, hw, ⟨r, begun, first, h1, h2, h3, h4, h5⟩, hwait⟩ := h.is
  exact ⟨off, hw, ⟨r, begun, first, h1, h2, by rw [ByteArray.append_empty]; exact h3, h4, h5⟩, hwait⟩

theorem Whole.next {tail : List Bool} {out : Bits} {gone : ByteArray} (h : Whole rules reaches head old all tail out gone) : Whole rules reaches head (old ++ gone) all tail out .empty := by
  obtain ⟨body, n, h1, h2, h3⟩ := h.whole
  exact ⟨h.right, h.valid, body, n, by rw [ByteArray.append_empty]; exact h1, h2, h3⟩

/-- What is written behind the blocks. -/
theorem Whole.put {out : Bits} {gone : ByteArray} (h : Whole rules reaches head old all [] out gone) (bytes : ByteArray) :
    Whole rules reaches head old all (bytesBits bytes) { out with bytes := out.bytes ++ bytes } gone := by
  obtain ⟨body, n, h1, h2, h3⟩ := h.whole
  refine ⟨⟨h.right.few, h.right.small⟩, h.valid, body, n, ?_, h2, h3⟩
  rw [Bits.list_append h.valid, ← List.append_assoc, h1, List.append_nil]

/-! ## Between two calls -/

/-- A state in which nothing has been read or written. -/
structure State.IsNew (s : State) : Prop where
  window : s.window.size = 65552
  start : s.start = 0
  ahead : s.ahead = 0
  blockStart : s.blockStart = 0
  length : s.length = 2
  isOpen : s.isOpen = false
  symbols : s.symbols = #[]
  out : s.out = {}

theorem State.IsNew.give {s : State} (h : s.IsNew) : s.give.IsNew ∧ s.give.given = s.given ∧ s.give.room = s.room := by
  have none : (ByteArray.empty.extract 0 0) = .empty := ByteArray.extract_same
  have size : s.out.bytes.size = 0 := by rw [h.out]; rfl
  unfold State.give
  dsimp only
  rw [size, Nat.min_zero, h.out, none, ByteArray.append_empty]
  exact ⟨⟨h.window, h.start, h.ahead, h.blockStart, h.length, h.isOpen, h.symbols, rfl⟩, rfl, rfl⟩

/-- With a header a stream has begun. -/
theorem State.IsNew.begin {s : State} (h : s.IsNew) (hg : old ++ s.given = .empty) (header : ByteArray) :
    ({ s with out := { s.out with bytes := s.out.bytes ++ header } } : State).Good rules reaches (bytesBits header) old .empty := by
  have r : ∀ bytes : ByteArray, ({ bytes, buffer := 0, valid := 0 } : Bits).Right := fun _ => ⟨(by decide : 0 < 8), (by decide : 0 < 2 ^ 0)⟩
  refine ⟨0, ⟨h.window, by dsimp only; rw [h.start, h.ahead]; rfl, fun i hi => ?_, ?_, ?_⟩, ⟨?_, 0, [], ?_, Nat.zero_le _, ?_, .nil, ?_⟩, ⟨fun ho => ?_, fun hl => ?_⟩⟩
  · dsimp only at hi; rw [h.start, h.ahead] at hi; omega
  · dsimp only; rw [h.start, h.ahead]; decide
  · dsimp only; rw [h.start]; decide
  · dsimp only; rw [h.out]; exact r _
  · dsimp only; rw [h.blockStart]; rfl
  · dsimp only
    rw [hg, h.out]
    show bytesBits .empty ++ Bits.list { bytes := .empty ++ header } = _
    rw [ByteArray.empty_append]
    rfl
  · dsimp only
    rw [h.symbols, h.start, h.isOpen]
    exact .nil
  · dsimp only at ho; rw [h.isOpen] at ho; cases ho
  · dsimp only at hl; rw [h.length] at hl; exact absurd hl (by decide)

/-- The checksum of a format for some bytes. -/
def checkOf : StreamFormat → ByteArray → UInt32
  | .gzip, all => Crc32.of all
  | .deflate, all => Adler32.of all
  | .deflateRaw, _ => 1

/-- What a stream is for the input `all`, when `old` came out before the last call and `s.state.given` in it: it has not begun, or blocks are being written, or the last block has been and only the trailer is missing, or nothing is. -/
structure Stream.Good (rules : Rules) (reaches : Nat → Nat → Bool) (old all : ByteArray) (s : Stream) : Prop where
  check : s.check = checkOf s.format all
  total : s.total = all.size
  phase : match s.status with
    | .init => all = .empty ∧ old ++ s.state.given = .empty ∧ s.isClosed = decide (s.format = .deflateRaw) ∧ s.state.IsNew
    | .busy => s.isClosed = decide (s.format = .deflateRaw) ∧ s.state.Good rules reaches (bytesBits (headerOf s.level s.format)) old all ∧ (s.config.isMedium = true → s.state.isOpen = false)
    | .finish => s.state.ahead = 0 ∧ Whole rules reaches (bytesBits (headerOf s.level s.format)) old all
        (if s.isClosed then bytesBits (trailerOf (checkOf s.format all) all.size s.format) else []) s.state.out s.state.given

theorem isLess_iff {a b : Nat × Nat} : IsLess a b ↔ a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2 := Prod.lex_def

/-- What has been read is counted. -/
theorem read_check {s : Stream} (hc : s.check = checkOf s.format all) (ht : s.total = all.size) (bytes : ByteArray) :
    (s.read bytes).check = checkOf s.format (all ++ bytes) ∧ (s.read bytes).total = (all ++ bytes).size := by
  unfold Stream.read
  dsimp only
  rw [ht, hc, ByteArray.size_append]
  refine ⟨?_, rfl⟩
  cases s.format with
  | gzip => dsimp only [checkOf]; rw [Crc32.of_eq, Crc32.of_eq, Crc32.update_append]
  | deflate => dsimp only [checkOf]; rw [Adler32.of_eq, Adler32.of_eq, Adler32.update_append]
  | deflateRaw => rfl

/-! ## A call -/

/-- What a call of a stream gives: the stream for the input as far as it has been read. With a full room there is less to do than before, and with some room left all of the input has been read, and at the end the whole stream has come out. -/
structure IsCall (rules : Rules) (reaches : Nat → Nat → Bool) (old all : ByteArray) (s : Stream) (input : ByteArray) (pos : Nat) (isLast : Bool) (r : Called) : Prop where
  low : pos ≤ r.pos
  high : r.pos ≤ input.size
  good : r.stream.Good rules reaches (old ++ s.state.given) (all ++ input.extract pos r.pos)
  format : r.stream.format = s.format ∧ r.stream.level = s.level
  finish : r.stream.status = .finish → isLast = true ∧ input.size ≤ r.pos
  full : r.stream.state.room = 0 → IsLess (r.stream.left input r.pos) (s.left input pos)
  rest : r.stream.state.room ≠ 0 → r.pos = input.size ∧ (isLast = true → r.says = .streamEnd)
  ends : r.says = .streamEnd → r.stream.status = .finish ∧ r.stream.isClosed = true ∧ r.stream.state.out.bytes.size = 0

theorem header_whole (level : Nat) (format : StreamFormat) : (bytesBits (headerOf level format)).length % 8 = 0 := by rw [bytesBits_length]; omega

/-- `Stream.close` for a stream whose last block has been written, and has come out. -/
theorem close_good {s : Stream} (h : s.Good rules reaches old all) (hs : s.status = .finish) (h0 : s.state.out.bytes.size = 0) (pos : Nat) :
    let r := s.close pos true
    r.pos = pos ∧ r.stream.Good rules reaches old all ∧ (r.stream.format = s.format ∧ r.stream.level = s.level) ∧ r.stream.status = .finish ∧ r.stream.isClosed = true ∧ r.stream.state.ahead = s.state.ahead ∧
      (r.stream.state.room ≠ 0 → r.says = .streamEnd) ∧ (r.says = .streamEnd → r.stream.state.out.bytes.size = 0) ∧ (s.isClosed = true → r.stream.state.room = s.state.room) := by
  unfold Stream.close
  rw [ite_eq_right (by decide)]
  by_cases hc : s.isClosed = true
  · rw [ite_eq_left hc]
    exact ⟨rfl, h, ⟨rfl, rfl⟩, hs, hc, rfl, fun _ => rfl, fun _ => h0, fun _ => rfl⟩
  · rw [ite_eq_right hc]
    have phase := h.phase
    rw [hs] at phase
    dsimp only at phase
    rw [ite_eq_right hc] at phase
    obtain ⟨a0, whole⟩ := phase
    refine ⟨rfl, ⟨h.check, h.total, ?_⟩, ⟨rfl, rfl⟩, hs, rfl, rfl, fun hr => ?_, fun hr => ?_, fun h => absurd h hc⟩
    · show match s.status with | .init => _ | .busy => _ | .finish => _
      rw [hs]
      refine ⟨a0, ?_⟩
      rw [ite_eq_left rfl, h.check, h.total]
      exact (whole.put _).give (Nat.min_le_right _ _)
    · have none := give_all (s := { s.state with out := { s.state.out with bytes := s.state.out.bytes ++ trailerOf s.check s.total s.format } }) hr
      exact ite_eq_right (by rw [Decidable.not_not]; exact none)
    · refine Decidable.byContradiction fun hn => ?_
      dsimp only at hr
      rw [ite_eq_left hn] at hr
      cases hr

/-! ### How a call begins -/

/-- What waits comes out first. When there is still room behind it, nothing waits any more. -/
theorem call_good {s : Stream} (h : s.Good rules reaches old all) (isLast : Bool) (room : Nat) :
    (s.call isLast room).Good rules reaches (old ++ s.state.given) all ∧ ((s.call isLast room).format = s.format ∧ (s.call isLast room).level = s.level) ∧ (s.call isLast room).status = s.status ∧
      (s.call isLast room).isClosed = s.isClosed ∧ (s.call isLast room).state.ahead = s.state.ahead ∧
      (s.call isLast room).state.out.bytes.size = s.state.out.bytes.size - min room s.state.out.bytes.size ∧ (s.call isLast room).state.room = room - min room s.state.out.bytes.size := by
  refine ⟨⟨h.check, h.total, ?_⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, rfl⟩
  · have phase := h.phase
    show match s.status with | .init => _ | .busy => _ | .finish => _
    cases hs : s.status with
    | init =>
      rw [hs] at phase
      obtain ⟨p1, p2, p3, p4⟩ := phase
      have new : ({ s.state with given := .empty, room } : State).IsNew := ⟨p4.window, p4.start, p4.ahead, p4.blockStart, p4.length, p4.isOpen, p4.symbols, p4.out⟩
      have ⟨n1, n2, _⟩ := new.give
      refine ⟨p1, ?_, p3, n1⟩
      show old ++ s.state.given ++ (State.give _).given = _
      rw [n2, p2]
      rfl
    | busy =>
      rw [hs] at phase
      exact ⟨phase.1, (phase.2.1.next room).give, phase.2.2⟩
    | finish =>
      rw [hs] at phase
      exact ⟨phase.1, phase.2.next.give (Nat.min_le_right _ _)⟩
  · show (s.state.out.bytes.extract (min room s.state.out.bytes.size) s.state.out.bytes.size).size = _
    rw [ByteArray.size_extract, Nat.min_self]

/-- `lastFlush` says nothing about the stream. -/
theorem flush_good {s : Stream} (h : s.Good rules reaches old all) (lastFlush : Int) : ({ s with lastFlush } : Stream).Good rules reaches old all := ⟨h.check, h.total, h.phase⟩

/-- With the header a stream has begun. -/
theorem header_good {s : Stream} (h : s.Good rules reaches old all) :
    s.header.Good rules reaches old all ∧ (s.header.format = s.format ∧ s.header.level = s.level) ∧ s.header.status ≠ .init ∧ s.header.isClosed = s.isClosed ∧ s.header.state.ahead = s.state.ahead ∧
      (s.status ≠ .init → s.header = s) ∧ (s.header.state.room ≠ 0 → s.state.out.bytes.size = 0 → s.header.state.out.bytes.size = 0) := by
  unfold Stream.header
  by_cases hs : s.status = .init
  · rw [ite_eq_left hs]
    have phase := h.phase
    rw [hs] at phase
    obtain ⟨p1, p2, p3, p4⟩ := phase
    subst p1
    refine ⟨⟨h.check, h.total, p3, (p4.begin p2 (headerOf s.level s.format)).give, fun _ => p4.isOpen⟩, ⟨rfl, rfl⟩, (nofun : Status.busy ≠ Status.init), rfl, rfl, fun h => absurd hs h, fun hr _ => ?_⟩
    exact give_all (s := { s.state with out := { s.state.out with bytes := s.state.out.bytes ++ headerOf s.level s.format } }) hr
  · rw [ite_eq_right hs]
    exact ⟨h, ⟨rfl, rfl⟩, hs, rfl, rfl, fun _ => rfl, fun _ h => h⟩

/-! ### The blocks of a call -/

/-- Whichever function the level has, no byte is lost. -/
theorem search_good (hr : 30 ≤ rules.distanceCodes) (hreach : ReachesAll reaches) (c : Config) (input : ByteArray) (isLast : Bool) {pos : Nat} {s : State} (h : s.Good rules reaches head old all)
    (ho : c.isMedium = true → s.isOpen = false) (hp : pos ≤ input.size) :
    let r := search c input isLast pos s
    pos ≤ r.1 ∧ r.1 ≤ input.size ∧ r.2.Good rules reaches head old (all ++ input.extract pos r.1) ∧ (c.isMedium = true → r.2.isOpen = false) ∧ (r.2.room ≠ 0 → r.1 = input.size ∧ (isLast = true → r.2.ahead = 0)) ∧
      (r.2.ahead + (input.size - r.1) < s.ahead + (input.size - pos) ∨ r.2.ahead + (input.size - r.1) = s.ahead + (input.size - pos) ∧ r.2.out = s.out ∧ r.2.room = s.room) := by
  unfold search
  dsimp only
  split
  · next hm =>
    have ⟨r1, r2, r3, r4, r5, r6⟩ := medium_good hr hreach c input isLast (259 * (s.ahead + (input.size - pos)) + 259) pos all s {} h (ho hm) (fun h => absurd rfl h) (Nat.zero_le _) hp (by dsimp only; omega)
    exact ⟨r1, r2, r3, fun _ => r4, r5, r6⟩
  · next hm =>
    have ⟨r1, r2, r3, r4, r5⟩ := slow_good hr hreach c input isLast (s.ahead + (input.size - pos) + 1) pos all s h hp (Nat.lt_succ_self _)
    exact ⟨r1, r2, r3, fun h => absurd h hm, r4, r5.imp_right fun ⟨a, _, _, b, _, d⟩ => ⟨a, b, d⟩⟩

/-- A stream in the middle of its blocks. -/
theorem blocks_good (hr : 30 ≤ rules.distanceCodes) (hreach : ReachesAll reaches) {s : Stream} (h : s.Good rules reaches old all) (hs : s.status = .busy) (input : ByteArray) {pos : Nat} (hp : pos ≤ input.size)
    (isLast : Bool) :
    let r := s.blocks input pos isLast
    pos ≤ r.1 ∧ r.1 ≤ input.size ∧ r.2.Good rules reaches old (all ++ input.extract pos r.1) ∧ (r.2.format = s.format ∧ r.2.level = s.level) ∧ r.2.isClosed = s.isClosed ∧
      (r.2.status = .busy ∧ (r.2.state.room ≠ 0 → r.1 = input.size ∧ isLast = false) ∧
          (r.2.state.ahead + (input.size - r.1) < s.state.ahead + (input.size - pos) ∨
            r.2.state.ahead + (input.size - r.1) = s.state.ahead + (input.size - pos) ∧ r.2.state.out = s.state.out ∧ r.2.state.room = s.state.room) ∨
        r.2.status = .finish ∧ isLast = true ∧ r.1 = input.size ∧ r.2.state.ahead = 0 ∧ (r.2.state.room ≠ 0 → r.2.state.out.bytes.size = 0)) := by
  have phase := h.phase
  rw [hs] at phase
  obtain ⟨p1, p2, p3⟩ := phase
  have ⟨r1, r2, r3, r0, r4, r5⟩ := search_good hr hreach s.config input isLast p2 p3 hp
  unfold Stream.blocks
  generalize search s.config input isLast pos s.state = both at *
  obtain ⟨pos', state⟩ := both
  dsimp only at r1 r2 r3 r0 r4 r5 ⊢
  have ⟨c1, c2⟩ := read_check h.check h.total (input.extract pos pos')
  split
  · next hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨hl, hroom⟩ := hl
    have ⟨e1, e2⟩ := r4 hroom
    have ⟨f1, f2⟩ := finish_spec hr (header_whole s.level s.format) r3 (e2 hl)
    refine ⟨r1, r2, ⟨c1, c2, f2, ?_⟩, ⟨rfl, rfl⟩, rfl, .inr ⟨rfl, hl, e1, f2, fun hroom => give_all hroom⟩⟩
    show Whole rules reaches (bytesBits (headerOf s.level s.format)) old (all ++ input.extract pos pos')
      (if s.isClosed then bytesBits (trailerOf (checkOf s.format (all ++ input.extract pos pos')) (all ++ input.extract pos pos').size s.format) else []) state.finish.out state.finish.given
    by_cases hf : s.format = .deflateRaw
    · have : (if s.isClosed then bytesBits (trailerOf (checkOf s.format (all ++ input.extract pos pos')) (all ++ input.extract pos pos').size s.format) else []) = [] := by
        rw [hf]; split <;> rfl
      rw [this]
      exact f1
    · rw [p1, ite_eq_right (by simpa using hf)]
      exact f1
  · next hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    refine ⟨r1, r2, ⟨c1, c2, ?_⟩, ⟨rfl, rfl⟩, rfl, .inl ⟨hs, fun hroom => ⟨(r4 hroom).1, ?_⟩, r5⟩⟩
    · show match s.status with | .init => _ | .busy => _ | .finish => _
      rw [hs]
      exact ⟨p1, r3, r0⟩
    · cases isLast with
      | false => rfl
      | true => exact absurd ⟨rfl, hroom⟩ hl

/-! ### The whole call -/

theorem left_first (s : Stream) (input : ByteArray) (pos : Nat) :
    (s.left input pos).1 = input.size - pos + s.state.ahead + (match s.status with | .init => 2 | .busy => 1 | .finish => 0) + (if s.isClosed then 0 else 1) := rfl

/-- spec 062 FR17: a call of `deflate` with any room keeps the stream right, and gets further. -/
theorem deflate_good (hr : 30 ≤ rules.distanceCodes) (hreach : ReachesAll reaches) {s : Stream} (h : s.Good rules reaches old all) (input : ByteArray) {pos : Nat} (hp : pos ≤ input.size) (isLast : Bool)
    {room : Nat} (h0 : room ≠ 0) (hf : s.status = .finish → isLast = true ∧ input.size ≤ pos) : IsCall rules reaches old all s input pos isLast (s.deflate input pos isLast room) := by
  have ⟨c1, c2, c3, c4, c5, c6, c7⟩ := call_good h isLast room
  -- A stream that is no further, for the input that it had.
  have here : ∀ {s' : Stream}, s'.Good rules reaches (old ++ s.state.given) all → s'.Good rules reaches (old ++ s.state.given) (all ++ input.extract pos pos) := fun h => by
    rwa [ByteArray.extract_same, ByteArray.append_empty]
  -- `last_flush` is nothing that anybody asks for.
  have mark : ∀ {s' : Stream} {all' : ByteArray}, s'.Good rules reaches (old ++ s.state.given) all' → (if s'.state.room = 0 then { s' with lastFlush := -1 } else s' : Stream).Good rules reaches (old ++ s.state.given) all' ∧
      (if s'.state.room = 0 then { s' with lastFlush := -1 } else s' : Stream).state = s'.state ∧ (if s'.state.room = 0 then { s' with lastFlush := -1 } else s' : Stream).status = s'.status ∧
      (if s'.state.room = 0 then { s' with lastFlush := -1 } else s' : Stream).isClosed = s'.isClosed ∧ (if s'.state.room = 0 then { s' with lastFlush := -1 } else s' : Stream).format = s'.format ∧
      (if s'.state.room = 0 then { s' with lastFlush := -1 } else s' : Stream).level = s'.level := fun {s'} {all'} h => by
    split
    · exact ⟨flush_good h _, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨h, rfl, rfl, rfl, rfl, rfl⟩
  have same : ∀ {s' : Stream} (pos' : Nat), (if s'.state.room = 0 then { s' with lastFlush := -1 } else s' : Stream).left input pos' = s'.left input pos' := fun {s'} pos' => by split <;> rfl
  unfold Stream.deflate
  dsimp only
  split
  · -- What waited has filled the room.
    next hb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hb1, hb2⟩ := hb
    have ⟨m1, m2, m3, m4, m5, m6⟩ := mark c1
    refine ⟨Nat.le_refl _, hp, here m1, ⟨by dsimp only; rw [m5]; exact c2.1, by dsimp only; rw [m6]; exact c2.2⟩, fun hs => ?_, fun _ => ?_, fun hr' => ?_, nofun⟩
    · dsimp only at hs; rw [m3, c3] at hs; exact hf hs
    · dsimp only
      rw [same]
      refine isLess_iff.2 (.inr ⟨?_, ?_⟩)
      · rw [left_first, left_first, c3, c4, c5]
      · show (s.call isLast room).state.out.bytes.size < s.state.out.bytes.size
        rw [c6]; omega
    · dsimp only at hr'; rw [m2] at hr'; exact absurd hb2 hr'
  next hb =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  -- Nothing waits any more, and there is room.
  have room1 : (s.call isLast room).state.room ≠ 0 := by rw [c7]; rw [c7] at hb; omega
  have none1 : (s.call isLast room).state.out.bytes.size = 0 := by rw [c6]; rw [c7] at room1; omega
  split
  · next hq =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hq
    obtain ⟨⟨⟨_, hq⟩, hl⟩, _⟩ := hq
    refine ⟨Nat.le_refl _, hp, here c1, c2, fun hs => ?_, fun hr' => absurd hr' room1, fun _ => ⟨Nat.le_antisymm hp hq, fun h => ?_⟩, nofun⟩
    · dsimp only at hs; rw [c3] at hs; exact hf hs
    · rw [hl] at h; cases h
  next hq =>
  have ⟨d1, d2, d3, d4, d5, d6, d7⟩ := header_good c1
  -- Without a header the stream is where it was, and there is room.
  have room2 : s.status ≠ .init → (s.call isLast room).header.state.room ≠ 0 := fun hs => by rw [d6 (by rw [c3]; exact hs)]; exact room1
  have before : (s.left input pos).1 = input.size - pos + s.state.ahead + (match s.status with | .init => 2 | .busy => 1 | .finish => 0) + (if s.isClosed then 0 else 1) := rfl
  have form : (s.call isLast room).header.format = s.format ∧ (s.call isLast room).header.level = s.level := ⟨d2.1.trans c2.1, d2.2.trans c2.2⟩
  split
  · -- The header has filled the room.
    next hw =>
    have began : s.status = .init := Decidable.byContradiction fun hs => hw (by rw [d6 (by rw [c3]; exact hs)]; exact none1)
    have full : (s.call isLast room).header.state.room = 0 := Decidable.byContradiction fun hr' => hw (d7 hr' none1)
    have busy : (s.call isLast room).header.status = .busy := by unfold Stream.header; rw [ite_eq_left (c3.trans began)]
    refine ⟨Nat.le_refl _, hp, here (flush_good d1 _), form, fun hs => ?_, fun _ => ?_, fun hr' => absurd full hr', nofun⟩
    · dsimp only at hs; rw [busy] at hs; cases hs
    · refine isLess_iff.2 (.inl ?_)
      rw [before, began]
      show input.size - pos + (s.call isLast room).header.state.ahead + (match (s.call isLast room).header.status with | .init => 2 | .busy => 1 | .finish => 0) + (if (s.call isLast room).header.isClosed then 0 else 1) < _
      rw [busy, d4, c4, d5, c5]
      dsimp only
      omega
  next hw =>
  have hw : (s.call isLast room).header.state.out.bytes.size = 0 := Decidable.not_not.1 hw
  have begun : (s.call isLast room).header.status = .finish → s.status = .finish := fun hs => by
    by_cases hi : s.status = .init
    · have : (s.call isLast room).header.status = .busy := by unfold Stream.header; rw [ite_eq_left (c3.trans hi)]
      rw [hs] at this; cases this
    · rw [← c3, ← d6 (by rw [c3]; exact hi)]; exact hs
  generalize (s.call isLast room).header = s₂ at *
  rw [c4] at d4
  rw [c5] at d5
  split
  · -- Blocks are written.
    next hb2 =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb2
    have busy : s₂.status = .busy := by
      cases hs : s₂.status with
      | init => exact absurd hs d3
      | busy => rfl
      | finish =>
        exfalso
        have a0 : s₂.state.ahead = 0 := by have := d1.phase; rw [hs] at this; exact this.1
        have := (hf (begun hs)).2
        rcases hb2 with (hb2 | hb2) | hb2
        · omega
        · exact hb2 a0
        · exact hb2.2 hs
    have notFinish : s.status ≠ .finish := fun hs => by
      have := d6 (by rw [c3, hs]; nofun)
      rw [this, c3, hs] at busy
      cases busy
    have ⟨b1, b2, b3, b4, b5, b6⟩ := blocks_good hr hreach d1 busy input hp isLast
    generalize s₂.blocks input pos isLast = both at *
    obtain ⟨pos', s₃⟩ := both
    dsimp only at b1 b2 b3 b4 b5 b6 ⊢
    have form₃ : s₃.format = s.format ∧ s₃.level = s.level := ⟨b4.1.trans form.1, b4.2.trans form.2⟩
    have closed₃ : (if s₃.isClosed then 0 else 1 : Nat) = if s.isClosed then 0 else 1 := by rw [b5, d4]
    -- How much there was to do at least, before.
    have before' : input.size - pos + s.state.ahead + 1 + (if s.isClosed then 0 else 1) ≤ (s.left input pos).1 := by
      rw [before]
      cases hs : s.status with
      | init => dsimp only; omega
      | busy => exact Nat.le_refl _
      | finish => exact absurd hs notFinish
    rcases b6 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3, e4, e5⟩
    · -- The input goes on, or the room is full.
      rw [ite_eq_left (by simp [e1])]
      have ⟨m1, m2, m3, m4, m5, m6⟩ := mark b3
      refine ⟨b1, b2, m1, ⟨by dsimp only; rw [m5]; exact form₃.1, by dsimp only; rw [m6]; exact form₃.2⟩, fun hs => ?_, fun hroom => ?_, fun hroom => ?_, nofun⟩
      · dsimp only at hs; rw [m3, e1] at hs; cases hs
      · dsimp only at hroom ⊢
        rw [m2] at hroom
        rw [same]
        refine isLess_iff.2 (.inl ?_)
        rcases e3 with e3 | ⟨e4, _, e5⟩
        · refine Nat.lt_of_lt_of_le ?_ before'
          rw [left_first, e1, closed₃]
          dsimp only
          omega
        · -- With nothing done there is room, or the header has taken it.
          have hi : s.status = .init := Decidable.byContradiction fun hi => room2 hi (e5 ▸ hroom)
          rw [left_first, e1, closed₃, before, hi]
          dsimp only
          omega
      · dsimp only at hroom ⊢
        rw [m2] at hroom
        have ⟨e6, e7⟩ := e2 hroom
        exact ⟨e6, fun h => by rw [e7] at h; cases h⟩
    · -- The last block has been written.
      have less : (s₃.left input pos').1 < (s.left input pos).1 := by
        refine Nat.lt_of_lt_of_le ?_ before'
        rw [left_first, e1, closed₃, e3, e4]
        dsimp only
        omega
      split
      · next hw3 =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw3
        have full : s₃.state.room = 0 := by
          rcases hw3 with hw3 | hw3
          · exact absurd e1 hw3
          · exact hw3.1.2
        have ⟨m1, m2, m3, m4, m5, m6⟩ := mark b3
        refine ⟨b1, b2, m1, ⟨by dsimp only; rw [m5]; exact form₃.1, by dsimp only; rw [m6]; exact form₃.2⟩, fun _ => ⟨e2, Nat.le_of_eq e3.symm⟩, fun _ => ?_, fun hroom => ?_, nofun⟩
        · dsimp only; rw [same]; exact isLess_iff.2 (.inl less)
        · dsimp only at hroom; rw [m2] at hroom; exact absurd full hroom
      · next hw3 =>
        subst e2
        have none : s₃.state.out.bytes.size = 0 := by
          by_cases hroom : s₃.state.room = 0
          · refine Decidable.byContradiction fun hn => hw3 ?_
            simp [e1, hroom, hn]
          · exact e5 hroom
        have ⟨g1, g2, g3, g4, g5, g6, g7, g8, _⟩ := close_good b3 e1 none pos'
        generalize s₃.close pos' true = r at *
        refine ⟨by rw [g1]; exact b1, by rw [g1]; exact b2, by rw [g1]; exact g2, ⟨g3.1.trans form₃.1, g3.2.trans form₃.2⟩, fun _ => ⟨rfl, by rw [g1]; exact Nat.le_of_eq e3.symm⟩, fun _ => ?_,
          fun hroom => ⟨g1.trans e3, fun _ => g7 hroom⟩, fun hs => ⟨g4, g5, g8 hs⟩⟩
        refine isLess_iff.2 (.inl (Nat.lt_of_lt_of_le ?_ before'))
        rw [left_first, g1, g4, g5, g6, e3, e4, ite_eq_left rfl]
        dsimp only
        omega
  · -- All of it has been written before, and only what comes behind the blocks is missing.
    next hb2 =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or] at hb2
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb2
    cases isLast with
    | false =>
      -- Nothing is there to be done.
      have value : s₂.close pos false = ⟨s₂, pos, .ok⟩ := ite_eq_left rfl
      rw [value]
      refine ⟨Nat.le_refl _, hp, here d1, form, fun hs => hf (begun hs), fun hroom => ?_, fun _ => ⟨by dsimp only; omega, nofun⟩, nofun⟩
      have hi : s.status = .init := Decidable.byContradiction fun hi => room2 hi hroom
      have busy : s₂.status ≠ .finish := fun hs => by have := begun hs; rw [hi] at this; cases this
      refine isLess_iff.2 (.inl ?_)
      rw [left_first, before, hi]
      dsimp only
      rw [d4, d5]
      cases hs : s₂.status with
      | init => exact absurd hs d3
      | busy => dsimp only; omega
      | finish => exact absurd hs busy
    | true =>
      have finished : s₂.status = .finish := Decidable.byContradiction fun hs => h3 ⟨rfl, hs⟩
      have own := begun finished
      have ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := close_good d1 finished hw pos
      generalize s₂.close pos true = r at *
      refine ⟨by rw [g1]; exact Nat.le_refl _, by rw [g1]; exact hp, by rw [g1]; exact here g2, ⟨g3.1.trans form.1, g3.2.trans form.2⟩, fun _ => ⟨rfl, by rw [g1]; omega⟩, fun hroom => ?_,
        fun hroom => ⟨by rw [g1]; omega, fun _ => g7 hroom⟩, fun hs => ⟨g4, g5, g8 hs⟩⟩
      -- Without a trailer to come there would be room.
      have open_ : s.isClosed ≠ true := fun hc => room2 (by rw [own]; nofun) ((g9 (d4.trans hc)).symm.trans hroom)
      refine isLess_iff.2 (.inl ?_)
      rw [left_first, before, g1, g4, g5, g6, d5, own, ite_eq_left rfl, ite_eq_right open_]
      dsimp only
      omega

/-! ## What has come out at the end -/

/-- Everything that was written is in the pieces: a stream that decodes to the input, when a call has said `Z_STREAM_END`. -/
theorem ended_whole {s : Stream} (h : s.Good rules reaches old all) (hs : s.status = .finish) (hc : s.isClosed = true) (h0 : s.state.out.bytes.size = 0) :
    ∃ body n, bytesBits (old ++ s.state.given) = bytesBits (headerOf s.level s.format) ++ body ++ List.replicate n false ++ bytesBits (trailerOf (checkOf s.format all) all.size s.format) ∧
      Deflate.CompressesAt rules reaches .empty (bytesBits (headerOf s.level s.format)).length all body ∧
      (bytesBits (headerOf s.level s.format)).length + body.length + n = 8 * (((bytesBits (headerOf s.level s.format)).length + body.length + 7) / 8) := by
  have phase := h.phase
  rw [hs] at phase
  obtain ⟨_, whole⟩ := phase
  rw [ite_eq_left hc] at whole
  obtain ⟨body, n, h1, h2, h3⟩ := whole.whole
  refine ⟨body, n, ?_, h2, h3⟩
  have nothing : s.state.out.list = [] := by
    have := s.state.out.list_length
    rw [h0, whole.valid] at this
    exact List.length_eq_zero_iff.1 this
  rw [← h1, nothing, List.append_nil]

end Compression.Encoders.Zlib
