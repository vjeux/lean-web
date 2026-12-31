import Compression.Files
import Compression.Zstd.Frame

/-!
# The decoder uses exactly the bytes of a frame

Each element of a frame is made of numbers and bytes that are read one after the other, and each takes a bit at least. The rest,
compressed blocks among it, is computed from what was read.
-/

namespace Compression.Zstd

open Reader

/-- What a reader does that goes forward, and then goes on. -/
theorem moves {ε α β : Type} {r : Reader ε α} {f : α → Reader ε β} (hr : r.Steady ∧ r.Eager) (hf : ∀ a, (f a).Steady) :
    (r >>= f).Steady ∧ (r >>= f).Eager :=
  ⟨steady_bind hr.1 hf, eager_bind hr.2 hf⟩

theorem moves_number {ε : Type} {n : Nat} (hn : 0 < n) : (number n : Reader ε Nat).Steady ∧ (number n : Reader ε Nat).Eager :=
  ⟨steady_number _, eager_number hn⟩

theorem moves_magicByte (i : Nat) (possible : Bool × Bool) : (magicByte i possible).Steady ∧ (magicByte i possible).Eager := by
  unfold magicByte
  exact moves (moves_number (by decide)) fun _ => by steady

theorem moves_readMagic : readMagic.Steady ∧ readMagic.Eager :=
  moves (moves_magicByte _ _) fun _ => steady_bind (moves_magicByte _ _).1 fun _ =>
    steady_bind (moves_magicByte _ _).1 fun _ => steady_bind (moves_magicByte _ _).1 fun _ => steady_pure _

theorem steady_readContentSize (flag : Nat) (isSingle : Bool) : (readContentSize flag isSingle).Steady := by
  unfold readContentSize
  steady

theorem steady_readFrameHeader : readFrameHeader.Steady := by
  unfold readFrameHeader
  refine steady_bind (steady_number _) fun _ => ?_
  refine steady_bind (by steady) fun _ => steady_bind (steady_number _) fun _ => ?_
  exact steady_bind (steady_readContentSize _ _) fun _ => by steady

theorem steady_endBlock (f : Frame) (e : Entropy) (isLast : Bool) (piece : Piece) (decoded : Nat) :
    (endBlock f e isLast piece decoded).Steady := by
  unfold endBlock
  steady

variable (rules : Rules) (dictionary : Dictionary)

/-- Every element is steady, and takes a bit at least. -/
theorem moves_next (s : State) (out : ByteArray) :
    (next rules dictionary s out).Steady ∧ (next rules dictionary s out).Eager := by
  cases s <;> unfold next
  case start =>
    refine moves moves_readMagic fun isFrame => ?_
    cases isFrame
    · exact steady_pure _
    · exact steady_bind steady_readFrameHeader fun _ => by steady
  case userData => exact moves ⟨steady_skip _, eager_skip (by omega)⟩ fun _ => steady_pure _
  case block =>
    unfold readBlockHeader
    refine moves (moves_number (by decide)) fun _ => ?_
    dsimp only
    split
    · exact steady_endBlock _ _ _ _ _
    case h_4 =>
      split
      · exact steady_endBlock _ _ _ _ _
      · exact steady_fail _
    all_goals steady
  case raw =>
    refine moves (moves_number (by decide)) fun _ => ?_
    dsimp only
    split
    · exact steady_fail _
    split
    · exact steady_endBlock _ _ _ _ _
    · exact steady_pure _
  case repeated =>
    refine moves (moves_number (by decide)) fun _ => ?_
    dsimp only
    split
    · exact steady_fail _
    split
    · exact steady_fail _
    · exact steady_endBlock _ _ _ _ _
  case compressed =>
    refine moves ⟨steady_bytes _, eager_bytes (by omega)⟩ fun _ => ?_
    split
    · exact steady_fail _
    · exact steady_endBlock _ _ _ _ _
  all_goals exact moves (moves_number (by decide)) fun _ => by steady

theorem lawful : (format rules dictionary).Lawful where
  steady s out := (moves_next rules dictionary s out).1.settled
  budget {s out data pos p s' pos'} hp h := by
    have := (moves_next rules dictionary s out).2 h
    have := (moves_next rules dictionary s out).1.inside hp h
    show 8 * data.size - pos' < 8 * data.size - pos
    omega

theorem moves_frames (s : State) (out : ByteArray) :
    ((frames rules dictionary).next s out).Steady ∧ ((frames rules dictionary).next s out).Eager := by
  show Reader.Steady (next rules dictionary s out >>= _) ∧ Reader.Eager (next rules dictionary s out >>= _)
  exact moves (moves_next rules dictionary s out) fun _ => by steady

theorem lawful_frames : (frames rules dictionary).Lawful where
  steady s out := (moves_frames rules dictionary s out).1.settled
  budget {s out data pos p s' pos'} hp h := by
    have := (moves_frames rules dictionary s out).2 h
    have := (moves_frames rules dictionary s out).1.inside hp h
    show 8 * data.size - pos' < 8 * data.size - pos
    omega

theorem frames_go_on : (frames rules dictionary).GoesOn := by
  intro s out data pos p pos' h
  obtain ⟨element, _, _, h⟩ := bind_ok (f := fun element => _) h
  cases element <;> cases h

/-! ## Whole bytes -/

theorem whole_magicByte (i : Nat) (possible : Bool × Bool) : (magicByte i possible).Whole := by
  unfold magicByte
  whole

theorem whole_readFrameHeader : readFrameHeader.Whole := by
  unfold readFrameHeader readContentSize
  whole

theorem whole_endBlock (f : Frame) (e : Entropy) (isLast : Bool) (piece : Piece) (decoded : Nat) :
    (endBlock f e isLast piece decoded).Whole := by
  unfold endBlock
  whole

/-- "Zstandard frames" have whole bytes, and so does every element of one. -/
theorem whole_next (s : State) (out : ByteArray) : (next rules dictionary s out).Whole := by
  have h1 := whole_magicByte
  have h2 := whole_readFrameHeader
  have h3 := whole_endBlock
  cases s <;> unfold next
  case start =>
    refine whole_bind ?_ fun _ => ?_
    · exact whole_bind (h1 _ _) fun _ => whole_bind (h1 _ _) fun _ => whole_bind (h1 _ _) fun _ =>
        whole_bind (h1 _ _) fun _ => whole_pure _
    · split
      · exact whole_bind h2 fun _ => by whole
      · exact whole_pure _
  case block =>
    unfold readBlockHeader
    whole
    all_goals exact h3 _ _ _ _ _
  all_goals
    whole
    all_goals exact h3 _ _ _ _ _

/-! ## The window -/

/-- An element that is there unless something is wrong. -/
theorem or_fail {P : Prop} [Decidable P] {e : Error} {piece p : Piece} {after s : State} {data : ByteArray} {pos pos' : Nat}
    (h : (if P then .fail e else pure (.more piece after) : Reader Error (Next State)) data pos = .ok (.more p s) pos') :
    ¬ P ∧ p = piece ∧ s = after := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; cases h; exact ⟨hp, rfl, rfl⟩

/-- What follows an element of a frame: the window of its header when that was read, and otherwise the same one. -/
theorem next_window {rules : Rules} {dictionary : Dictionary} {s : State} {out data : ByteArray} {pos pos' : Nat} {p : Piece}
    {s' : State} (h : next rules dictionary s out data pos = .ok (.more p s') pos') :
    s' ≠ .start ∧ (s ≠ .start → s'.window = s.window) ∧ (s = .start → p = .nothing) := by
  have ends {f : Frame} {e : Entropy} {isLast : Bool} {piece : Piece} {decoded pos : Nat}
      (h : endBlock f e isLast piece decoded data pos = .ok (.more p s') pos') : s' ≠ .start ∧ s'.window = f.header.window := by
    unfold endBlock at h
    split at h
    · cases h; exact ⟨nofun, rfl⟩
    split at h
    · cases h
    split at h
    · cases h; exact ⟨nofun, rfl⟩
    · cases h
  cases s with
  | start =>
    unfold next at h
    obtain ⟨isFrame, _, _, h⟩ := bind_ok h
    cases isFrame with
    | false => cases h; exact ⟨nofun, fun h => absurd rfl h, fun _ => rfl⟩
    | true =>
      obtain ⟨_, _, _, h⟩ := bind_ok h
      split at h <;> cases h
      exact ⟨nofun, fun h => absurd rfl h, fun _ => rfl⟩
  | skippable =>
    unfold next at h
    obtain ⟨size, _, _, h⟩ := bind_ok h
    cases size <;> cases h
    exact ⟨nofun, fun _ => rfl, nofun⟩
  | userData more =>
    unfold next at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    cases h
  | block f e =>
    unfold next readBlockHeader at h
    obtain ⟨header, _, _, h⟩ := bind_ok h
    dsimp only at h
    generalize Gen.Zstd.BlockType.of _ = type, Gen.Zstd.Block_Size.of header = size at h
    -- An empty block, which may end the frame as if that did not say its size.
    have empty {isUnsized isLast : Bool} {decoded pos : Nat}
        (h : endBlock (if isUnsized then f.unsized else f) e isLast .nothing decoded data pos = .ok (.more p s') pos') :
        s' ≠ .start ∧ (State.block f e ≠ .start → s'.window = f.header.window) ∧ (State.block f e = .start → p = .nothing) := by
      have := ends h
      exact ⟨this.1, fun _ => this.2.trans (by split <;> rfl), nofun⟩
    match type, size with
    | .raw_Block, 0 => exact empty h
    | .raw_Block, more + 1 => obtain ⟨_, rfl, rfl⟩ := or_fail h; exact ⟨nofun, fun _ => rfl, nofun⟩
    | .rle_Block, _ => obtain ⟨_, rfl, rfl⟩ := or_fail h; exact ⟨nofun, fun _ => rfl, nofun⟩
    | .compressed_Block, 0 =>
      cases hs : rules.skipsEmpty with
      | false => simp only [hs, Bool.false_eq_true, ite_false] at h; cases h
      | true => simp only [hs, ite_true] at h; exact empty h
    | .compressed_Block, more + 1 => obtain ⟨_, rfl, rfl⟩ := or_fail h; exact ⟨nofun, fun _ => rfl, nofun⟩
    | .reserved, _ => cases h
  | raw f e isLast more =>
    unfold next at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · cases h
    cases more with
    | zero => have := ends h; exact ⟨this.1, fun _ => this.2, nofun⟩
    | succ more => cases h; exact ⟨nofun, fun _ => rfl, nofun⟩
  | repeated f e isLast size =>
    unfold next at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    · have := ends h; exact ⟨this.1, fun _ => this.2, nofun⟩
  | compressed f e isLast more =>
    unfold next at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    generalize decodeBlock _ e _ = decoded at h
    cases decoded with
    | error e => cases h
    | ok decoded => have := ends h; exact ⟨this.1, fun _ => this.2, nofun⟩
  | checksum f =>
    unfold next at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    split at h <;> cases h

/-- A frame says its window in its header. -/
theorem saysWindow : (format rules dictionary).SaysWindow where
  nothing {data p s' pos'} h := by
    have h : next rules dictionary .start .empty data 0 = _ := h
    obtain rfl := (next_window h).2.2 rfl
    exact ⟨rfl, rfl⟩
  later hs h := ⟨Nat.le_of_eq ((next_window h).2.1 hs), rfl⟩
  once h := (next_window h).1

/-- What an element of a file is in a frame. -/
theorem frames_more {s : State} {out data : ByteArray} {pos pos' : Nat} {p : Piece} {s' : State}
    (h : (frames rules dictionary).next s out data pos = .ok (.more p s') pos') :
    next rules dictionary s out data pos = .ok (.more p s') pos' ∨
      next rules dictionary s out data pos = .ok (.last p) pos' ∧ s' = .start := by
  obtain ⟨element, mid, h1, h2⟩ := bind_ok (r := next rules dictionary s out) h
  cases element with
  | more => cases h2; exact .inl h1
  | last => cases h2; exact .inr ⟨h1, rfl⟩

/-- No frame ends with its first element. -/
theorem start_goes_on {out data : ByteArray} {pos pos' : Nat} {p : Piece} :
    next rules dictionary .start out data pos ≠ .ok (.last p) pos' := by
  intro h
  unfold next at h
  obtain ⟨isFrame, _, _, h⟩ := bind_ok h
  cases isFrame with
  | false => cases h
  | true =>
    obtain ⟨_, _, _, h⟩ := bind_ok h
    split at h <;> cases h

/-- A frame has a byte at least. -/
theorem start_waits (out data : ByteArray) : next rules dictionary .start out data (8 * data.size) = .needsInput := by
  have h : (Reader.number 8 : Reader Error Nat) data (8 * data.size) = .needsInput := by
    unfold Reader.number
    rw [ite_eq_right (by omega)]
  show Reader.bind (Reader.bind (Reader.bind (Reader.number 8) _) _) _ data (8 * data.size) = _
  unfold Reader.bind
  rw [h]

/-- Each frame of a file says its window in its header. -/
theorem saysWindows : (frames rules dictionary).SaysWindows (· matches .start) where
  between {s} := by
    show _ ↔ s = .start
    cases s <;> simp only [reduceCtorEq]
  waits out data := by
    show Reader.bind (next rules dictionary .start out) _ data (8 * data.size) = _
    unfold Reader.bind
    rw [start_waits]
  first h := by
    rcases frames_more rules dictionary h with h | ⟨h, _⟩
    · obtain rfl := (next_window h).2.2 rfl; exact ⟨rfl, rfl⟩
    · exact absurd h (start_goes_on rules dictionary)
  later {s out data pos p s' pos'} hs h := by
    refine ⟨?_, rfl⟩
    rcases frames_more rules dictionary h with h | ⟨_, rfl⟩
    · exact Nat.le_of_eq ((next_window h).2.1 hs)
    · exact Nat.zero_le _
  bytes {s out data pos element pos'} h h8 := by
    obtain ⟨element, mid, h1, h2⟩ := bind_ok (r := next rules dictionary s out) h
    have := whole_next rules dictionary s out _ _ _ _ h1 h8
    cases element <;> cases h2 <;> exact this

variable {rules dictionary}

/-! ## A frame in a file -/

/-- A frame after `n` more bytes of output: its content begins that much later. -/
def Frame.after (n : Nat) (f : Frame) : Frame := { f with start := n + f.start }

def State.after (n : Nat) : State → State
  | .start => .start
  | .skippable => .skippable
  | .userData more => .userData more
  | .block f e => .block (f.after n) e
  | .raw f e isLast more => .raw (f.after n) e isLast more
  | .repeated f e isLast size => .repeated (f.after n) e isLast size
  | .compressed f e isLast more => .compressed (f.after n) e isLast more
  | .checksum f => .checksum (f.after n)

def afterAll (n : Nat) : Next State → Next State
  | .more p s => .more p (s.after n)
  | element => element

/-- What a block is decoded in, after some more output. -/
def Context.after (before : ByteArray) (c : Context) : Context :=
  { c with out := before ++ c.out, start := before.size + c.start }

theorem execute_after (before : ByteArray) (c : Context) (literals : ByteArray) (literalsLength matchLength offset used : Nat)
    (content : ByteArray) : execute (c.after before) literals literalsLength matchLength offset used content =
      execute c literals literalsLength matchLength offset used content := by
  have : (c.after before).decoded = c.decoded := by
    show (before ++ c.out).size - (before.size + c.start) = c.out.size - c.start
    rw [ByteArray.size_append, Nat.add_sub_add_left]
  have over (h : History) (back : Nat) (content : ByteArray) :
      copyOver (c.after before) h back matchLength content = copyOver c h back matchLength content := by
    have earlier (i : Nat) : (c.after before).earlier i = c.earlier i := by
      show (before ++ c.out)[before.size + c.start + i]! = c.out[c.start + i]!
      rw [Nat.add_assoc, getElem!_append_add]
    simp only [copyOver, Context.inBuffer, earlier, this]
  unfold execute
  simp only [this, over]
  dsimp only [Context.after]
  simp only [copyFrom_append]
  rfl

theorem runSequences_after (before : ByteArray) (c : Context) (t : Tables) (literals stream : ByteArray) : ∀ (count pos : Nat)
    (s : States) (e : Executed), runSequences (c.after before) t literals stream count pos s e =
      runSequences c t literals stream count pos s e
  | 0, _, _, _ => by unfold runSequences; rfl
  | count + 1, pos, s, e => by
    have zero pos s e :
        runSequences (c.after before) t literals stream 0 pos s e = runSequences c t literals stream 0 pos s e := by
      unfold runSequences; rfl
    unfold runSequences
    simp only [execute_after, runSequences_after before c t literals stream count, zero]

/-- A block is decoded the same after some more output, which it does not reach. -/
theorem decodeBlock_after (before : ByteArray) (c : Context) (e : Entropy) (block : ByteArray) :
    decodeBlock (c.after before) e block = decodeBlock c e block := by
  unfold decodeBlock
  simp only [runSequences_after]
  rfl

/-- What two readers have in common that differ in where the output of the frame begins. -/
def IsAfter (n : Nat) (r r' : Reader Error (Next State)) : Prop := r' = (do pure (afterAll n (← r)))

theorem after_pure (n : Nat) (element : Next State) : IsAfter n (pure element) (pure (afterAll n element)) := rfl

theorem after_fail (n : Nat) (e : Error) : IsAfter n (Reader.fail e) (Reader.fail e) := rfl

theorem after_bind {n : Nat} {α : Type} (r : Reader Error α) {f f' : α → Reader Error (Next State)}
    (h : ∀ a, IsAfter n (f a) (f' a)) : IsAfter n (r >>= f) (r >>= f') := by
  funext data pos
  show Reader.bind r f' data pos = Reader.bind (Reader.bind r f) _ data pos
  unfold Reader.bind
  cases r data pos with
  | needsInput | error => rfl
  | ok a mid => dsimp only; rw [h a]; rfl

theorem after_ite {n : Nat} {P : Prop} [Decidable P] {r1 r2 r1' r2' : Reader Error (Next State)} (h1 : IsAfter n r1 r1')
    (h2 : IsAfter n r2 r2') : IsAfter n (if P then r1 else r2) (if P then r1' else r2') := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left h]; exact h1
  · rw [ite_eq_right h, ite_eq_right h]; exact h2

theorem endBlock_after (n : Nat) (f : Frame) (e : Entropy) (isLast : Bool) (piece : Piece) (decoded : Nat) :
    IsAfter n (endBlock f e isLast piece decoded) (endBlock (f.after n) e isLast piece decoded) :=
  after_ite (after_pure ..) (after_ite (after_fail ..) (after_ite (after_pure ..) (after_pure ..)))

/-- An element of a frame is the same after some more output. -/
theorem next_after (before : ByteArray) (s : State) (out : ByteArray) :
    IsAfter before.size (next rules dictionary s out) (next rules dictionary (s.after before.size) (before ++ out)) := by
  have decoded (f : Frame) : (before ++ out).size - (f.after before.size).start = out.size - f.start := by
    show (before ++ out).size - (before.size + f.start) = _
    rw [ByteArray.size_append, Nat.add_sub_add_left]
  cases s with
  | start =>
    refine after_bind _ fun isFrame => after_ite (after_bind _ fun header => after_ite (after_fail ..) ?_) (after_pure ..)
    show _ = pure _
    rw [ByteArray.size_append]
    rfl
  | skippable => exact after_bind _ fun size => by cases size <;> exact after_pure ..
  | userData => exact after_bind _ fun _ => after_pure ..
  | block f e =>
    show IsAfter _ (readBlockHeader _ _ _ _) (readBlockHeader _ _ _ _)
    rw [decoded]
    refine after_bind _ fun header => ?_
    dsimp only
    generalize Gen.Zstd.BlockType.of _ = type, Gen.Zstd.Block_Size.of header = size
    have empty (isUnsized isLast : Bool) (decoded : Nat) :
        IsAfter before.size (endBlock (if isUnsized then f.unsized else f) e isLast .nothing decoded)
          (endBlock (if isUnsized then (f.after before.size).unsized else f.after before.size) e isLast .nothing decoded) := by
      cases isUnsized <;> exact endBlock_after ..
    match type, size with
    | .raw_Block, 0 => exact empty ..
    | .raw_Block, more + 1 | .compressed_Block, more + 1 | .rle_Block, _ => exact after_ite (after_fail ..) (after_pure ..)
    | .compressed_Block, 0 => exact after_ite (empty ..) (after_fail ..)
    | .reserved, _ => exact after_fail ..
  | raw f e isLast more =>
    simp only [next, State.after, decoded]
    refine after_bind _ fun b => after_ite (after_fail ..) ?_
    cases more with
    | zero => exact endBlock_after ..
    | succ more => exact after_pure ..
  | repeated f e isLast size =>
    simp only [next, State.after, decoded]
    exact after_bind _ fun b => after_ite (after_fail ..) (after_ite (after_fail ..) (endBlock_after ..))
  | compressed f e isLast more =>
    have context (h : History) :
        (f.after before.size).context rules dictionary h (before ++ out) = (f.context rules dictionary h out).after before := by
      unfold Frame.context
      simp only [decoded]
      rfl
    simp only [next, State.after, decoded, context, decodeBlock_after]
    refine after_bind _ fun block => ?_
    cases decodeBlock (f.context rules dictionary e.history out) e block with
    | error e => exact after_fail ..
    | ok decoded => exact endBlock_after ..
  | checksum f =>
    have content : (before ++ out).extract (f.after before.size).start (before ++ out).size = out.extract f.start out.size := by
      show (before ++ out).extract (before.size + f.start) _ = _
      rw [ByteArray.size_append, ByteArray.extract_append_size_add]
    simp only [next, State.after, content]
    exact after_bind _ fun check => after_ite (after_pure ..) (after_fail ..)

/-- That the elements which a reader finds take nothing from the output that they are added to. -/
def TakesNothing (r : Reader Error (Next State)) : Prop :=
  ∀ out data pos element pos', r data pos = .ok element pos' → element.piece.Within out

theorem takes_pure {element : Next State} (h : ∀ out, element.piece.Within out) : TakesNothing (pure element) :=
  fun out _ _ _ _ h' => by cases h'; exact h out

theorem takes_fail (e : Error) : TakesNothing (Reader.fail e) := fun _ _ _ _ _ h => nomatch h

theorem takes_bind {α : Type} {r : Reader Error α} {f : α → Reader Error (Next State)} (h : ∀ a, TakesNothing (f a)) :
    TakesNothing (r >>= f) := fun out _ _ _ _ h' => by
  obtain ⟨a, _, _, h2⟩ := bind_ok h'
  exact h a out _ _ _ _ h2

theorem takes_ite {P : Prop} [Decidable P] {r r' : Reader Error (Next State)} (h : TakesNothing r) (h' : TakesNothing r') :
    TakesNothing (if P then r else r') := by split <;> assumption

theorem takes_endBlock (f : Frame) (e : Entropy) (isLast : Bool) {piece : Piece} (decoded : Nat) (h : ∀ out, piece.Within out) :
    TakesNothing (endBlock f e isLast piece decoded) :=
  takes_ite (takes_pure h) (takes_ite (takes_fail _) (takes_ite (takes_pure h) (takes_pure h)))

/-- No element of a frame takes anything from the output: a block that does is decoded whole. -/
theorem next_within (s : State) (out : ByteArray) : TakesNothing (next rules dictionary s out) := by
  cases s with
  | start =>
    exact takes_bind fun _ => takes_ite (takes_bind fun _ => takes_ite (takes_fail _) (takes_pure fun _ => trivial))
      (takes_pure fun _ => trivial)
  | skippable => exact takes_bind fun size => by cases size <;> exact takes_pure fun _ => trivial
  | userData => exact takes_bind fun _ => takes_pure fun _ => trivial
  | block f e =>
    refine takes_bind fun header => ?_
    dsimp only
    generalize Gen.Zstd.BlockType.of _ = type, Gen.Zstd.Block_Size.of header = size
    match type, size with
    | .raw_Block, 0 => exact takes_endBlock _ _ _ _ fun _ => trivial
    | .raw_Block, _ + 1 | .rle_Block, _ | .compressed_Block, _ + 1 =>
      exact takes_ite (takes_fail _) (takes_pure fun _ => trivial)
    | .compressed_Block, 0 => exact takes_ite (takes_endBlock _ _ _ _ fun _ => trivial) (takes_fail _)
    | .reserved, _ => exact takes_fail _
  | raw f e isLast more =>
    refine takes_bind fun b => takes_ite (takes_fail _) ?_
    cases more with
    | zero => exact takes_endBlock _ _ _ _ fun _ => trivial
    | succ more => exact takes_pure fun _ => trivial
  | repeated f e isLast size =>
    exact takes_bind fun b => takes_ite (takes_fail _) (takes_ite (takes_fail _) (takes_endBlock _ _ _ _ fun _ => trivial))
  | compressed f e isLast more =>
    refine takes_bind fun block => ?_
    cases decodeBlock (f.context rules dictionary e.history out) e block with
    | error e => exact takes_fail _
    | ok decoded => exact takes_endBlock _ _ _ _ fun _ => trivial
  | checksum f => exact takes_bind fun _ => takes_ite (takes_pure fun _ => trivial) (takes_fail _)

theorem repeats (rules : Rules) (dictionary : Dictionary) :
    (format rules dictionary).Repeats (frames rules dictionary) (· matches .start) State.after where
  start := rfl
  next before out s data pos := by
    show Reader.bind (next rules dictionary (s.after before.size) (before ++ out)) _ data pos =
      Format.inFile State.after before.size (before.size + out.size) .start (next rules dictionary s out data pos)
    rw [next_after]
    show Reader.bind (Reader.bind (next rules dictionary s out) _) _ data pos = _
    unfold Reader.bind
    cases next rules dictionary s out data pos with
    | needsInput | error => rfl
    | ok element _ => cases element <;> rfl
  within {s out _ _ _ _} h := next_within s out out _ _ _ _ h
  settle _ _ := rfl
  settle_start := rfl
  between {n s} := by
    show (match s.after n with | .start => true | _ => false) = true ↔ s = .start
    cases s <;> simp only [State.after, reduceCtorEq]
  waits data := start_waits rules dictionary .empty data
  whole data _ := Format.runFrom_whole (lawful rules dictionary)
    (fun {s out _ _ _ _} h h8 => whole_next rules dictionary s out _ _ _ _ h h8) {} data (Nat.zero_le _) .empty _ rfl
  once h := (next_window h).1

/-! ## Values of a distribution -/

/-- What a reader of values gives is one of those that are possible. -/
def GivesPossible (read : (most : Nat) → Reader Error Nat) : Prop :=
  ∀ {most : Nat}, most ≠ 0 → ∀ {data : ByteArray} {pos value pos' : Nat}, read most data pos = .ok value pos' → value ≤ most

/-- spec 062 FR11: a value is one of those that are possible. So no symbol "makes the cumulated total go above (1 <<
Accuracy_Log)" (§4.1.1): one with the value `v` has `v - 1` points, and up to `left + 1` are possible (`readPoints`). -/
theorem a_value_is_possible : GivesPossible readValue := by
  intro most h0 data pos value pos' h
  unfold readValue at h
  dsimp only at h
  have hlow := Nat.log2_self_le h0
  have hhigh := Nat.lt_log2_self (n := most)
  rw [Nat.add_sub_cancel, Nat.shiftLeft_eq, Nat.one_mul] at h
  have hpow : 2 ^ (most.log2 + 1) = 2 * 2 ^ most.log2 := by rw [Nat.pow_succ, Nat.mul_comm]
  cases h1 : (Reader.number most.log2 data pos : Read Error Nat) with
  | needsInput | error => rw [h1] at h; cases h
  | ok low mid =>
    have := number_lt h1
    rw [h1] at h
    dsimp only at h
    split at h
    · cases h; omega
    cases h2 : (Reader.number 1 data mid : Read Error Nat) with
    | needsInput | error => rw [h2] at h; cases h
    | ok high after =>
      rw [h2] at h
      dsimp only at h
      split at h <;> cases h
      · omega
      · rw [Nat.shiftLeft_eq, Nat.one_mul]; omega

/-! ## Bounds on steps -/

/-- With steps of an odd length one gets to every position of a table whose size is a power of 2. -/
theorem odd_steps_reach_all {s : Nat} (hs : s % 2 = 1) (t : Nat) : ∀ k, ∃ j < 2 ^ k, j * s % 2 ^ k = t % 2 ^ k
  | 0 => ⟨0, by decide, by rw [Nat.pow_zero, Nat.mod_one, Nat.mod_one]⟩
  | k + 1 => by
    obtain ⟨j, hj, h⟩ := odd_steps_reach_all hs t k
    have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
    have hpos := Nat.two_pow_pos k
    rw [hp]
    -- The product is the position or half of the table away from it, and then another half of the steps goes there.
    have half (n : Nat) : n % (2 ^ k * 2) = n % 2 ^ k + 2 ^ k * (n / 2 ^ k % 2) := Nat.mod_mul
    by_cases he : j * s / 2 ^ k % 2 = t / 2 ^ k % 2
    · exact ⟨j, by omega, by rw [half, half t, h, he]⟩
    · refine ⟨j + 2 ^ k, by omega, ?_⟩
      rw [Nat.add_mul, half, half t, Nat.add_mul_mod_self_left, h, Nat.add_mul_div_left _ _ hpos]
      congr 2
      omega

/-- "position &= tableSize - 1" is the rest of the division by the size of the table, which is a power of 2. -/
theorem nextPosition_eq (log position : Nat) : Gen.Zstd.nextPosition (2 ^ log) position =
    (position + (2 ^ log >>> 1 + 2 ^ log >>> 3 + 3)) % 2 ^ log := by
  unfold Gen.Zstd.nextPosition
  rw [minus_eq (Nat.pow_pos (by decide)), Nat.and_two_pow_sub_one_eq_mod]
  congr 1
  omega

theorem nextFree_of_reaches {log free : Nat} : ∀ (fuel position : Nat),
    (∃ j, 0 < j ∧ j ≤ fuel ∧ (position + j * (2 ^ log >>> 1 + 2 ^ log >>> 3 + 3)) % 2 ^ log < free) →
      nextFree (2 ^ log) free fuel position < free
  | 0, _, ⟨j, h0, h, _⟩ => absurd h (by omega)
  | fuel + 1, position, ⟨j, h0, h, hj⟩ => by
    unfold nextFree
    dsimp only
    split
    · assumption
    next hn =>
    refine nextFree_of_reaches fuel _ ⟨j - 1, ?_, by omega, ?_⟩
    · refine Nat.pos_of_ne_zero fun h1 => hn ?_
      obtain rfl : j = 1 := by omega
      rwa [nextPosition_eq, ← Nat.one_mul (2 ^ log >>> 1 + 2 ^ log >>> 3 + 3)]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [nextPosition_eq, Nat.mod_add_mod, Nat.add_sub_cancel, Nat.add_assoc, Nat.add_comm _ (i * _), ← Nat.succ_mul]
      exact hj

/-- What spec 062 FR2 asks of the search for a cell: that it finds one that is free, whatever the table has, when there is one.
`Compression.Zstd.WrongTest` has a search that does not. -/
def FindsFreeCells (next : (size free fuel position : Nat) → Nat) : Prop :=
  ∀ {log free}, 5 ≤ log → 0 < free → ∀ position, next (2 ^ log) free (2 ^ log) position < free

/-- spec 062 FR2: a position for a symbol is found in as many steps as the table has cells, when one is free: the steps are odd,
and so get to every cell. Tables have 32 cells at least ("Accuracy_Log = low4bits + 5"). -/
theorem a_free_cell_is_found : FindsFreeCells nextFree := by
  intro log free hl hf position
  obtain ⟨k, rfl⟩ : ∃ k, log = k + 4 := ⟨log - 4, by omega⟩
  have hk : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have hpos := Nat.two_pow_pos k
  have hs : (2 ^ (k + 4) >>> 1 + 2 ^ (k + 4) >>> 3 + 3) % 2 = 1 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hk]
    omega
  -- The number of steps to cell 0, or all of them when it begins there.
  obtain ⟨j, hj, h⟩ := odd_steps_reach_all hs (2 ^ (k + 4) - position % 2 ^ (k + 4)) (k + 4)
  have hm := Nat.mod_lt position (Nat.two_pow_pos (k + 4))
  have zero {n : Nat} (h : n % 2 ^ (k + 4) = (2 ^ (k + 4) - position % 2 ^ (k + 4)) % 2 ^ (k + 4)) :
      (position + n) % 2 ^ (k + 4) = 0 := by
    rw [Nat.add_mod, h, ← Nat.add_mod, ← Nat.mod_add_mod, show position % 2 ^ (k + 4) + (2 ^ (k + 4) - position % 2 ^ (k + 4)) =
      2 ^ (k + 4) by omega, Nat.mod_self]
  by_cases h0 : j = 0
  · refine nextFree_of_reaches _ _ ⟨2 ^ (k + 4), by omega, Nat.le_refl _, ?_⟩
    subst h0
    rw [Nat.zero_mul, Nat.zero_mod] at h
    rw [zero (by rw [Nat.mul_mod_right]; exact h)]
    exact hf
  · exact nextFree_of_reaches _ _ ⟨j, Nat.pos_of_ne_zero h0, Nat.le_of_lt hj, by rw [zero h]; exact hf⟩

/-! ## What the decoders do -/

/-- spec 062 FR4: a frame is exactly the bytes that are used, whatever follows them; fewer ask for more; and an error stays. -/
theorem zstd_is_faithful (limits : Limits) (rules : Rules) (dictionary : Dictionary) :
    Faithful limits (decode · limits rules dictionary) :=
  Format.faithful (lawful rules dictionary) limits

/-- spec 062 FR2: limits stop a frame when it says more, or asks for a larger window, and change nothing else. -/
theorem zstd_obeys (limits : Limits) (rules : Rules) (dictionary : Dictionary) :
    Format.Obeys limits (fun data n => n < (format rules dictionary).asked data) (decode · limits rules dictionary)
      (decode · {} rules dictionary) :=
  Format.obeys_asked (lawful rules dictionary) (saysWindow rules dictionary) limits

/-- spec 062 FR4: a file comes to what its frames do, each decoded by itself: it is taken when it is one whole frame or more, and
its output is theirs. -/
theorem zstd_files_are_faithful (limits : Limits) (rules : Rules) (dictionary : Dictionary) :
    FaithfulToFiles limits (decode · {} rules dictionary) (decodeFrames · limits rules dictionary) :=
  Format.faithful_to_files (lawful rules dictionary) (lawful_frames rules dictionary) (repeats rules dictionary) limits

/-- spec 062 FR1, FR4: "The decompressed content of multiple concatenated frames is the concatenation of each frame's
decompressed content" (§3.1). -/
theorem frames_follow_each_other (rules : Rules) (dictionary : Dictionary) {first rest : ByteArray}
    (hd : (decode first {} rules dictionary).ended = .done) (hu : (decode first {} rules dictionary).used = first.size)
    (h0 : 0 < rest.size) :
    let file := decodeFrames rest {} rules dictionary
    decodeFrames (first ++ rest) {} rules dictionary =
      ⟨(decode first {} rules dictionary).output ++ file.output, first.size + file.used, file.ended⟩ :=
  Format.decodeAll_append (lawful rules dictionary) (lawful_frames rules dictionary) (repeats rules dictionary) hd hu h0

/-- spec 062 FR2: limits are those of the whole file: they stop it when it says more, or when its first frame or one that comes
after a file which is taken asks for a larger window, and change nothing else. -/
theorem zstd_files_obey (limits : Limits) (rules : Rules) (dictionary : Dictionary) :
    Format.Obeys limits ((format rules dictionary).AsksInFile (decodeFrames · { limits with window := none } rules dictionary))
      (decodeFrames · limits rules dictionary) (decodeFrames · {} rules dictionary) :=
  Format.obeys_in_files (lawful_frames rules dictionary) _ limits _ <| Format.window_in_files (lawful rules dictionary)
    (lawful_frames rules dictionary) (frames_go_on rules dictionary) (saysWindows rules dictionary) (repeats rules dictionary)
    (fun n s => by show (s.after n).window = s.window; cases s <;> rfl) rfl limits

end Compression.Zstd
