import Compression.Brotli.Compress
import Compression.Encoders.Brotli.MetaLaws
import Compression.Encoders.Zlib.EndLaws
import Compression.Encoders.Zlib.WindowLaws

/-!
# The stream that Brotli's encoder writes decodes to its input

Between two calls a decoder that has read what was written is at the header of a meta-block and has all bytes that are flushed, and the commands that wait are right for the others.
-/

namespace Compression.Encoders.Brotli

open Reader (Finds finds_bind finds_map finds_number finds_pure finds_flag)
open Format (Goes)
open Compression.Brotli (Past State Shared Rules Window format next)

variable {input : ByteArray} {rules : Rules}

/-! ## A meta-block, one way or the other -/

/-- What ends a stream: ISLAST and ISLASTEMPTY, and zeros up to the end of the byte. -/
theorem last_right {b : Zlib.Bits} {past : Past} {out : ByteArray} (hb : b.Right) (fields : List Field) (hf : fieldsBits fields = [true, true]) (fit : Fit fields) :
    (sendAll b fields).windup.Right ∧ (sendAll b fields).windup.valid = 0 ∧ ∃ bits, (sendAll b fields).windup.list = b.list ++ bits ∧
      Finds ((format rules .empty).next (.header (.ofBits 22) past) out) b.list.length bits (.last .nothing) := by
  have ⟨s1, s2⟩ := sendAll_spec (b := b) fields hb fit
  have ⟨w1, w2, n, w3, w4⟩ := Zlib.Bits.windup_spec s1
  rw [hf] at s2
  rw [s2, List.length_append] at w4
  refine ⟨w1, w2, [true, true] ++ List.replicate n false, by rw [w3, s2, List.append_assoc], ?_⟩
  have := Compression.Brotli.finds_last (rules := rules) (shared := .empty) (.ofBits 22) past out b.list.length
  have same : 8 * ((b.list.length + 2 + 7) / 8) - (b.list.length + 2) = n := by
    have two : ([true, true] : List Bool).length = 2 := rfl
    rw [two] at w4; omega
  rwa [same] at this

/-- What is written of a stream so far: a decoder that reads it is at a header, or behind the last element. -/
def Written (rules : Rules) (isLast : Bool) (before b : Zlib.Bits) (start stop : Nat) (input : ByteArray) (past past' : Past) : Prop :=
  b.Right ∧ ∃ bits, b.list = before.list ++ bits ∧
    if isLast then b.valid = 0 ∧ ∃ bits₁ bits₂ s, bits = bits₁ ++ bits₂ ∧ Goes (format rules .empty) before.list.length (input.extract 0 start) (.header (.ofBits 22) past) bits₁ (input.extract 0 stop) s ∧
      Finds ((format rules .empty).next s (input.extract 0 stop)) (before.list.length + bits₁.length) bits₂ (.last .nothing)
    else Goes (format rules .empty) before.list.length (input.extract 0 start) (.header (.ofBits 22) past) bits (input.extract 0 stop) (.header (.ofBits 22) past')

theorem extract_append {start : Nat} (h : start ≤ input.size) : input.extract 0 start ++ input.extract start input.size = input.extract 0 input.size := by
  rw [ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right h]

theorem uncompressed_written {b : Zlib.Bits} {pos : Nat} {past : Past} {isLast : Bool} (hb : b.Right) (h : pos < input.size) (hm : input.size ≤ pos + 2 ^ 24) :
    Written rules isLast b (storeUncompressed b (input.extract pos input.size) isLast) pos input.size input past past := by
  have size : (input.extract pos input.size).size = input.size - pos := by rw [ByteArray.size_extract]; omega
  have ⟨a, v, bits, c, d⟩ := uncompressed_goes (rules := rules) (bytes := input.extract pos input.size) (past := past) (out := input.extract 0 pos) hb (by omega) (by omega)
  rw [extract_append (by omega)] at d
  cases isLast with
  | false => exact ⟨a, bits, c, d⟩
  | true =>
    have e : storeUncompressed b (input.extract pos input.size) true = (sendAll (storeUncompressed b (input.extract pos input.size) false) [(1, 1), (1, 1)]).windup := by
      unfold storeUncompressed; rfl
    rw [e]
    have ⟨l1, l2, bits₂, l3, l4⟩ := last_right (rules := rules) (past := past) (out := input.extract 0 input.size) a [(1, 1), (1, 1)] rfl (by intro x hx; revert x; decide)
    refine ⟨l1, bits ++ bits₂, by rw [l3, c, List.append_assoc], ?_⟩
    rw [ite_eq_left rfl]
    exact ⟨l2, bits, bits₂, _, rfl, d, by rw [c, List.length_append] at l4; exact l4⟩

theorem Commands.withParams {p : DistanceParams} {stop : Nat} {past' : Past} : ∀ {commands : List Command} {pos : Nat} {past : Past}, Commands {} input pos past commands stop past' →
    Commands p input pos past (commands.map (·.withParams {} p)) stop past'
  | [], _, _, .none h => .none h
  | c :: rest, _, _, .cons h hr => by
    have insert : (c.withParams {} p).insert = c.insert := by unfold Command.withParams; split <;> rfl
    have copy : (c.withParams {} p).copy = c.copy := by unfold Command.withParams; split <;> rfl
    exact .cons (withParams_right h) (by rw [insert, copy]; exact hr.withParams)

/-- spec 062 FR17: `WriteMetaBlockInternal`: whatever it decides, a decoder has the bytes of the meta-block then. -/
theorem writeMetaBlock_spec {pos : Nat} {isLast isText : Bool} {past past' : Past} {c : Chosen} {b : Zlib.Bits} (hb : b.Right) (hp : pos ≤ input.size)
    (hm : input.size ≤ pos + 2 ^ 24) (hn : pos = input.size → isLast = true) (hc : Commands {} input pos past c.commands.toList input.size past') (hl : c.last = past'.toList) :
    ∃ past₁, Written rules isLast b (writeMetaBlock input pos isLast isText past.toList c b).1 pos input.size input past past₁ ∧ (writeMetaBlock input pos isLast isText past.toList c b).2 = past₁.toList := by
  unfold writeMetaBlock
  dsimp only
  split
  · next h =>
    have : pos = input.size := by omega
    have last := hn this
    subst last
    have ⟨l1, l2, bits₂, l3, l4⟩ := last_right (rules := rules) (past := past) (out := input.extract 0 pos) hb [(3, 2)] rfl (by intro x hx; revert x; decide)
    refine ⟨past', ⟨l1, bits₂, l3, ?_⟩, hl⟩
    rw [ite_eq_left rfl]
    exact ⟨l2, [], bits₂, _, rfl, by rw [this]; exact .here, by rw [← this]; exact l4⟩
  · next h =>
    have plainly := uncompressed_written (rules := rules) (past := past) (isLast := isLast) hb (show pos < input.size by omega) hm
    split
    · exact ⟨past, plainly, rfl⟩
    · split
      · exact ⟨past, plainly, rfl⟩
      · next e fields he =>
        have commands := hc.withParams (p := chooseDistances c.commands {})
        have ne : c.commands.toList.map (·.withParams {} (chooseDistances c.commands {})) ≠ [] := fun h' => by
          rw [h'] at commands
          cases commands with
          | none e => omega
        have ⟨bits, r1, r2, r3⟩ := compressed_goes (rules := rules) (isLast := isLast) chooseDistances_right commands ne hm hb he
        generalize storeCommands input isText _ _ pos e (sendAll b (kindFields isLast (input.size - pos) ++ fields)) = out at r1 r2 ⊢
        have compressed : Written rules isLast b (if isLast = true then out.windup else out) pos input.size input past past' := by
          cases isLast with
          | false => exact ⟨r1, bits, r2, r3 _⟩
          | true =>
            rw [ite_eq_left rfl]
            have ⟨w1, w2, n, w3, w4⟩ := Zlib.Bits.windup_spec r1
            refine ⟨w1, bits ++ List.replicate n false, by rw [w3, r2, List.append_assoc], ?_⟩
            rw [ite_eq_left rfl]
            refine ⟨w2, bits, List.replicate n false, .finish, rfl, r3 _, ?_⟩
            show Finds (next rules .empty .finish (input.extract 0 input.size)) _ _ _
            unfold next
            have zeros := Reader.finds_zeros (Brotli.Error.lastPadding) (b.list.length + bits.length)
            rw [r2, List.length_append] at w4
            rw [show 8 * ((b.list.length + bits.length + 7) / 8) - (b.list.length + bits.length) = n by omega] at zeros
            exact finds_map zeros (finds_pure _ _)
        generalize (if isLast = true then out.windup else out) = out' at compressed ⊢
        split
        · exact ⟨past, plainly, rfl⟩
        · exact ⟨past', compressed, hl⟩

/-! ## The encoder between two calls -/

/-- The encoder when it has looked at all input before `processed`, and all before `flushed` is written: the trees are right, and the commands that wait are right for the bytes up to `stop`. What is behind that are literals which wait for the
next command. -/
structure Stream.Right (s : Stream) (first past : Past) (stop : Nat) : Prop where
  processed : s.processed ≤ s.input.size
  trees : s.trees.Right s.input (s.processed - 127)
  saved : s.saved = first.toList
  last : s.chosen.last = past.toList
  commands : Commands {} s.input s.flushed first s.chosen.commands.toList stop past
  copies : Copies s.chosen.commands.toList
  waiting : stop + s.chosen.insert = s.processed
  small : s.processed ≤ s.flushed + 2 ^ 23

/-- A command that only inserts is right at the end of the input. -/
theorem ofInsert_right {p : DistanceParams} {insert pos : Nat} {past : Past} (h0 : 1 ≤ insert) (h : insert < 22594 + 2 ^ 24) (hs : pos + insert = input.size) :
    (Command.ofInsert insert).Right p input pos past past := by
  have e : Command.ofInsert insert = { insert, copy := 0, code := 4, symbol := combine (insertCode insert) (copyCode 4) false, distance := shortCodes, extraBits := 0, extra := 0 } := rfl
  rw [e]
  exact { symbol := ⟨false, rfl, fun h => Bool.noConfusion h⟩, code := ⟨(by decide : 2 ≤ 4), by show 4 < 2118 + 2 ^ 24; omega⟩, insert := h, size := by show pos + insert + 0 ≤ input.size; omega
          last := fun _ => ⟨hs, h0, rfl⟩, copied := fun h => absurd rfl h }

/-- spec 062 FR17: the encoder before more input comes, and the same with it. -/
theorem look_spec {d : Dictionary} (hd : d.Right) {s s' : Stream} {first past : Past} {stop : Nat} (h : s.Right first past stop) (hin : Begins s.input s'.input) (hp : s.processed = s.input.size)
    (hc : s'.chosen = s.chosen) (ht : s'.trees = s.trees) (hpr : s'.processed = s.processed) (hsize : s'.input.size ≤ s.processed + 2 ^ 18) :
    (s'.look d).1.Right s'.input (s'.input.size - 127) ∧ ∃ (past' : Past) (stop' : Nat), (s'.look d).2.last = past'.toList ∧ Commands {} s'.input s.flushed first (s'.look d).2.commands.toList stop' past' ∧
      Copies (s'.look d).2.commands.toList ∧ stop' + (s'.look d).2.insert = s'.input.size := by
  have bigger := hin.size
  unfold Stream.look
  dsimp only
  rw [hc, ht, hpr]
  have small := h.small
  have waiting := h.waiting
  -- The last copy goes on, when no literal waits.
  have extended : ∃ (at_ : Nat) (past' : Past), (if s.chosen.insert = 0 then extend s'.input s.processed s.chosen else (0, s.chosen)).1 ≤ s'.input.size - s.processed ∧
      (if s.chosen.insert = 0 then extend s'.input s.processed s.chosen else (0, s.chosen)).2.last = past'.toList ∧
      Commands {} s'.input s.flushed first (if s.chosen.insert = 0 then extend s'.input s.processed s.chosen else (0, s.chosen)).2.commands.toList at_ past' ∧
      Copies (if s.chosen.insert = 0 then extend s'.input s.processed s.chosen else (0, s.chosen)).2.commands.toList ∧
      at_ + (if s.chosen.insert = 0 then extend s'.input s.processed s.chosen else (0, s.chosen)).2.insert =
        s.processed + (if s.chosen.insert = 0 then extend s'.input s.processed s.chosen else (0, s.chosen)).1 := by
    by_cases h0 : s.chosen.insert = 0
    · rw [ite_eq_left h0]
      have atEnd : stop = s.input.size := by omega
      have e := extend_spec (c := s.chosen) (from_ := s.flushed) (first := first) (past := past) hin ⟨by rw [← atEnd]; exact h.commands, h.copies, h.last, h0, Nat.le_refl _⟩ (by omega)
      rw [hp]
      exact ⟨_, past, by have := e.size; omega, e.last, e.commands, e.copies, by rw [e.insert]; rfl⟩
    · rw [ite_eq_right h0]
      exact ⟨stop, past, Nat.zero_le _, h.last, h.commands.grow hin h.copies, h.copies, waiting⟩
  generalize (if s.chosen.insert = 0 then extend s'.input s.processed s.chosen else (0, s.chosen)) = ext at *
  obtain ⟨count, c⟩ := ext
  dsimp only at extended ⊢
  obtain ⟨at_, past', x1, x2, x3, x4, x5⟩ := extended
  have trees := (Trees.Good.grow h.trees hin).stitch (pos := s.processed) (size := s'.input.size - s.processed) (depth := treeDepth) (by omega)
  have atLeast := x3.le
  have ⟨c1, more, past'', stop', m0, m1, m2, m3, m4⟩ := choose_spec (d := d) hd (p := {}) (size := s'.input.size - s.processed - count) (start := s.processed + count) (from_ := at_) (depth := treeDepth) (c := c)
    (past := past') (by omega) (by omega) (trees.later (by omega)) x2 x5 (by omega)
  refine ⟨?_, past'', stop', m2, by rw [m1]; exact m3.append x3, ?_, m4⟩
  · split
    · exact zeros_right key_small
    · have := c1.right
      rwa [show s.processed + count + (s'.input.size - s.processed - count) - 127 = s'.input.size - 127 by omega] at this
  · rw [m1]
    intro c' hc'
    rcases List.mem_append.1 hc' with h | h
    · exact x4 c' h
    · exact m0 c' h

/-- spec 062 FR17: what `EncodeData` leaves: the encoder waits for more with everything that it has looked at, or a meta-block is written and a decoder has all of the input then. -/
theorem encode_spec {d : Dictionary} (hd : d.Right) {s s' : Stream} {first past : Past} {stop : Nat} {isLast : Bool} (h : s.Right first past stop) (hin : Begins s.input s'.input)
    (hp : s.processed = s.input.size) (hc : s'.chosen = s.chosen) (ht : s'.trees = s.trees) (hpr : s'.processed = s.processed) (hfl : s'.flushed = s.flushed) (hsv : s'.saved = s.saved) (hb : s'.out.Right)
    (hle : s.flushed ≤ s.input.size) (hsize : s'.input.size ≤ s.processed + 2 ^ 18) (hroom : s'.input.size ≤ s.flushed + 2 ^ 23) (hsome : isLast = false → s.flushed < s'.input.size) :
    (s'.encode d isLast).input = s'.input ∧ (s'.encode d isLast).processed = s'.input.size ∧
      ((isLast = false ∧ (s'.encode d isLast).out = s'.out ∧ (s'.encode d isLast).flushed = s.flushed ∧ s'.input.size + 2 ^ 18 ≤ s.flushed + 2 ^ 23 ∧
          ∃ past' stop', (s'.encode d isLast).Right first past' stop') ∨
        ((s'.encode d isLast).flushed = s'.input.size ∧ ∃ first', Written rules isLast s'.out (s'.encode d isLast).out s.flushed s'.input.size s'.input first first' ∧
          (s'.encode d isLast).Right first' first' s'.input.size)) := by
  have ⟨trees, past', stop', l1, l2, l3, l4⟩ := look_spec hd h hin hp hc ht hpr hsize
  have bigger := hin.size
  have saved : s'.saved = first.toList := hsv.trans h.saved
  unfold Stream.encode
  generalize s'.look d = looked at trees l1 l2 l3 l4 ⊢
  obtain ⟨t, c⟩ := looked
  dsimp only at trees l1 l2 l3 l4 ⊢
  split
  · next hw =>
    unfold Stream.waits at hw
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hw
    have room : s'.input.size + 2 ^ 18 ≤ s.flushed + 2 ^ 23 := by
      have := hw.2.1.1
      unfold blockSize mostMetaBlock at this
      rw [hfl] at this; omega
    refine ⟨rfl, rfl, .inl ⟨hw.1, rfl, hfl, room, past', stop', ?_⟩⟩
    exact { processed := Nat.le_refl _, trees, saved, last := l1, commands := by dsimp only; rw [hfl]; exact l2, copies := l3, waiting := l4, small := by dsimp only; omega }
  · refine ⟨rfl, rfl, .inr ⟨rfl, ?_⟩⟩
    -- All commands up to the end of the input.
    have atLeast := l2.le
    have all : Commands {} s'.input s.flushed first c.all.commands.toList s'.input.size past' ∧ c.all.last = past'.toList := by
      unfold Chosen.all
      split
      · next hi =>
        refine ⟨?_, l1⟩
        rw [Array.toList_push]
        exact Commands.append (.cons (ofInsert_right (by omega) (by omega) l4) (.none (by show stop' + c.insert + 0 = _; omega))) l2
      · have : stop' = s'.input.size := by omega
        exact ⟨by rw [← this]; exact l2, l1⟩
    rw [hfl, saved]
    have ⟨first', w1, w2⟩ := writeMetaBlock_spec (rules := rules) (isLast := isLast) (isText := isMostlyUtf8 s'.input s.flushed (s'.input.size - s.flushed)) hb (show s.flushed ≤ s'.input.size by omega)
      (by omega) (fun he => by cases isLast with | true => rfl | false => have := hsome rfl; omega) all.1 all.2
    refine ⟨first', w1, ?_⟩
    exact { processed := Nat.le_refl _, trees, saved := w2, last := w2, commands := .none rfl, copies := fun c hc => absurd hc List.not_mem_nil, waiting := rfl, small := Nat.le_add_right _ _ }

/-! ## The calls -/

/-- The same elements stand behind more whole bytes. -/
theorem goes_moved {pos : Nat} {out out' : ByteArray} {s s' : State} {bits : List Bool} (h : Goes (format rules .empty) pos out s bits out' s') (n : Nat) :
    Goes (format rules .empty) (8 * n + pos) out s bits out' s' := by
  induction h with
  | here => exact .here
  | step h1 _ ih => exact .step (h1.moved (Compression.Brotli.steady_next rules .empty _ _) n) (by rw [Nat.add_assoc]; exact ih)

/-- The encoder between two calls, when `sent` went out. It looked at its input when that was `before`, and since then less than a block came. A decoder that reads what is written so far has all bytes before `flushed`, and is at a header. -/
structure Stream.Good (rules : Rules) (s : Stream) (sent : ByteArray) : Prop where
  looked : ∃ (before : ByteArray) (first past : Past) (stop : Nat), { s with input := before }.Right first past stop ∧ Begins before s.input ∧ s.processed = before.size ∧
    Goes (format rules .empty) 0 .empty .start (bytesBits sent ++ s.out.list) (before.extract 0 s.flushed) (.header (.ofBits 22) first)
  out : s.out.Right
  flushed : s.flushed ≤ s.processed
  rest : s.input.size < s.processed + 2 ^ 18
  /-- One more block has room in the meta-block. -/
  room : s.processed + 2 ^ 18 ≤ s.flushed + 2 ^ 23

/-- The window of 22 bits. -/
theorem finds_window22 : Finds ((format rules .empty).next .start .empty) 0 (numberBits 4 11) (.more .nothing (.header (.ofBits 22) .start)) := by
  show Finds (next rules .empty .start .empty) _ _ _
  unfold next
  refine finds_map (a := .ofBits 22) ?_ (finds_pure _ _)
  unfold Compression.Brotli.readWindow
  have : Compression.Brotli.windowBits.Leads (numberBits 4 11) 22 := by
    -- One branch after the other, and the others don't matter.
    have shape : ∀ t : Tree, (match t with | .node _ (.node _ (.node (.node _ (.symbol 22)) _)) => true | _ => false) = true → t.Leads [true, true, false, true] 22 := by
      intro t h
      split at h
      · rfl
      · exact absurd h Bool.false_ne_true
    exact shape _ (by decide +kernel)
  exact finds_map (Tree.finds_read this 0) (finds_pure _ _)

/-- An encoder that has no input yet. -/
theorem start_good (rules : Rules) : ({} : Stream).Good rules .empty := by
  have ⟨a, b⟩ := Zlib.Bits.send_spec (b := {}) (value := 11) (length := 4) ⟨by decide, by decide⟩ (by decide)
  refine ⟨⟨.empty, .start, .start, 0, ?_, ⟨Nat.le_refl _, fun _ _ => rfl⟩, rfl, ?_⟩, a, Nat.le_refl _, by decide, by decide⟩
  · exact { processed := Nat.le_refl _, trees := zeros_right key_small, saved := rfl, last := rfl, commands := .none rfl, copies := fun c hc => absurd hc List.not_mem_nil, waiting := rfl, small := by decide }
  · show Goes _ _ _ _ (bytesBits .empty ++ (Zlib.Bits.send {} 11 4).list) _ _
    rw [b, bytesBits_empty, List.nil_append, Zlib.Bits.list_empty, List.nil_append]
    exact .one finds_window22

/-- spec 062 FR17: some more input, which is looked at when a block is full. -/
theorem more_spec {d : Dictionary} (hd : d.Right) {s : Stream} {sent more : ByteArray} (h : s.Good rules sent) (hm : s.input.size + more.size ≤ s.processed + 2 ^ 18) {s' : Stream}
    (hs : s' = { s with input := s.input ++ more }) :
    (if s'.input.size - s'.processed = blockSize then s'.encode d false else s').Good rules sent ∧ (if s'.input.size - s'.processed = blockSize then s'.encode d false else s').input = s.input ++ more := by
  obtain ⟨⟨before, first, past, stop, right, begins, processed, goes⟩, out, flushed, rest, room⟩ := h
  have size := begins.size
  have bigger : s'.input.size = s.input.size + more.size := by rw [hs]; exact ByteArray.size_append ..
  have behind : Begins before s'.input := by
    rw [hs]
    have more := begins_append s.input more
    exact ⟨Nat.le_trans size more.size, fun i hi => (more.same i (by omega)).trans (begins.same i hi)⟩
  have pr : s'.processed = s.processed := by rw [hs]
  have fl : s'.flushed = s.flushed := by rw [hs]
  have input : s'.input = s.input ++ more := by rw [hs]
  have block : blockSize = 2 ^ 18 := rfl
  split
  · next full =>
    rw [pr, bigger, block] at full
    have ⟨e1, e2, e3⟩ := encode_spec (rules := rules) hd (s := { s with input := before }) (s' := s') (isLast := false) right behind processed (by rw [hs]) (by rw [hs]) pr fl (by rw [hs]) (by rw [hs]; exact out)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (fun _ => by dsimp only; omega)
    have out' : s'.out = s.out := by rw [hs]
    have looked {enc : Stream} (e : enc.input = s'.input) : { enc with input := s'.input } = enc := by rw [← e]
    generalize s'.encode d false = enc at e1 e2 e3 ⊢
    refine ⟨?_, e1.trans input⟩
    rcases e3 with ⟨_, o, f, r, past', stop', right'⟩ | ⟨f, first', written, right'⟩
    · dsimp only at f r
      refine ⟨⟨s'.input, first, past', stop', by rw [looked e1]; exact right', by rw [e1]; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩, e2, ?_⟩, by rw [o, out']; exact out, by omega, by rw [e1, e2]; omega, by omega⟩
      rw [o, out', f, behind.extract (by omega)]
      exact goes
    · obtain ⟨right₂, bits, list, goes'⟩ := written
      rw [ite_eq_right Bool.false_ne_true] at goes'
      refine ⟨⟨s'.input, first', first', s'.input.size, by rw [looked e1]; exact right', by rw [e1]; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩, e2, ?_⟩, right₂, by omega, by rw [e1, e2]; omega, by rw [e2, f]; omega⟩
      rw [list, out', f, ← List.append_assoc]
      refine goes.trans ?_
      rw [List.length_append, bytesBits_length, Nat.zero_add]
      have := goes_moved goes' sent.size
      dsimp only at this
      rwa [behind.extract (by omega), out'] at this
  · next full =>
    rw [pr, bigger, block] at full
    refine ⟨⟨⟨before, first, past, stop, by rw [hs]; exact right, behind, by rw [hs]; exact processed, by rw [hs]; exact goes⟩, by rw [hs]; exact out, by omega, by omega, by omega⟩, input⟩

theorem copySlice_end {src dest : ByteArray} {pos count : Nat} : src.copySlice pos dest dest.size count = dest ++ src.extract pos (pos + count) := by
  rw [ByteArray.copySlice_eq_append, ByteArray.extract_zero_size]
  have : dest.extract (dest.size + min count (src.data.size - pos)) dest.data.size = .empty := by
    apply ByteArray.ext_getElem
    · rw [ByteArray.size_extract]; show min dest.size dest.size - _ = 0; omega
    · intro i h1 _
      rw [ByteArray.size_extract] at h1
      have : dest.data.size = dest.size := rfl
      omega
  rw [this, ByteArray.append_empty]

/-- spec 062 FR17: the input of one call. -/
theorem feed_spec {d : Dictionary} (hd : d.Right) {chunk sent : ByteArray} : ∀ (fuel pos : Nat) (s : Stream), s.Good rules sent → pos ≤ chunk.size → chunk.size < pos + fuel →
    (s.feed d chunk fuel pos).Good rules sent ∧ (s.feed d chunk fuel pos).input = s.input ++ chunk.extract pos chunk.size
  | 0, _, _, _, h1, h2 => by omega
  | fuel + 1, pos, s, h, h1, h2 => by
    unfold Stream.feed
    split
    · rw [show pos = chunk.size by omega, ByteArray.extract_same, ByteArray.append_empty]
      exact ⟨h, rfl⟩
    · dsimp only
      have rest := h.rest
      have block : blockSize = 2 ^ 18 := rfl
      generalize hc : min (chunk.size - pos) (blockSize - (s.input.size - s.processed)) = count
      rw [copySlice_end]
      have size : (chunk.extract pos (pos + count)).size = count := by rw [ByteArray.size_extract]; omega
      have ⟨a, b⟩ := more_spec hd h (more := chunk.extract pos (pos + count)) (by rw [size]; have := h.looked; obtain ⟨_, _, _, _, _, begins, pr, _⟩ := this; have := begins.size; omega) rfl
      have ⟨c, e⟩ := feed_spec hd (chunk := chunk) fuel (pos + count) _ a (by omega) (by
        have : 1 ≤ count := by
          obtain ⟨_, _, _, _, _, begins, pr, _⟩ := h.looked
          have := begins.size; omega
        omega)
      refine ⟨c, ?_⟩
      rw [e, b, ByteArray.append_assoc, ByteArray.extract_append_extract, Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]

/-- spec 062 FR17: `BrotliEncoderCompressStream` with more input. -/
theorem write_spec {d : Dictionary} (hd : d.Right) {s : Stream} {sent : ByteArray} (h : s.Good rules sent) (chunk : ByteArray) :
    (s.write d chunk).2.Good rules (sent ++ (s.write d chunk).1) ∧ (s.write d chunk).2.input = s.input ++ chunk := by
  have ⟨a, b⟩ := feed_spec hd (chunk := chunk) (chunk.size + 1) 0 s h (Nat.zero_le _) (by omega)
  rw [ByteArray.extract_zero_size] at b
  unfold Stream.write
  generalize s.feed d chunk (chunk.size + 1) 0 = s' at a b ⊢
  unfold Stream.take
  refine ⟨?_, b⟩
  obtain ⟨⟨before, first, past, stop, right, begins, processed, goes⟩, out, flushed, rest, room⟩ := a
  refine ⟨⟨before, first, past, stop, { right with }, begins, processed, ?_⟩, ⟨out.few, out.small⟩, flushed, rest, room⟩
  have same : bytesBits (sent ++ s'.out.bytes) ++ Zlib.Bits.list { s'.out with bytes := .empty } = bytesBits sent ++ s'.out.list := by
    unfold Zlib.Bits.list
    dsimp only
    rw [bytesBits_append, bytesBits_empty, List.nil_append, List.append_assoc]
  show Goes _ _ _ _ (bytesBits (sent ++ s'.out.bytes) ++ Zlib.Bits.list { s'.out with bytes := .empty }) _ _
  rw [same]
  exact goes

/-- spec 062 FR17: with the end of the input, all that went out is a stream that decodes to all of it. -/
theorem finish_spec {d : Dictionary} (hd : d.Right) {s : Stream} {sent : ByteArray} (h : s.Good rules sent) :
    Compression.Brotli.decode (sent ++ s.finish d) {} rules = ⟨s.input, (sent ++ s.finish d).size, .done⟩ := by
  obtain ⟨⟨before, first, past, stop, right, begins, processed, goes⟩, out, flushed, rest, room⟩ := h
  have size := begins.size
  have ⟨_, _, e3⟩ := encode_spec (rules := rules) hd (s := { s with input := before }) (s' := s) (isLast := true) right begins processed rfl rfl rfl rfl rfl out
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (fun h => absurd h (by decide))
  unfold Stream.finish
  generalize s.encode d true = enc at e3 ⊢
  rcases e3 with ⟨no, _⟩ | ⟨_, first', ⟨_, bits, list, written⟩, _⟩
  · exact absurd no (by decide)
  · rw [ite_eq_left rfl] at written
    obtain ⟨whole, bits₁, bits₂, state, parts, goes', last⟩ := written
    have all : bytesBits (sent ++ enc.out.bytes) = bytesBits sent ++ s.out.list ++ bits₁ ++ bits₂ := by
      have : enc.out.list = bytesBits enc.out.bytes := by
        unfold Zlib.Bits.list
        rw [whole]
        exact List.append_nil _
      rw [bytesBits_append, ← this, list, parts]
      simp only [List.append_assoc]
    rw [← pack_bytesBits (sent ++ enc.out.bytes), all]
    refine Compression.Brotli.compressed_streams_decode ⟨_, s.input.extract 0 s.input.size, state, _, .nothing, goes.trans ?_, ?_, ?_, rfl⟩
    · rw [List.length_append, bytesBits_length, Nat.zero_add]
      have := goes_moved goes' sent.size
      dsimp only at this
      rwa [begins.extract (by omega)] at this
    · have := last.moved (Compression.Brotli.steady_next rules .empty _ _) sent.size
      rw [List.length_append, List.length_append, bytesBits_length]
      rwa [← Nat.add_assoc] at this
    · exact ByteArray.extract_zero_size

end Compression.Encoders.Brotli
