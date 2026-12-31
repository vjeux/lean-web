import Compression.Encoders.WebKit
import Compression.Encoders.Zlib.EndLaws

/-!
# What `CompressionStream` writes in WebKit decodes to what a page wrote
-/

namespace Compression.Encoders.WebKit

open Compression.Deflate (Rules)

/-- The loop over ever larger rooms: all of the input is read, and what came out is the piece. At the end the whole stream has come out. -/
theorem compressZlib_spec {rules : Rules} (hr : 30 ≤ rules.distanceCodes) {format : StreamFormat} (input : ByteArray) (isLast : Bool) : ∀ (s : Zlib.Stream) (pos room : Nat) (out old all : ByteArray),
    s.Good rules (fun _ distance => distance ≤ 32768) old all → s.format = format → pos ≤ input.size → room ≠ 0 → (s.status = .finish → isLast = true ∧ input.size ≤ pos) →
    ∃ more old', (compressZlib s input isLast pos room out).1 = out ++ more ∧ old' ++ (compressZlib s input isLast pos room out).2.state.given = old ++ s.state.given ++ more ∧
      (compressZlib s input isLast pos room out).2.Good rules (fun _ distance => distance ≤ 32768) old' (all ++ input.extract pos input.size) ∧ (compressZlib s input isLast pos room out).2.format = format ∧
      (isLast = false → (compressZlib s input isLast pos room out).2.status ≠ .finish) ∧
      (isLast = true → (compressZlib s input isLast pos room out).2.status = .finish ∧ (compressZlib s input isLast pos room out).2.isClosed = true ∧
        (compressZlib s input isLast pos room out).2.state.out.bytes.size = 0) := by
  intro s pos room out old all h hf hp h0 hs
  have call := Zlib.deflate_good hr Zlib.reaches_all h input hp isLast h0 hs
  rw [compressZlib.eq_def]
  dsimp only
  generalize hc : s.deflate input pos isLast room = called at *
  obtain ⟨s₁, pos₁, says⟩ := called
  have c1 := call.low
  have c2 := call.high
  have c3 := call.good
  have c4 := call.format
  have c5 := call.finish
  have c6 := call.full
  have c7 := call.rest
  have c8 := call.ends
  dsimp only at c1 c2 c3 c4 c5 c6 c7 c8 ⊢
  -- What this call gave, when it is the last one.
  have last : pos₁ = input.size → (isLast = true → says = .streamEnd) → ∃ more old', out ++ s₁.state.given = out ++ more ∧ old' ++ s₁.state.given = old ++ s.state.given ++ more ∧
      s₁.Good rules (fun _ distance => distance ≤ 32768) old' (all ++ input.extract pos input.size) ∧ s₁.format = format ∧ (isLast = false → s₁.status ≠ .finish) ∧
      (isLast = true → s₁.status = .finish ∧ s₁.isClosed = true ∧ s₁.state.out.bytes.size = 0) := fun e1 e2 => by
    subst e1
    refine ⟨_, _, rfl, rfl, c3, c4.1.trans hf, fun hl hs' => ?_, fun hl => c8 (e2 hl)⟩
    have := (c5 hs').1
    rw [hl] at this
    cases this
  split
  · next hn =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hn
    exact last (Nat.le_antisymm c2 hn.1) fun hl => hn.2.resolve_left fun h => by rw [hl] at h; cases h
  · next hn =>
    split
    · next hl =>
      have hless := hl
      have room' : (if room < mostRoom then 2 * room else room) ≠ 0 := by split <;> omega
      obtain ⟨more, old', r1, r2, r3, r4, r5, r6⟩ := compressZlib_spec hr (format := format) input isLast s₁ pos₁ (if room < mostRoom then 2 * room else room) (out ++ s₁.state.given) _ _ c3
        (c4.1.trans hf) c2 room' c5
      refine ⟨s₁.state.given ++ more, old', by rw [r1, ByteArray.append_assoc], by rw [r2, ByteArray.append_assoc, ByteArray.append_assoc], ?_, r4, r5, r6⟩
      rwa [ByteArray.append_assoc, Zlib.extract_two _ c1 c2] at r3
    · next hless =>
      -- That a call gets no further, though something is left, doesn't happen.
      have roomy : s₁.state.room ≠ 0 := fun h0 => hless (c6 h0)
      exact last (c7 roomy).1 (c7 roomy).2
termination_by s pos => s.left input pos
decreasing_by exact hless

/-- The same with a piece that isn't there when it would be empty. -/
theorem encode_piece (s : Zlib.Stream) (input : ByteArray) (isLast : Bool) : joined (encode s input isLast).1 = (compressZlib s input isLast 0 (max input.size leastRoom) .empty).1 ∧
    (encode s input isLast).2 = (compressZlib s input isLast 0 (max input.size leastRoom) .empty).2 := by
  unfold encode
  generalize compressZlib s input isLast 0 (max input.size leastRoom) .empty = both
  obtain ⟨bytes, s'⟩ := both
  refine ⟨?_, rfl⟩
  dsimp only
  by_cases he : bytes.isEmpty = true
  · have : bytes = .empty := ByteArray.size_eq_zero_iff.1 (by simpa [ByteArray.isEmpty] using he)
    rw [ite_eq_left he, this]; rfl
  · rw [ite_eq_right he]; exact ByteArray.empty_append

theorem room_is (input : ByteArray) : max input.size leastRoom ≠ 0 := by
  have : leastRoom = 16384 := rfl
  omega

/-- What `CompressionStream` gives for some chunks, from a stream that has begun. -/
theorem pieces_spec {rules : Rules} (hr : 30 ≤ rules.distanceCodes) {format : StreamFormat} : ∀ (chunks : List ByteArray) (s : Zlib.Stream) (old all : ByteArray), s.Goes rules old all format →
    format.decodes rules (old ++ s.state.given ++ joined (pieces chunks s).flatten) (all ++ joined chunks)
  | [], s, old, all, h => by
    obtain ⟨more, old', r1, r2, r3, r4, _, r6⟩ := compressZlib_spec hr (format := format) .empty true s 0 (max ByteArray.empty.size leastRoom) .empty old all h.good h.format (Nat.le_refl _) (room_is _)
      fun hs => absurd hs h.running
    have ⟨e1, e2, e3⟩ := r6 rfl
    have ended := Zlib.ended_decodes r3 e1 e2 e3
    have ⟨p1, _⟩ := encode_piece s .empty true
    unfold pieces
    rw [r4, r2] at ended
    rw [show [(encode s .empty true).1].flatten = (encode s .empty true).1 by simp, p1, r1, ByteArray.empty_append]
    have none : joined [] = .empty := rfl
    rw [none, ByteArray.append_empty]
    rwa [ByteArray.extract_zero_size, ByteArray.append_empty] at ended
  | chunk :: chunks, s, old, all, h => by
    obtain ⟨more, old', r1, r2, r3, r4, r5, _⟩ := compressZlib_spec hr (format := format) chunk false s 0 (max chunk.size leastRoom) .empty old all h.good h.format (Nat.zero_le _) (room_is _)
      fun hs => absurd hs h.running
    have ⟨p1, p2⟩ := encode_piece s chunk false
    rw [← p2] at r2 r3 r4 r5
    rw [ByteArray.extract_zero_size] at r3
    have rest := pieces_spec hr chunks (encode s chunk false).2 old' (all ++ chunk) ⟨r3, r4, r5 rfl⟩
    unfold pieces
    dsimp only
    rw [r2] at rest
    rw [List.flatten_cons, joined_append, p1, r1, ByteArray.empty_append, ← ByteArray.append_assoc, joined_cons, ← ByteArray.append_assoc]
    exact rest

/-- spec 062 FR17, FR4: what `CompressionStream` writes in WebKit, in each of its formats and with any chunks, decodes to what the page wrote, and ends with the last byte. -/
theorem webkit_streams_decode_to_their_input {rules : Rules} (hr : 30 ≤ rules.distanceCodes) (format : StreamFormat) (chunks : List ByteArray) :
    format.decodes rules (joined (compress format chunks).flatten) (joined chunks) := by
  have := pieces_spec hr chunks (start format) .empty .empty (Zlib.start_goes rules format 5 config false)
  simpa [start, compress, ByteArray.empty_append] using this

end Compression.Encoders.WebKit
