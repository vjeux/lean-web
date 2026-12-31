import Compression.Encoders.Chromium
import Compression.Encoders.Zlib.EndLaws

/-!
# What `CompressionStream` writes in Chromium decodes to what a page wrote
-/

namespace Compression.Encoders.Chromium

open Compression.Deflate (Rules)

/-- The loop over the buffers: all of the input is read, and what came out is in the pieces. At the end the whole stream has come out. -/
theorem deflate_spec {rules : Rules} (hr : 30 ≤ rules.distanceCodes) {format : StreamFormat} (input : ByteArray) (isLast : Bool) : ∀ (s : Zlib.Stream) (pos : Nat) (got : List ByteArray) (old all : ByteArray),
    s.Good rules (fun _ distance => distance ≤ 32768) old all → s.format = format → pos ≤ input.size → (s.status = .finish → isLast = true ∧ input.size ≤ pos) →
    ∃ more old', (deflate s input isLast pos got).1 = got.reverse ++ more ∧ old' ++ (deflate s input isLast pos got).2.state.given = old ++ s.state.given ++ joined more ∧
      (deflate s input isLast pos got).2.Good rules (fun _ distance => distance ≤ 32768) old' (all ++ input.extract pos input.size) ∧ (deflate s input isLast pos got).2.format = format ∧
      (isLast = false → (deflate s input isLast pos got).2.status ≠ .finish) ∧
      (isLast = true → (deflate s input isLast pos got).2.status = .finish ∧ (deflate s input isLast pos got).2.isClosed = true ∧ (deflate s input isLast pos got).2.state.out.bytes.size = 0) := by
  intro s pos got old all h hf hp hs
  have call := Zlib.deflate_good hr Zlib.reaches_all h input hp isLast (room := bufferSize) (by decide) hs
  rw [deflate.eq_def]
  dsimp only
  generalize hc : s.deflate input pos isLast bufferSize = called at *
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
  -- An empty buffer is no piece, and adds nothing.
  have piece : ∃ own, (if s₁.state.given.isEmpty then got else s₁.state.given :: got) = own ++ got ∧ joined own.reverse = s₁.state.given := by
    by_cases he : s₁.state.given.isEmpty = true
    · exact ⟨[], by rw [ite_eq_left he]; rfl, by
        have : s₁.state.given = .empty := ByteArray.size_eq_zero_iff.1 (by simpa [ByteArray.isEmpty] using he)
        rw [this]; rfl⟩
    · exact ⟨[s₁.state.given], by rw [ite_eq_right he]; rfl, by show ByteArray.empty ++ _ = _; exact ByteArray.empty_append⟩
  obtain ⟨own, hown, hjoin⟩ := piece
  rw [hown]
  split
  · next hn =>
    have hless := hn.2
    obtain ⟨more, old', r1, r2, r3, r4, r5, r6⟩ := deflate_spec hr (format := format) input isLast s₁ pos₁ (own ++ got) _ _ c3 (c4.1.trans hf) c2 c5
    refine ⟨own.reverse ++ more, old', ?_, ?_, ?_, r4, r5, r6⟩
    · rw [r1, List.reverse_append, List.append_assoc]
    · rw [r2, joined_append, hjoin, ByteArray.append_assoc, ByteArray.append_assoc]
    · rwa [ByteArray.append_assoc, Zlib.extract_two _ c1 c2] at r3
  · next hn =>
    -- The last buffer isn't full.
    have room : s₁.state.room ≠ 0 := fun h0 => hn ⟨h0, c6 h0⟩
    have ⟨e1, e2⟩ := c7 room
    subst e1
    refine ⟨own.reverse, old ++ s.state.given, by rw [List.reverse_append], by rw [hjoin], c3, c4.1.trans hf, fun hl hs' => ?_, fun hl => c8 (e2 hl)⟩
    have := (c5 hs').1
    rw [hl] at this
    cases this
termination_by s pos => s.left input pos
decreasing_by exact hless

/-- What `CompressionStream` gives for some chunks, from a stream that has begun. -/
theorem pieces_spec {rules : Rules} (hr : 30 ≤ rules.distanceCodes) {format : StreamFormat} : ∀ (chunks : List ByteArray) (s : Zlib.Stream) (old all : ByteArray), s.Goes rules old all format →
    format.decodes rules (old ++ s.state.given ++ joined (pieces chunks s).flatten) (all ++ joined chunks)
  | [], s, old, all, h => by
    obtain ⟨more, old', r1, r2, r3, r4, _, r6⟩ := deflate_spec hr (format := format) .empty true s 0 [] old all h.good h.format (Nat.le_refl _) fun hs => absurd hs h.running
    have ⟨e1, e2, e3⟩ := r6 rfl
    have ended := Zlib.ended_decodes r3 e1 e2 e3
    unfold pieces
    rw [r4, r2] at ended
    rw [r1]
    simpa [ByteArray.extract_same, joined] using ended
  | chunk :: chunks, s, old, all, h => by
    obtain ⟨more, old', r1, r2, r3, r4, r5, _⟩ := deflate_spec hr (format := format) chunk false s 0 [] old all h.good h.format (Nat.zero_le _) fun hs => absurd hs h.running
    rw [ByteArray.extract_zero_size] at r3
    have rest := pieces_spec hr chunks (deflate s chunk false 0 []).2 old' (all ++ chunk) ⟨r3, r4, r5 rfl⟩
    unfold pieces
    dsimp only
    rw [r2] at rest
    rw [List.flatten_cons, joined_append, r1, List.reverse_nil, List.nil_append, ← ByteArray.append_assoc, joined_cons, ← ByteArray.append_assoc]
    exact rest

/-- spec 062 FR17, FR4: what `CompressionStream` writes in Chromium, in each of its formats and with any chunks, decodes to what the page wrote, and ends with the last byte. -/
theorem chromium_streams_decode_to_their_input {rules : Rules} (hr : 30 ≤ rules.distanceCodes) (format : StreamFormat) (chunks : List ByteArray) :
    format.decodes rules (joined (compress format chunks).flatten) (joined chunks) := by
  have := pieces_spec hr chunks (start format) .empty .empty (Zlib.start_goes rules format 6 config true)
  simpa [start, compress, ByteArray.empty_append] using this

end Compression.Encoders.Chromium
