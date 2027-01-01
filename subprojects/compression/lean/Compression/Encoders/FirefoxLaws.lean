import Compression.Encoders.Brotli.StreamLaws
import Compression.Encoders.ChromiumLaws
import Compression.Encoders.Firefox

/-!
# What `CompressionStream` writes in Firefox decodes to what a page wrote

For the formats of zlib the loop is Chromium's, and so is what is known of it. Brotli has a format and an encoder of its own.
-/

namespace Compression.Encoders.Firefox

/-- spec 062 FR17, FR4: what `CompressionStream` writes in Firefox, in each of zlib's formats and with any chunks, decodes to what the page wrote, and ends with the last byte. -/
theorem firefox_streams_decode_to_their_input {rules : Compression.Deflate.Rules} (hr : 30 ≤ rules.distanceCodes) (format : StreamFormat) (chunks : List ByteArray) :
    format.decodes rules (joined (compress format chunks).flatten) (joined chunks) := by
  have := Chromium.pieces_spec hr chunks (start format) .empty .empty (Zlib.start_goes rules format 6 config false)
  simpa [start, compress, ByteArray.empty_append] using this

/-! ## Brotli -/

/-- The buffers of some bytes have all of them, in their order. -/
theorem joined_inBuffers (bytes : ByteArray) : joined (inBuffers bytes) = bytes := by
  have go : ∀ n : Nat, joined ((List.range n).map fun i => bytes.extract (16384 * i) (16384 * (i + 1))) = bytes.extract 0 (16384 * n) := by
    intro n
    induction n with
    | zero => exact (ByteArray.extract_same ..).symm
    | succ n ih =>
      rw [List.range_succ, List.map_append, joined_append, ih, List.map_cons, List.map_nil, joined_cons]
      show _ ++ (_ ++ ByteArray.empty) = _
      rw [ByteArray.append_empty, ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right (by omega)]
  unfold inBuffers
  rw [go]
  apply ByteArray.ext_getElem
  · rw [ByteArray.size_extract]; omega
  · intro i h1 h2
    rw [ByteArray.getElem_extract]; congr 1; omega

/-- What `CompressionStream` gives for some chunks, from an encoder that has begun. -/
theorem brotliPieces_spec {rules : Compression.Brotli.Rules} {d : Brotli.Dictionary} (hd : d.Right) : ∀ (chunks : List ByteArray) (s : Brotli.Stream) (sent : ByteArray), s.Good rules sent →
    Compression.Brotli.decode (sent ++ joined (brotliPieces d chunks s).flatten) {} rules = ⟨s.input ++ joined chunks, (sent ++ joined (brotliPieces d chunks s).flatten).size, .done⟩
  | [], s, sent, h => by
    have := Brotli.finish_spec hd h
    unfold brotliPieces
    rw [List.flatten_cons, List.flatten_nil, List.append_nil, joined_inBuffers]
    show _ = (⟨s.input ++ ByteArray.empty, _, _⟩ : Decoded Compression.Brotli.Error)
    rw [ByteArray.append_empty]
    exact this
  | chunk :: chunks, s, sent, h => by
    have ⟨good, input⟩ := Brotli.write_spec hd h chunk
    have rest := brotliPieces_spec hd chunks (s.write d chunk).2 (sent ++ (s.write d chunk).1) good
    unfold brotliPieces
    dsimp only
    rw [input] at rest
    rw [List.flatten_cons, joined_append, joined_inBuffers, ← ByteArray.append_assoc, joined_cons, ← ByteArray.append_assoc]
    exact rest

/-- spec 062 FR17, FR4: what `CompressionStream("brotli")` writes in Firefox, with any chunks, decodes to what the page wrote, and ends with the last byte. That holds by RFC 7932 and by the rules that the reference decoder has. -/
theorem firefox_brotli_streams_decode_to_their_input (rules : Compression.Brotli.Rules) (chunks : List ByteArray) :
    Compression.Brotli.decode (joined (compressBrotli chunks).flatten) {} rules = ⟨joined chunks, (joined (compressBrotli chunks).flatten).size, .done⟩ := by
  have := brotliPieces_spec (rules := rules) (d := dictionary.get) (Brotli.dictionary_right (2 ^ 15)) chunks {} .empty (Brotli.start_good rules)
  rw [ByteArray.empty_append, show ({} : Brotli.Stream).input = .empty from rfl, ByteArray.empty_append] at this
  exact this

end Compression.Encoders.Firefox
