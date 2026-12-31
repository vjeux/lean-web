import Compression.Encoders.ChromiumLaws
import Compression.Encoders.Firefox

/-!
# What `CompressionStream` writes in Firefox decodes to what a page wrote

For the formats of zlib. The loop is Chromium's, and so is what is known of it.
-/

namespace Compression.Encoders.Firefox

/-- spec 062 FR17, FR4: what `CompressionStream` writes in Firefox, in each of zlib's formats and with any chunks, decodes to what the page wrote, and ends with the last byte. -/
theorem firefox_streams_decode_to_their_input {rules : Compression.Deflate.Rules} (hr : 30 ≤ rules.distanceCodes) (format : StreamFormat) (chunks : List ByteArray) :
    format.decodes rules (joined (compress format chunks).flatten) (joined chunks) := by
  have := Chromium.pieces_spec hr chunks (start format) .empty .empty (Zlib.start_goes rules format 6 config false)
  simpa [start, compress, ByteArray.empty_append] using this

end Compression.Encoders.Firefox
