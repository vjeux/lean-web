import Compression.Encoders.Given

/-!
# Tests of what each browser throws for a name and a chunk

What is expected was seen in the pinned browsers. The page of `cargo xtask differential compression/chromium` and its siblings asks each of them again, for names
and chunks of every kind, before it compares anything else.
-/

namespace Compression.Encoders.GivenTest

/-- spec 062 FR17: the names of formats, by the letters that each browser reads them with; `brotli` in Firefox and on Apple's systems only. -/
def names_of_formats : Bool :=
  lookedUp "chromium" .compress "gzip" == none && lookedUp "chromium" .decompress "deflate-raw" == none &&
  (lookedUp "chromium" .compress "brotli").map (·.said) == some "TypeError: Failed to construct 'CompressionStream': Unsupported compression format: 'brotli'" &&
  (lookedUp "chromium" .decompress "GZIP").map (·.said) == some "TypeError: Failed to construct 'DecompressionStream': Unsupported compression format: 'GZIP'" &&
  lookedUp "firefox" .compress "brotli" == none && lookedUp "firefox" .decompress "brotli" == none &&
  (lookedUp "firefox" .compress "zstd").map (·.said) == some "TypeError: CompressionStream constructor: 'zstd' (value of argument 1) is not a valid value for enumeration CompressionFormat." &&
  lookedUp "webkit" .compress "GZIP" == none && lookedUp "webkit" .decompress "Deflate-Raw" == none &&
  (lookedUp "webkit" .compress "Brotli").map (·.said) == some "NotSupportedError: Unsupported algorithm" &&
  (lookedUp "webkit" .decompress "zstd").map (·.said) == some "TypeError: DecompressionStream requires a single argument with the value 'brotli', 'deflate', 'deflate-raw', or 'gzip'."

#guard names_of_formats

/-- spec 062 FR17: chunks that are no buffers, shared or resizable ones, and those that are too large for the bindings: in Chromium from 2³¹ − 2²¹ + 1 bytes on,
a `RangeError`; in Firefox from 2³¹ bytes on. WebKit takes any size. -/
def chunks_of_each_kind : Bool :=
  checked "chromium" (.buffer 3) == none && checked "chromium" (.buffer Chromium.mostChunk true) == none &&
  (checked "chromium" (.buffer (Chromium.mostChunk + 1) true)).map (·.said) == some "RangeError: The ArrayBuffer/ArrayBufferView size exceeds the supported range." &&
  (checked "chromium" (.shared true)).map (·.said) == some "TypeError: The provided ArrayBufferView value must not be shared." &&
  (checked "chromium" .other).map (·.said) == some "TypeError: The provided value is not of type '(ArrayBuffer or ArrayBufferView)'." &&
  checked "firefox" (.buffer (2 ^ 31 - 1)) == none &&
  (checked "firefox" (.buffer (2 ^ 31))).map (·.said) == some "TypeError: ArrayBuffer branch of (ArrayBufferView or ArrayBuffer) can't be an ArrayBuffer or an ArrayBufferView larger than 2 GB" &&
  (checked "firefox" (.resizable true)).map (·.said) == some "TypeError: ArrayBufferView branch of (ArrayBufferView or ArrayBuffer) can't be a resizable ArrayBuffer or ArrayBufferView" &&
  checked "webkit" (.buffer (2 ^ 32 + 5)) == none && (checked "webkit" .hasBuffer).map (·.said) == some "TypeError: Type error" &&
  (checked "webkit" (.shared false)).map (·.said) == some "TypeError: Invalid type should be ArrayBuffer"

#guard chunks_of_each_kind

end Compression.Encoders.GivenTest
