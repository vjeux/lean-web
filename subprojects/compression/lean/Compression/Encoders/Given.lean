import Compression.Encoders.Zlib.Stream

/-!
# What a page gives the constructors and the streams of each browser

The Compression Standard names a format by a string, and a page writes chunks that are to be buffers. What a browser says to a name that it doesn't have,
and to a chunk that is no buffer, comes from its bindings of Web IDL and from its own files. Here it is as the pinned browsers show it, in the order in which
they look at things. A page's value is told by what it is; of a string, the name itself.

What the page gets is a `TypeError` with these words, or, where it says so, another error.

What Chromium says to a name follows this file of Chromium 159.0.8154.112; the rest was seen in the browsers:
<https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/compression/compression_format.cc>.
-/

namespace Compression.Encoders

/-- What a page writes to a stream, as the bindings see it. A buffer that was given away to another thread is one without bytes. -/
inductive Chunk where
  /-- An `ArrayBuffer`, or a view of one if `isView`, with so many bytes. -/
  | buffer (size : Nat) (isView : Bool := false)
  /-- A `SharedArrayBuffer`, or a view of one. -/
  | shared (isView : Bool)
  /-- An `ArrayBuffer` that can grow, or a view of one. -/
  | resizable (isView : Bool)
  /-- Any other value: a string, a number, `null`, `undefined`, or an object that isn't a buffer. -/
  | other
  /-- An object that isn't a buffer and has a property `buffer` that is an `ArrayBuffer`. Only WebKit's script looks at it. -/
  | hasBuffer
deriving Repr, DecidableEq

/-- What is thrown: its kind, and its words. -/
structure Thrown where
  kind : String := "TypeError"
  message : String
deriving Repr, DecidableEq

/-- How a page sees it. -/
def Thrown.said (t : Thrown) : String := s!"{t.kind}: {t.message}"

/-- Which stream is made. -/
inductive Side where
  | compress
  | decompress
deriving Repr, DecidableEq

/-- Its name in a page. -/
def Side.name : Side → String
  | .compress => "CompressionStream"
  | .decompress => "DecompressionStream"

/-! ## Chromium -/

namespace Chromium

/-- `LookupCompressionFormat` in `compression_format.cc`, with what the bindings put before what it throws. Other than the Compression Standard, which has
`brotli` among its formats, Chromium has only those of zlib. -/
def lookup (side : Side) (name : String) : Except Thrown StreamFormat :=
  match StreamFormat.named name with
  | some format => .ok format
  | none => .error { message := s!"Failed to construct '{side.name}': Unsupported compression format: '{name}'" }

/-- The most bytes that a buffer has which the bindings take: 2³¹ − 2²¹, as the pinned Chromium showed. -/
def mostChunk : Nat := 2 ^ 31 - 2 ^ 21

/-- What the bindings of `Transform` in `DeflateTransformer` and `InflateTransformer` say of a chunk (`V8BufferSource::Create`). They take no buffer of more than
`mostChunk` bytes, so the check in `Transform` for chunks of 2³² bytes and more is never reached. -/
def check : Chunk → Option Thrown
  | .buffer size _ => if size ≤ mostChunk then none else some { kind := "RangeError", message := "The ArrayBuffer/ArrayBufferView size exceeds the supported range." }
  | .shared false => some { message := "Failed to convert value to 'ArrayBuffer'." }
  | .shared true => some { message := "The provided ArrayBufferView value must not be shared." }
  | .resizable false => some { message := "The provided ArrayBuffer value must not be resizable." }
  | .resizable true => some { message := "The provided ArrayBufferView value must not be resizable." }
  | .other | .hasBuffer => some { message := "The provided value is not of type '(ArrayBuffer or ArrayBufferView)'." }

end Chromium

/-! ## Firefox -/

namespace Firefox

/-- The enumeration `CompressionFormat` of `CompressionStream.webidl`, as the bindings read it, and `CompressionStream::Constructor` and
`DecompressionStream::Constructor`, which take `zstd` only from Firefox's own pages and pdf.js, and for a `CompressionStream` never. -/
def lookup (side : Side) (name : String) : Except Thrown (Option StreamFormat) :=
  let refused : Except Thrown (Option StreamFormat) :=
    .error { message := s!"{side.name} constructor: '{name}' (value of argument 1) is not a valid value for enumeration CompressionFormat." }
  match name, StreamFormat.named name with
  | "brotli", _ => .ok none
  | _, some format => .ok (some format)
  | _, none => refused

/-- The branch of the union that the bindings tried. -/
def branch (isView : Bool) : String := if isView then "ArrayBufferView" else "ArrayBuffer"

/-- What the bindings say of a chunk: `OwningBufferSource::Init` takes a buffer of fewer than 2³¹ bytes that is neither shared nor resizable. -/
def check : Chunk → Option Thrown
  | .buffer size isView => if size < 2 ^ 31 then none
    else some { message := s!"{branch isView} branch of (ArrayBufferView or ArrayBuffer) can't be an ArrayBuffer or an ArrayBufferView larger than 2 GB" }
  | .shared isView => some { message := s!"{branch isView} branch of (ArrayBufferView or ArrayBuffer) can't be a SharedArrayBuffer or an ArrayBufferView backed by a SharedArrayBuffer" }
  | .resizable isView => some { message := s!"{branch isView} branch of (ArrayBufferView or ArrayBuffer) can't be a resizable ArrayBuffer or ArrayBufferView" }
  | .other | .hasBuffer => some { message := "Value could not be converted to any of: ArrayBufferView, ArrayBuffer." }

end Firefox

/-! ## WebKit -/

namespace WebKit

/-- `initializeCompressionStream` and `initializeDecompressionStream` of `CompressionStream.js` and `DecompressionStream.js`, with `create` of
`CompressionStreamEncoder` and `DecompressionStreamDecoder`: the name in small letters, and `brotli` only on Apple's systems. -/
def lookup (side : Side) (name : String) : Except Thrown StreamFormat :=
  if name.toLower = "brotli" then .error { kind := "NotSupportedError", message := "Unsupported algorithm" }
  else match StreamFormat.named name.toLower with
    | some format => .ok format
    | none => .error { message := s!"{side.name} requires a single argument with the value 'brotli', 'deflate', 'deflate-raw', or 'gzip'." }

/-- What `transformAlgorithm` of those scripts says of a chunk before it calls the encoder or the decoder: an object that is a buffer or has one. A
`SharedArrayBuffer` is none. An object whose `buffer` is an `ArrayBuffer` gets past the script, and then the bindings of `encode` and `decode` refuse it.
A buffer may have any size. Of one with 2³² bytes or more zlib gets only as many as its size has beyond a multiple of 2³², since `avail_in` has 32 bits; `Encoders.WebKit`
and `Decoders.WebKit` take chunks of fewer bytes. -/
def check : Chunk → Option Thrown
  | .buffer .. => none
  | .resizable _ => some { message := "Resizable ArrayBuffer is not allowed" }
  | .hasBuffer => some { message := "Type error" }
  | .shared _ | .other => some { message := "Invalid type should be ArrayBuffer" }

end WebKit

/-! ## What a page is told -/

/-- What a browser throws for a name, when it makes a stream: `none` when it makes one. -/
def lookedUp (browser : String) (side : Side) (name : String) : Option Thrown :=
  match browser with
  | "chromium" => match Chromium.lookup side name with | .error t => some t | .ok _ => none
  | "firefox" => match Firefox.lookup side name with | .error t => some t | .ok _ => none
  | _ => match WebKit.lookup side name with | .error t => some t | .ok _ => none

/-- What it throws for a chunk, before the encoder or the decoder sees it. -/
def checked (browser : String) : Chunk → Option Thrown :=
  match browser with
  | "chromium" => Chromium.check
  | "firefox" => Firefox.check
  | _ => WebKit.check

end Compression.Encoders
