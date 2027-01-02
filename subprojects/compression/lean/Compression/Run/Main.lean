import Compression.Brotli.Container
import Compression.Deflate.Negotiation
import Compression.Deflate.Send
import Compression.Deflate.Wrapped
import Compression.Coding
import Compression.Decoders.Chromium
import Compression.Decoders.Firefox
import Compression.Decoders.FirefoxBrotli
import Compression.Decoders.WebKit
import Compression.Encoders.Chromium
import Compression.Encoders.Firefox
import Compression.Encoders.Given
import Compression.Encoders.WebKit
import Compression.Gzip
import Compression.Lzw.Expand
import Compression.XxHash.Digest
import Compression.Zlib
import Compression.Zstd.Compress
import Protocol.Batch

/-!
# The decoders, for the suites (spec 062 FR5)

`lean-web-compression` answers a line of JSON for each line of JSON:

* it is asked `{"format": …, "data": "<hexadecimal digits>"}`, and may be told `"rules": "reference"`, where the text and the
  reference decoder are not the same, `"dictionary": "<digits>"`, and the limits `"output": <bytes>` and `"window": <bytes>`. LZW
  has no reference decoder, and takes the rules `"wuffs"`, `"firefox"` and `"webkit"`; the minimum code size of an image is its
  `"size"`. The format `"gif"` has the `"images"` of a file, each with a `"size"`, its `"data"` and how many values it has, its
  `"area"`;
* it answers `{"ended": …, "used": …, "seen": …, "size": …, "crc32": …}`: how the run ended (`done`, `needsInput`, `limit.` and
  its name, `error.` and its name), how many bytes were used, how many it takes to see that end, and the size and the CRC-32 of
  the output. With `"crc64": true` it gives the CRC-64 too, which the names of some published streams have, and with
  `"show": <bytes>` the `"output"` itself, if it is no longer than that. With `"written": true` a stream of `"deflate"`, `"zlib"` or `"zstd"` says too
  whether a compressor may write it by its text (`"written"`), and a frame of Zstandard whether it may be given to anybody then (`"public"`). Each of the images of a file has an answer of its own
  in `"images"`.

What is no stream by itself has a format and an answer of its own:

* `"brotli-shared"` has `"dictionaries"`, each `{"serialized": …, "data": …}` (RFC 9841 §3, §5), and `"large": true` for large windows. The answer
  is that of a stream, or ends with `refused.` and what is wrong with a dictionary. The rules `"reference-crossing"` are those of the
  reference decoder but for the end of the LZ77 dictionary, which a copy may cross as the text says.
* `"container"` is a file in the framing format (§8), with `"known"`, the dictionaries that the user has, each `{"hash": …, "data": …}`. The
  answer has its `"resources"`, its `"metadata"`, and the types of its `"chunks"` but for padding.
* `"messages"` are payloads of one side in `"payloads"`, each of them bytes or a list of fragments, with `"bits"` for the window, `"noTakeover"`
  (RFC 7692 §7.2.2). The answer has the `"messages"`, up to the first that is none. With the window of the messages before them in `"past"`, it has
  that of the next ones too.
* `"compress-messages"` has `"inputs"` and the same agreement, and gives `"payloads"` that say them (§7.2.1).
* `"negotiation"` has an `"offer"`, and the `"response"` to it if there is one: parameters, each `[<name>, <value or null>]`. The answer is
  what a server says to the offer, and what the client makes of the response (§7.1).
* `"dcb"` and `"dcz"` are bodies (RFC 9842) with their `"dictionary"` and its `"hash"`.
* `"body"` is the body of a response with its `"codings"`, and its media type (`"type"`), and a `"dictionary"` with its `"hash"`, if there is one. It takes the rules `"chromium"`,
  `"firefox"` and `"webkit"`, with `"inPieces": true` when not all of it is there at the beginning, and `"first"` with how many bytes of it come with the head
  of the response.
* Zstandard by the rules `"reference"` is what the reference decoder makes of a frame that comes in pieces, or, with `"atOnce": true`, that it decodes at once; and by
  these rules or a browser's it is as on a processor that has that decoder's fast loop, or, with `"slow": true`, on another one, and takes a Raw_Block at once, or
  `"piece"` bytes of it at a time.
* `"compress"` has the `"chunks"` that a page writes to a `CompressionStream` with the format `"to"`, and the rules `"chromium"`, `"firefox"` or `"webkit"`. The answer has the `"pieces"`: a list for each chunk, and one for the end.
* `"decompress"` has the `"chunks"` that a page writes to a `DecompressionStream` with the format `"from"`, and the same rules. The answer has the `"pieces"` too, up to those of the chunk with which the stream fails, and then the `"message"` of
  its `TypeError`.
* `"blocks"` and `"clusters"` are two steps of Firefox's Brotli by themselves, which the suite `written` asks for: `"blocks"` has some `"symbols"` `"of"` the `literals`, the `commands` or the `distances`, and the answer how many `"types"` of blocks there
  are and the `"blocks"`, each `[<type>, <length>]`; `"clusters"` has `"histograms"`, each a list of how often each symbol comes up, and the answer the `"clusters"` that are left and `"which"` of them each histogram has.
* `"given"` is what a page gives a browser of `"rules"`: a `"name"` of a format for a stream on the `"side"` `"compress"` or `"decompress"`, or a `"chunk"` that it writes, `{"kind": …, "size": …, "view": …}` with the kinds
  `buffer`, `shared`, `resizable`, `other` and `hasBuffer`. The answer has the `"thrown"` error as the page shows it, or `null`.
* `"xxhash"` has the `"digest"`: `xxh32`, `xxh64`, `xxh3` or `xxh128`, and the `"seed"` or the `"secret"` or both.
-/

namespace Compression.Run

open Protocol (Json)

/-- The name of a value without arguments, or of one inside of another, with a dot between the words. -/
def nameOf {α : Type} [Repr α] (a : α) : String :=
  let words := (toString (repr a)).splitOn " " |>.map fun word => (word.splitOn ".").getLastD word
  ".".intercalate (words.map fun word => (word.replace "(" "").replace ")" "")

/-- How a run ended. -/
def ending {ε : Type} [Repr ε] : End ε → String
  | .done => "done"
  | .needsInput => "needsInput"
  | .limit l => s!"limit.{nameOf l}"
  | .error e => s!"error.{nameOf e}"

/-- The fewest bytes from `low` on with which a decoder says what is wrong, if `high` are enough: an error stays one whatever
follows (`Format.decode_refused`). A part of a file may be a whole file. -/
def fewest {ε : Type} (decode : ByteArray → Decoded ε) (data : ByteArray) : (fuel low high : Nat) → Nat
  | 0, _, high => high
  | fuel + 1, low, high =>
    if low ≥ high then high
    else
      let middle := (low + high) / 2
      match (decode (data.extract 0 middle)).ended with
      | .needsInput | .done => fewest decode data fuel (middle + 1) high
      | _ => fewest decode data fuel low middle

/-- The CRC-64 that the .xz format uses, bit after bit, in hexadecimal digits. -/
def crc64 (bytes : ByteArray) : String :=
  let step (crc : UInt64) := if crc &&& 1 = 0 then crc >>> 1 else crc >>> 1 ^^^ 0xC96C5795D7870F42
  let crc := bytes.foldl (init := (0 : UInt64) - 1) fun crc b =>
    step (step (step (step (step (step (step (step (crc ^^^ b.toUInt64))))))))
  let digits := String.ofList (Nat.toDigits 16 (crc ^^^ ((0 : UInt64) - 1)).toNat)
  "".pushn '0' (16 - digits.length) ++ digits

/-- Whether a compressor may write a stream: one of the format with only what the text lets compressors write (`Deflate.written` and its like), and nothing behind it. -/
def isWritten {σ ε : Type} (written : Format σ ε) (stream : ByteArray) : Bool := ((written.decode stream).whole? stream).isSome

/-- What a decoder makes of some bytes, with `more` that is said of them. An output of up to `shown` bytes is shown. -/
def answer {ε : Type} [Repr ε] (decode : ByteArray → Decoded ε) (data : ByteArray) (hasCrc64 : Bool) (shown : Option Nat) (more : List (String × Json)) :
    Json :=
  let d := decode data
  let seen := match d.ended with
    | .done => d.used
    | .needsInput => data.size
    | .limit _ | .error _ => fewest decode data 64 0 data.size
  .obj ([("ended", .str (ending d.ended)), ("used", .num d.used), ("seen", .num seen), ("size", .num d.output.size),
    ("crc32", .num (Crc32.of d.output).toNat)] ++ (if hasCrc64 then [("crc64", .str (crc64 d.output))] else []) ++
    (if shown.any (d.output.size ≤ ·) then [("output", .ofHex d.output)] else []) ++ more)

/-- What the images of a GIF come to, one after the other: how each ends, and its values. The table goes from one to the next, for
Firefox has only one; whether the next image sees it is in the rules. -/
def images (rules : Lzw.Rules) : List (Nat × ByteArray × Nat) → Lzw.Table → List Json
  | [], _ => []
  | (size, codes, area) :: rest, table =>
    let d := Lzw.expand size codes {} rules table (some area)
    .obj [("ended", .str (ending d.ended)), ("output", .ofHex d.output)] ::
      images rules rest (if rules.startsAnew then #[] else d.table)

/-- A field that may be missing. -/
def optional {α : Type} (name : String) (as : Json → Option α) (request : Json) : Except String (Option α) :=
  match request.field? name with
  | none => .ok none
  | some _ => some <$> request.get name as

/-- An image of a request: its minimum code size, its codes, and how many values it has. -/
def image? (image : Json) : Option (Nat × ByteArray × Nat) := do
  return (← image.field? "size" >>= Json.nat?, ← image.field? "data" >>= Json.hex?, ← image.field? "area" >>= Json.nat?)

/-- Items of a list, each by what reads it. -/
def items {α : Type} (name : String) (item : Json → Option α) (request : Json) : Except String (List α) :=
  request.get name fun all => all.arr? >>= (·.mapM item)

/-- A field that is true. -/
def isSet (name : String) (request : Json) : Bool := (request.field? name >>= Json.bool?).getD false

/-! ## Shared dictionaries and files (RFC 9841) -/

/-- What `Compression.Brotli.decode` makes of a stream with some dictionaries, or what is wrong with the first of these that is none. -/
def shared (request : Json) (rules : Brotli.DictionaryStream) : Except String (Except String Brotli.Shared) := do
  let all ← items "dictionaries" (fun d => do return (← d.field? "serialized" >>= Json.bool?, ← d.field? "data" >>= Json.hex?)) request
  return do
    let read ← all.mapM fun (isSerialized, bytes) => do
      if !isSerialized then return (false, { bytes })
      return (true, ← (Brotli.SharedStream.read bytes rules).mapError fun e => s!"refused.{nameOf e}")
    if Gen.Brotli.Shared.mostPrefixes < Brotli.Shared.prefixes read then throw "refused.tooManyDictionaries"
    return .join (read.map (·.2))

/-- The fields of metadata. -/
def fieldsOf (all : List Brotli.Container.Attribute) : Json :=
  .arr (all.map fun a => .arr [.ofHex a.code.toByteArray, .ofHex a.contents])

/-- What is in a file. -/
def container (request : Json) (data : ByteArray) (rules : Brotli.Rules) (limits : Limits) : Except String Json := do
  let known ← items "known" (fun d => do return (← d.field? "hash" >>= Json.hex?, ← d.field? "data" >>= Json.hex?)) request
  let env : Brotli.Container.Environment :=
    { dictionary := fun code => (known.find? (·.1 = code)).map (·.2), rules, limits }
  return match Brotli.Container.read data env with
  | .error e => .obj [("ended", .str s!"error.{nameOf e}")]
  | .ok file => .obj [("ended", .str "done"), ("metadata", fieldsOf file.metadata), ("resources", .arr (file.resources.map fun r => .obj
      [("data", .ofHex r.contents), ("hidden", .bool r.isHidden), ("hash", (r.hash.map Json.ofHex).getD .null),
        ("metadata", fieldsOf r.metadata), ("footer", fieldsOf r.footer)])),
      ("chunks", .arr (file.chunks.map (.num ·.header.type.number)))]

/-! ## Messages of WebSocket (RFC 7692) -/

/-- What was agreed on for one side. -/
def agreement (request : Json) : Except String Deflate.Agreement := do
  return { windowBits := ← request.get "bits" Json.nat?, noTakeover := isSet "noTakeover" request }

/-- The messages up to the first that is none, for nobody reads a connection that has failed, and the window after them. -/
def messages (limits : Limits) (rules : Deflate.Rules) (a : Deflate.Agreement) (window : ByteArray) (payloads : List (List ByteArray)) : List Json × ByteArray :=
  let all := Deflate.messagesBy (fun fragments window => Deflate.message.ofFragments fragments limits rules a window) a window payloads
  let good := all.takeWhile (·.ended matches .done)
  let shown (d : Decoded Deflate.Error) : Json := .obj [("ended", .str (ending d.ended)), ("size", .num d.output.size), ("crc32", .num (Crc32.of d.output).toNat)]
  ((all.take (good.length + 1)).map shown, good.foldl (fun window d => a.next window d.output) window)

/-- The fragments of a payload: a list of them, or all of it as one. -/
def fragments? (payload : Json) : Option (List ByteArray) :=
  match payload.arr? with
  | some all => all.mapM Json.hex?
  | none => do return [← payload.hex?]

/-- The parameters of an offer or a response. -/
def parameters (name : String) (request : Json) : Except String (Option Deflate.Parameters) :=
  match request.field? name with
  | none | some .null => .ok none
  | some _ => some <$> items name (fun p => do
      match ← p.arr? with
      | [name, value] => return (← name.str?, ← if value == .null then some none else some <$> value.str?)
      | _ => none) request

/-- What the parameters of an extension say. -/
def said (s : Deflate.Said) : Json :=
  .arr (s.parameters.map fun (name, value) => .arr [.str name, (value.map Json.str).getD .null])

/-- What was agreed on for the server's messages and for the client's. -/
def agreed (both : Deflate.Agreement × Deflate.Agreement) : Json :=
  .arr ([both.1, both.2].map fun a => .obj [("bits", .num a.windowBits), ("noTakeover", .bool a.noTakeover)])

/-- What a server answers to an offer, and what the client makes of the response. -/
def negotiation (request : Json) : Except String Json := do
  let some offer ← parameters "offer" request | .error "no offer"
  let response ← parameters "response" request
  let failed (e : Deflate.ParameterError) : Json := .str s!"error.{nameOf e}"
  match Deflate.Said.of .offer offer with
  | .error e => return .obj [("answer", failed e)]
  | .ok offer =>
    let answer := (Deflate.Server.answer {} offer).elim Json.null said
    let heard : Json := match response with
      | none => .null
      | some response => match Deflate.Said.of .response response >>= Deflate.agreed offer with
        | .error e => failed e
        | .ok both => agreed both
    return .obj [("answer", answer), ("agreed", heard)]

/-! ## Digests -/

/-- What a digest of xxHash is of some bytes, in hexadecimal digits with the highest first. -/
def digest (request : Json) (data : ByteArray) : Except String String := do
  let digits (count n : Nat) : String := let own := String.ofList (Nat.toDigits 16 n); "".pushn '0' (count - own.length) ++ own
  let seed ← optional "seed" Json.nat? request
  let secret ← optional "secret" Json.hex? request
  let key : XxHash.Key ← match secret, seed with
    | none, seed => pure (.seed (seed.getD 0).toUInt64)
    | some own, seed =>
      if h : 136 ≤ own.size then pure (match seed with | none => .secret own h | some seed => .both own h seed.toUInt64)
      else .error "a secret that is too short"
  match ← request.get "digest" Json.str? with
  | "xxh32" => return digits 8 (XxHash.digest32 data (seed.getD 0).toUInt32).toNat
  | "xxh64" => return digits 16 (XxHash.digest64 data (seed.getD 0).toUInt64).toNat
  | "xxh3" => return digits 16 (XxHash.digest3 data key).toNat
  | "xxh128" => let (low, high) := XxHash.digest128 data key; return digits 16 high.toNat ++ digits 16 low.toNat
  | other => .error s!"no digest `{other}`"

/-! ## The answer to a request -/

/-- The formats whose requests have no `"data"`. -/
def withoutData : List String := ["gif", "messages", "compress-messages", "compress", "decompress", "negotiation", "given", "blocks", "clusters"]

/-- The answer to a request. -/
def respond (request : Json) : Except String (IO Json) := do
  let format ← request.get "format" Json.str?
  let data ← if withoutData.contains format then pure .empty else request.get "data" Json.hex?
  let limits : Limits := { output := ← optional "output" Json.nat? request, window := ← optional "window" Json.nat? request }
  let dictionary ← optional "dictionary" Json.hex? request
  let named := (← optional "rules" Json.str? request).getD "standard"
  let lzw ← match named with
    | "wuffs" => pure Lzw.Rules.wuffs
    | "firefox" => pure Lzw.Rules.firefox
    | "webkit" => pure Lzw.Rules.webkit
    | "standard" | "reference" | "reference-crossing" | "chromium" => pure Lzw.Rules.standard
    | other => .error s!"no rules `{other}`"
  let isReference := named == "reference" || named == "reference-crossing"
  let rules : Deflate.Rules := if isReference then .zlib else .standard
  let hasCrc64 := (request.field? "crc64").isSome
  let shown ← optional "show" Json.nat? request
  let answer {ε : Type} [Repr ε] (decode : ByteArray → Decoded ε) (more : Unit → List (String × Json) := fun _ => []) : Except String (IO Json) :=
    pure (pure (answer decode data hasCrc64 shown (if isSet "written" request then more () else [])))
  match format with
  | "deflate" =>
    let known := dictionary.getD .empty
    answer (Deflate.decode · limits rules known) fun _ => [("written", .bool (isWritten (Deflate.written (fun _ _ => true) .standard known) data))]
  | "zlib" => answer (Zlib.decode · limits rules dictionary.toList) fun _ => [("written", .bool (isWritten (Zlib.written .standard dictionary.toList) data))]
  | "gzip" => answer (Gzip.decode · limits rules)
  | "gzip-file" => answer (Gzip.decodeFile · limits rules)
  | "brotli" => answer (Brotli.decode · limits (if isReference then .reference else .standard) (dictionary.getD .empty))
  | "brotli-large" =>
    answer (Brotli.decode · limits (if isReference then .referenceLarge else .shared) (dictionary.getD .empty))
  | "brotli-shared" =>
    let large := isSet "large" request
    let rules : Brotli.Rules := match isReference, large with
      | true, true => .referenceLarge
      | true, false => .reference
      | false, true => .shared
      | false, false => .standard
    let rules := { rules with copiesCross := rules.copiesCross || named == "reference-crossing" }
    match ← shared request rules.dictionary with
    | .error why => return pure (.obj [("ended", .str why), ("used", .num 0), ("seen", .num 0), ("size", .num 0), ("crc32", .num 0)])
    | .ok known => answer (Brotli.decode · limits rules known)
  | "container" =>
    -- mbrotli's rules, which are those of the reference decoder but for its large windows and its copies.
    let rules := { Brotli.Rules.shared with isHeldToUse := false, emptyFrom := Brotli.Rules.reference.emptyFrom, dictionary := { isAll := false } }
    let answered ← container request data (if isReference then rules else .shared) limits
    return pure answered
  | "messages" =>
    let payloads ← items "payloads" fragments? request
    let past ← optional "past" Json.hex? request
    let (all, window) := messages limits rules (← agreement request) (past.getD .empty) payloads
    return pure (.obj (("messages", .arr all) :: if past.isSome then [("past", .ofHex window)] else []))
  | "compress-messages" =>
    let a ← agreement request
    return pure (.obj [("payloads", .arr ((← items "inputs" Json.hex? request).map fun input => .ofHex (a.compress input)))])
  | "compress" =>
    -- Each browser reads the name of the format in its own way.
    let (read, compress) ← match named with
      | "chromium" => pure (Encoders.StreamFormat.named, Encoders.Chromium.compress)
      | "firefox" => pure (Encoders.StreamFormat.named, Encoders.Firefox.compress)
      | "webkit" => pure (Encoders.WebKit.named, Encoders.WebKit.compress)
      | other => .error s!"no encoder of `{other}`"
    let name ← request.get "to" Json.str?
    let chunks ← items "chunks" Json.hex? request
    let pieces ← if named = "firefox" ∧ name = "brotli" then pure (Encoders.Firefox.compressBrotli chunks) else match read name with
      | some to => pure (compress to chunks)
      | none => .error "no such format"
    return pure (.obj [("pieces", .arr (pieces.map fun all => .arr (all.map .ofHex)))])
  | "decompress" =>
    let (read, decompress) ← match named with
      | "chromium" => pure (Encoders.StreamFormat.named, Decoders.Chromium.decompress)
      | "firefox" => pure (Encoders.StreamFormat.named, Decoders.Firefox.decompress)
      | "webkit" => pure (Encoders.WebKit.named, Decoders.WebKit.decompress)
      | other => .error s!"no decoder of `{other}`"
    let name ← request.get "from" Json.str?
    let chunks ← items "chunks" Json.hex? request
    let given ← if named = "firefox" ∧ name = "brotli" then pure (Decoders.Firefox.decompressBrotli chunks) else match read name with
      | some from_ => pure (decompress from_ chunks)
      | none => .error "no such format"
    return pure (.obj (("pieces", .arr (given.map fun own => .arr (own.pieces.map .ofHex))) ::
      (given.getLast?.bind (·.failed)).toList.map fun message => ("message", .str message)))
  | "blocks" =>
    let splitter ← match ← request.get "of" Json.str? with
      | "literals" => pure Encoders.Brotli.ofLiterals
      | "commands" => pure Encoders.Brotli.ofCommands
      | "distances" => pure Encoders.Brotli.ofDistances
      | other => .error s!"no blocks of `{other}`"
    let found := Encoders.Brotli.split splitter (← items "symbols" Json.nat? request).toArray
    return pure (.obj [("types", .num found.types), ("blocks", .arr (found.blocks.map fun (type, length) => .arr [.num type, .num length]))])
  | "clusters" =>
    let histograms ← items "histograms" (fun h => h.arr? >>= (·.mapM Json.nat?)) request
    let (clusters, which) := Encoders.Brotli.cluster (histograms.map fun counts => { counts := counts.toArray, total := counts.sum }).toArray
    return pure (.obj [("clusters", .arr (clusters.toList.map fun c => .arr (c.counts.toList.map fun (n : Nat) => .num n))), ("which", .arr (which.toList.map fun (n : Nat) => .num n))])
  | "negotiation" => let answered ← negotiation request; return pure answered
  | "given" =>
    let side : Encoders.Side := if (← optional "side" Json.str? request) = some "compress" then .compress else .decompress
    let thrown ← match request.field? "chunk" with
      | some chunk =>
        let isView := (chunk.field? "view" >>= Json.bool?).getD false
        let kind ← chunk.get "kind" Json.str?
        let given : Encoders.Chunk ← match kind with
          | "buffer" => pure (.buffer ((chunk.field? "size" >>= Json.nat?).getD 0) isView)
          | "shared" => pure (.shared isView)
          | "resizable" => pure (.resizable isView)
          | "hasBuffer" => pure .hasBuffer
          | "other" => pure .other
          | other => .error s!"no chunk `{other}`"
        pure (Encoders.checked named given)
      | none => pure (Encoders.lookedUp named side (← request.get "name" Json.str?))
    return pure (.obj [("thrown", (thrown.map fun t => Json.str t.said).getD .null)])
  | "dcb" | "dcz" =>
    let raw : DictionaryCoding.Raw := { content := dictionary.getD .empty, hash := ← request.get "hash" Json.hex? }
    if format = "dcb" then
      answer (DictionaryCoding.dcb · raw limits (if isReference then { Brotli.Rules.shared with isHeldToUse := false } else .shared))
    else answer (DictionaryCoding.dcz · raw limits (if isReference then .reference else .standard))
  | "body" =>
    let codings ← items "codings" Json.str? request
    let hash ← optional "hash" Json.hex? request
    let mediaType ← optional "type" Json.str? request
    let rules : Coding.Rules := match named with
      | "chromium" => .chromium
      | "firefox" => .firefox
      | "webkit" => .webkit
      | _ => .standard
    let comesFirst ← optional "first" Json.nat? request
    let rawPiece ← optional "piece" Json.nat? request
    let reference := rules.reference.map fun z => { z with rawPiece := rawPiece.getD z.rawPiece }
    let rules := { rules with
      comesWhole := !isSet "inPieces" request
      comesFirst := comesFirst.getD rules.comesFirst
      isFast := !isSet "slow" request
      reference }
    answer (Coding.decode codings · limits rules (dictionary.map fun content => { content, hash := hash.getD .empty }) mediaType)
  | "xxhash" => let digits ← digest request data; return pure (.obj [("digest", .str digits)])
  | "lzw" =>
    let size ← request.get "size" Json.nat?
    answer (Lzw.decode size · limits lzw)
  | "gif" =>
    let all ← request.get "images" fun images => images.arr? >>= (·.mapM image?)
    return pure (.obj [("images", .arr (images lzw all #[]))])
  | "zstd" | "zstd-file" =>
    let reference : Zstd.Rules := if isSet "atOnce" request then .atOnce else .reference
    let rawPiece ← optional "piece" Json.nat? request
    let rules : Zstd.Rules := if isReference then
        { reference with looseLiterals := some !isSet "slow" request, rawPiece := rawPiece.getD reference.rawPiece }
      else .standard
    let known : Except Zstd.Error Zstd.Dictionary := match dictionary with
      | none => .ok .none
      | some bytes => Zstd.Dictionary.of bytes rules
    match known with
    | .error e => answer fun _ => ⟨.empty, 0, .error e⟩
    | .ok dictionary =>
      if format = "zstd" then answer (Zstd.decode · limits rules dictionary) fun _ =>
        [("written", .bool (isWritten (Zstd.written .standard dictionary) data)), ("public", .bool (Zstd.isForThePublic data))]
      else answer (Zstd.decodeFrames · limits rules dictionary)
  | _ => return pure (Protocol.unsupported format)

end Compression.Run

def main : IO UInt32 := Protocol.serve Compression.Run.respond
