import Net.Gen.Grammar.Http1
import Net.Http.Departures
import Net.Http.Negotiate
import Net.Http.Uri

/-!
# HTTP/1.1

How a client writes its requests and reads what comes back (RFC 9112): the lines of a message, how long its body is, the
transfer codings, and when a connection can be used again.

A message is read "as a sequence of octets" (RFC 9112, 2.2), and in steps: with the bytes that are there a step gives what they
say, or says that it needs more. Where the text leaves a choice to who reads, it is in `Reader`.
-/

namespace Net.Http1

open Net.Http

/-! ## Choices -/

/-- What a stack does where RFC 9112 lets it choose, with its limits. -/
structure Reader where
  /-- A line can end with LF alone: "a recipient MAY recognize a single LF as a line terminator and ignore any preceding CR"
  (RFC 9112, 2.2). -/
  takesLf : Bool := true
  /-- A CR elsewhere makes the element invalid, or is a space: "A recipient of such a bare CR MUST consider that element to be
  invalid or replace each bare CR with SP" (RFC 9112, 2.2). -/
  rejectsBareCr : Bool := true
  /-- White space between the parts of the first line can be of any kind and number: "recipients MAY instead parse on
  whitespace-delimited word boundaries" (RFC 9112, 3 and 4). -/
  takesAnySpace : Bool := true
  /-- Lines that begin with white space right behind the first line make the message invalid, or are left out (RFC 9112,
  2.2). -/
  rejectsSpaceBeforeFields : Bool := true
  /-- White space between a name and its colon makes the message invalid. Only a server has to do that (RFC 9112, 5.1); one who
  does not takes it away. -/
  rejectsSpaceBeforeColon : Bool := true
  /-- What RFC 9110, 5.5 lets one choose for CR, LF and NUL in a value. -/
  rejectsBadValues : Bool := true
  /-- A length that is there several times with the same number is an error, or that number (RFC 9110, 8.6). -/
  isStrictLength : Bool := false
  /-- A message with a length and a transfer coding is an error: "Such a message might indicate an attempt to perform request
  smuggling (Section 11.2) or response splitting (Section 11.1) and ought to be handled as an error" (RFC 9112, 6.3). -/
  rejectsBothLengths : Bool := false
  /-- Parameters of a transfer coding that has none are an error, or left out (RFC 9112, 7.1 and 7.2). -/
  rejectsCodingParameters : Bool := true
  /-- How long a line may be: at least 8000 for the first one of a request (RFC 9112, 3). -/
  line : Nat := 65536
  /-- How long all fields together may be. -/
  fields : Nat := 262144
deriving DecidableEq, Repr

/-- What can be wrong with a message. Of the last ones a client is not told: the parts of a request, what is wrong around a chunk,
a message behind the last one, and one that is cut off (`Net.Http1.Parser`). -/
inductive Error where
  | statusLine | version | field | bareCr | space | length | coding | chunk | tooLong
  | method | target | longTarget | major | host | unknownCoding | extension | chunkEnd | late | cut
deriving DecidableEq, Repr

/-- A step of reading: something with the bytes behind it, or that more bytes are needed. -/
inductive Step (α : Type) where
  | done (value : α) (rest : List UInt8)
  | more
  | wrong (why : Error)
deriving Repr

/-! ## Lines -/

/-- The rest of a line that has room for so many bytes more and these before them, the last one first. -/
def restOfLine (reader : Reader) : (room : Nat) → (now : List UInt8) → List UInt8 → Step (List UInt8)
  | 0, _, _ => .wrong .tooLong
  | _ + 1, _, [] => .more
  | n + 1, now, b :: more =>
    if b == 0x0a then
      match now with
      | 0x0d :: now => .done now.reverse more
      | _ => if reader.takesLf then .done now.reverse more else restOfLine reader n (b :: now) more
    else restOfLine reader n (b :: now) more

/-- The first line of some bytes, without its end. A CR that no LF follows stays in it. -/
def line (reader : Reader) (bytes : List UInt8) : Step (List UInt8) :=
  restOfLine reader reader.line [] bytes

/-- A line without a CR in it, or an error (RFC 9112, 2.2). An LF that has not ended it is one in any case. -/
def withoutCr (reader : Reader) (own : List UInt8) : Option (List UInt8) :=
  if own.contains 0x0a then none
  else if own.contains 0x0d then
    if reader.rejectsBareCr then none else some (own.map fun b => if b == 0x0d then 0x20 else b)
  else some own

/-- Version 1.1, and 1.0. "HTTP-version is case-sensitive" (RFC 9112, 2.3): `HTTP-name = %s"HTTP"`. -/
def version? (own : List UInt8) : Option Version :=
  match own with
  | [0x48, 0x54, 0x54, 0x50, 0x2f, a, 0x2e, b] =>
    if 0x30 ≤ a && a ≤ 0x39 && 0x30 ≤ b && b ≤ 0x39 then some { major := a.toNat - 0x30, minor := b.toNat - 0x30 } else none
  | _ => none

/-- A version as HTTP/1.1 writes it (RFC 9112, 2.3). -/
def writeVersion (own : Version) : Bytes :=
  s!"HTTP/{own.major}.{own.minor}".toUTF8

/-- `SP, HTAB, VT (%x0B), FF (%x0C), or bare CR` (RFC 9112, 3 and 4). -/
def isSpace (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0b || b == 0x0c || b == 0x0d

/-- The first line of a response: "the protocol version, a space (SP), the status code, and another space and ending with an
OPTIONAL textual phrase" (RFC 9112, 4). The phrase means nothing: "A client SHOULD ignore the reason-phrase content". A CR in
the line separates its parts, where any white space does; in one of them it makes that part invalid, or is a space (RFC 9112,
2.2). -/
def statusLine (reader : Reader) (own : List UInt8) : Except Error (Version × Nat × Bytes) := do
  let isBetween (b : UInt8) := if reader.takesAnySpace then isSpace b else b == 0x20
  let own := if reader.takesAnySpace then own.dropWhile isSpace else own
  let (first, rest) := own.span fun b => !isBetween b
  let some version := version? first | throw .version
  let skip (own : List UInt8) : Option (List UInt8) :=
    if reader.takesAnySpace then some (own.dropWhile isSpace) else match own with
      | 0x20 :: rest => some rest
      | _ => none
  let some rest := skip rest | throw .statusLine
  let (code, rest) := rest.splitAt 3
  let some status := (if code.length = 3 then decimal? ⟨code.toArray⟩ else none) | throw .statusLine
  let reason ← match rest with
    | [] => .ok []
    | b :: rest => if isBetween b then .ok rest else throw .statusLine
  let reason := if reader.takesAnySpace then ((reason.dropWhile isSpace).reverse.dropWhile isSpace).reverse else reason
  let some reason := withoutCr reader reason | throw .bareCr
  return (version, status, ⟨reason.toArray⟩)

/-- One line of a field: "a case-insensitive field name followed by a colon (":"), optional leading whitespace, the field line
value, and optional trailing whitespace" (RFC 9112, 5). "The field line value does not include that leading or trailing
whitespace" (RFC 9112, 5.1), and "[n]o whitespace is allowed between the field name and colon". -/
def fieldLine (reader : Reader) (own : List UInt8) : Except Error Field := do
  let some own := withoutCr reader own | throw .bareCr
  let (name, rest) := own.span (· != 0x3a)
  if rest.isEmpty then throw .field
  let bare := (name.reverse.dropWhile isBlank).reverse
  if bare.length < name.length && reader.rejectsSpaceBeforeColon then throw .field
  let name : Bytes := ⟨bare.toArray⟩
  if !isToken name then throw .field
  let some value := receivedValue reader.rejectsBadValues (trim ⟨(rest.drop 1).toArray⟩) | throw .field
  return { name, value }

/-- The lines of a section of fields up to the empty line, those that begin with white space put behind the one before them: "A
user agent that receives an obs-fold in a response message […] MUST replace each received obs-fold with one or more SP octets
prior to interpreting the field value" (RFC 9112, 5.2). One right behind the first line belongs to no field (RFC 9112, 2.2).
`room` is what is left of the limit. -/
def fieldLines (reader : Reader) : (fuel room : Nat) → List (List UInt8) → List UInt8 → Step (List (List UInt8))
  | 0, _, _, _ => .more
  | fuel + 1, room, now, bytes =>
    match line reader bytes with
    | .more => .more
    | .wrong why => .wrong why
    | .done own rest =>
      if own.isEmpty then .done now.reverse rest
      else if room < own.length then .wrong .tooLong
      else
        let room := room - own.length
        if own.head?.any isBlank then
          match now with
          | [] => if reader.rejectsSpaceBeforeFields then .wrong .space else fieldLines reader fuel room now rest
          | last :: before =>
            let last := (last.reverse.dropWhile isBlank).reverse ++ [0x20] ++ own.dropWhile isBlank
            fieldLines reader fuel room (last :: before) rest
        else fieldLines reader fuel room (own :: now) rest

/-- A section of fields: "read each header field line into a hash table by field name until the empty line" (RFC 9112, 2.2). -/
def fields (reader : Reader) (bytes : List UInt8) : Step Fields :=
  match fieldLines reader (bytes.length + 1) reader.fields [] bytes with
  | .more => .more
  | .wrong why => .wrong why
  | .done lines rest =>
    match lines.mapM (fieldLine reader) with
    | .ok fields => .done fields rest
    | .error why => .wrong why

/-- What comes before the body of a response. -/
structure Head where
  version : Version
  status : Nat
  reason : Bytes
  headers : Fields
deriving DecidableEq, Repr

/-- The first line and the fields of a response: "The normal procedure for parsing an HTTP message is to read the start-line
into a structure, read each header field line into a hash table by field name until the empty line, and then use the parsed data
to determine if a message body is expected" (RFC 9112, 2.2). -/
def head (reader : Reader) (bytes : List UInt8) : Step Head :=
  match line reader bytes with
  | .more => .more
  | .wrong why => .wrong why
  | .done own rest =>
    match statusLine reader own with
    | .error why => .wrong why
    | .ok (version, status, reason) =>
      match fields reader rest with
      | .more => .more
      | .wrong why => .wrong why
      | .done headers rest => .done { version, status, reason, headers } rest

/-! ## Transfer codings -/

/-- A transfer coding: its name in lower case, for "[a]ll transfer-coding names are case-insensitive" (RFC 9112, 7), and its
parameters. -/
structure Coding where
  name : Bytes
  parameters : List Parameter := []
deriving DecidableEq, Repr

/-- The transfer codings of a message in the order in which they were applied (RFC 9112, 6.1). -/
def codings (headers : Fields) : List Coding :=
  (headers.members "Transfer-Encoding").map fun own =>
    let (name, parameters) := withParameters own
    { name := lower name, parameters }

/-- What a coding is: chunks, one of the three compressions, or none that anybody knows. "compress (and x-compress)" and "gzip
(and x-gzip)" have two names each (RFC 9112, 7.2). -/
inductive Known where
  | chunked | compress | deflate | gzip
deriving DecidableEq, Repr

/-- The coding of a name. -/
def Coding.known? (own : Coding) : Option Known :=
  [("chunked", Known.chunked), ("compress", .compress), ("x-compress", .compress), ("deflate", .deflate), ("gzip", .gzip),
    ("x-gzip", .gzip)].lookup (String.fromUTF8? own.name |>.getD "")

/-- Whether a coding has parameters although it has none: "The chunked coding does not define any parameters. Their presence
SHOULD be treated as an error" (RFC 9112, 7.1), and so for the compressions (RFC 9112, 7.2). -/
def Coding.isWrong (own : Coding) : Bool :=
  own.known?.isSome && !own.parameters.isEmpty

/-- A sixteen's number of any length: "recipients MUST anticipate potentially large hexadecimal numerals and prevent parsing
errors due to integer conversion overflows or precision loss due to integer representation" (RFC 9112, 7.1). -/
def hexadecimal? (own : List UInt8) : Option Nat :=
  if own.isEmpty then none else own.foldlM (fun n b => (hexValue? b).map (16 * n + ·)) 0

/-- The size of a chunk from its line. What stands behind the size, `;` and extensions, is left out: "A recipient MUST ignore
unrecognized chunk extensions" (RFC 9112, 7.1.1), and none is known here. White space can stand before the `;`, for it can be
there and means nothing. -/
def chunkSize (reader : Reader) (departs : Departures) (own : List UInt8) : Option Nat := do
  let own ← withoutCr reader own
  let (digits, rest) := own.span fun b => (hexValue? b).isSome
  guard ((rest.dropWhile isBlank).head?.all (· == 0x3b))
  let size ← hexadecimal? digits
  guard (departs.mostLength.all (size ≤ ·))
  let parts := extensions? (!departs.refusesBadSpace) rest
  guard (!departs.checksExtensions || parts.isSome)
  guard (departs.mostExtensions.all (parts.getD rest.length ≤ ·))
  return size

/-- Where the reading of chunks is. -/
inductive Chunks where
  /-- At the line with the size of the next one. -/
  | size
  /-- In a chunk that has so many bytes left. -/
  | data (left : Nat)
  /-- At the end of the line behind a chunk. -/
  | behind
  /-- Behind the last chunk, in the trailers. -/
  | trailers
  | done
  /-- At a fault. What came before it was right, however the bytes were cut on their way. -/
  | wrong (why : Error)
deriving DecidableEq, Repr

/-- What a stack does not take in a head or a trailer section that could be read (`Departures`), from its fields and its
bytes. -/
def Departures.refusedFields? (departs : Departures) (isTrailers : Bool) (own : Fields) (bytes : List UInt8) : Option Error :=
  if departs.mostHead.any (· ≤ sizeOfHead isTrailers bytes) then some .tooLong
  else if departs.refusesFolds && hasFold bytes || departs.refusesControls && !own.all (·.value.toList.all isOfValue) then
    some .field
  else if departs.refusesNoCoding && (own.values "Transfer-Encoding").any (·.isEmpty) then some .coding
  else none

/-- What the bytes that are there give of a body in chunks: the content, where the reading is then, the trailers, and the bytes
that nobody has read yet (RFC 9112, 7.1.3): "The chunked transfer coding is complete when a chunk with a chunk-size of zero is
received, possibly followed by a trailer section, and finally terminated by an empty line" (RFC 9112, 7.1). -/
def chunks (reader : Reader) (departs : Departures) : (fuel : Nat) → Chunks → (content : List (List UInt8)) → List UInt8 →
    Chunks × List (List UInt8) × Fields × List UInt8
  | 0, at_, content, bytes => (at_, content, [], bytes)
  | fuel + 1, at_, content, bytes =>
    let failed (why : Error) := (Chunks.wrong why, content, [], bytes)
    match at_ with
    | .done => (.done, content, [], bytes)
    | .wrong why => failed why
    | .size =>
      match line reader bytes with
      | .more => (.size, content, [], bytes)
      | .wrong why => failed why
      | .done own rest =>
        match chunkSize reader departs own with
        | none => failed .chunk
        | some 0 => chunks reader departs fuel .trailers content rest
        | some size => chunks reader departs fuel (.data size) content rest
    | .data left =>
      if bytes.isEmpty then (.data left, content, [], [])
      else
        let own := bytes.take left
        if own.length < left then (.data (left - own.length), content ++ [own], [], [])
        else chunks reader departs fuel .behind (content ++ [own]) (bytes.drop left)
    | .behind =>
      match line reader (bytes.take 2) with
      | .done [] _ => match line reader bytes with
        | .done _ rest => chunks reader departs fuel .size content rest
        | _ => failed .chunk
      | .more => if bytes.length < 2 then (.behind, content, [], bytes) else failed .chunk
      | _ => failed .chunk
    | .trailers =>
      match fields reader bytes with
      | .more => (.trailers, content, [], bytes)
      | .wrong why => failed why
      | .done trailers rest => match departs.refusedFields? true trailers (bytes.take (bytes.length - rest.length)) with
        | some why => failed why
        | none => if departs.checksAllLengths && trailers.has "Content-Length" then failed .length
            else (.done, content, trailers, rest)

/-- One chunk: its size as digits of sixteen, and its bytes (RFC 9112, 7.1). There is none of no bytes but the last one. -/
def writeChunk (own : Bytes) : Bytes :=
  if own.size = 0 then .empty else (String.ofList (Nat.toDigits 16 own.size)).toUTF8 ++ "\r\n".toUTF8 ++ own ++ "\r\n".toUTF8

/-- The lines of fields. -/
def writeFields (fields : Fields) : Bytes :=
  join .empty (fields.map fun own => own.name ++ ": ".toUTF8 ++ own.value ++ "\r\n".toUTF8)

/-- A body in chunks, with its trailers: `chunked-body = *chunk last-chunk trailer-section CRLF` (RFC 9112, 7.1). -/
def writeChunks (parts : List Bytes) (trailers : Fields := []) : Bytes :=
  join .empty (parts.map writeChunk) ++ "0\r\n".toUTF8 ++ writeFields trailers ++ "\r\n".toUTF8

/-! ## How long a body is -/

/-- Where a body ends (RFC 9112, 6.3). -/
inductive Length where
  /-- There is none. -/
  | none
  /-- The connection is a tunnel from here on. -/
  | tunnel
  /-- As many bytes as this. -/
  | exactly (n : Nat)
  /-- Behind the last chunk. -/
  | chunked
  /-- Where the connection is closed. -/
  | untilClose
deriving DecidableEq, Repr

/-- Where the body of a response ends, by the first of the rules of RFC 9112, 6.3 that applies:

1. "Any response to a HEAD request and any response with a 1xx (Informational), 204 (No Content), or 304 (Not Modified) status
   code is always terminated by the first empty line after the header fields".
2. "Any 2xx (Successful) response to a CONNECT request implies that the connection will become a tunnel immediately after the
   empty line that concludes the header fields. A client MUST ignore any Content-Length or Transfer-Encoding header fields
   received in such a message."
3. "If a message is received with both a Transfer-Encoding and a Content-Length header field, the Transfer-Encoding overrides
   the Content-Length."
4. With chunks as the last coding, "the message body length is determined by reading and decoding the chunked data", and with
   another one, or a field without any, "by reading the connection until it is closed by the server".
5. "If a message is received without Transfer-Encoding and with an invalid Content-Length header field, then the message framing
   is invalid and the recipient MUST treat it as an unrecoverable error": "the user agent MUST close the connection to the
   server and discard the received response."
6. "If a valid Content-Length header field is present without Transfer-Encoding, its decimal value defines the expected message
   body length in octets."
8. "Otherwise, this is a response message without a declared message body length, so the message body length is determined by
   the number of octets received prior to the server closing the connection."

Rule 7 is for a request, which has no body then (`Request.write`). -/
def lengthOf (reader : Reader) (method : Bytes) (own : Head) : Except Error Length := do
  if isTunnel method own.status then return .tunnel
  if !hasContent method own.status then return .none
  let codings := codings own.headers
  if own.headers.has "Transfer-Encoding" then
    -- "A server or client that receives an HTTP/1.0 message containing a Transfer-Encoding header field MUST treat the message
    -- as if the framing is faulty" (RFC 9112, 6.1).
    if own.version.major = 1 && own.version.minor = 0 then return .untilClose
    if reader.rejectsBothLengths && own.headers.has "Content-Length" then throw .length
    if reader.rejectsCodingParameters && codings.any Coding.isWrong then throw .coding
    return if (codings.getLast?.bind Coding.known?) == some .chunked then .chunked else .untilClose
  match contentLength reader.isStrictLength own.headers with
  | none => throw .length
  | some (some n) => return .exactly n
  | some none => return .untilClose

/-- The codings that are left when the body is read: what the content still has to be decoded with, the last one first, for
"[a]ny recipient along the request/response chain MAY decode the received transfer coding(s)" (RFC 9112, 6.1). Where the chunks
were read they are gone; a body that is not in chunks has all codings, and so has one of a message of HTTP/1.0, whose framing is
faulty. -/
def leftCodings (own : Head) (length : Length) : List Coding :=
  let all := (codings own.headers).reverse
  if length = .chunked then all.drop 1 else all

/-! ## A response, as its bytes come -/

/-- Where a client is in a response. -/
inductive Body where
  | exactly (left : Nat)
  | chunked (at_ : Chunks)
  | untilClose
  | done
deriving DecidableEq, Repr

/-- A response that is being read: its head, how long its body is, what is there of its content, the trailers, and where the
reading is. -/
structure Reading where
  head : Head
  length : Length := .none
  content : Bytes := .empty
  trailers : Fields := []
  body : Body
  isTunnel : Bool := false
deriving DecidableEq, Repr

/-- The bytes of a body that are there, and those behind it: "it is read as a stream until an amount of octets equal to the
message body length is read or the connection is closed" (RFC 9112, 2.2). -/
def Reading.take (reader : Reader) (departs : Departures) (own : Reading) (bytes : List UInt8) : Reading × List UInt8 :=
  match own.body with
  | .done => (own, bytes)
  | .untilClose => ({ own with content := own.content ++ ⟨bytes.toArray⟩ }, [])
  | .exactly left =>
    let part := bytes.take left
    let left := left - part.length
    ({ own with content := own.content ++ ⟨part.toArray⟩, body := if left = 0 then .done else .exactly left },
      bytes.drop part.length)
  | .chunked at_ =>
    let (at_, content, trailers, rest) := chunks reader departs (2 * bytes.length + 4) at_ [] bytes
    let body := if at_ = .done then Body.done else .chunked at_
    ({ own with content := own.content ++ ⟨content.flatten.toArray⟩, trailers, body }, rest)

/-- A head as a stack goes by it to find the length and what becomes of the connection (`Departures`): of version 1.1 in any
case, with `Connection` for `Proxy-Connection`, and with lists that have no quotes and no parameters, where `'` is a coding that
nobody knows. -/
def Departures.seen (departs : Departures) (own : Head) : Head :=
  let plain (isPlain : Bool) (value : List UInt8) : List UInt8 :=
    if isPlain then value.map fun b => if b == 0x22 || b == 0x3b then 0x27 else b else value
  let close := "close".toUTF8.toList
  let option (own : List UInt8) : List UInt8 :=
    let own := own.dropWhile isBlank
    if (own.take 5).map lowerByte == close && (own[5]?).any isBlank then close else own
  let one (own : Field) : Field :=
    let isClosed := departs.closesByProxyConnection && ((members own.value).map lower).contains "close".toUTF8
    let own := if !sameName own.name "Proxy-Connection".toUTF8 then own
      else if departs.takesProxyConnection then { own with name := "Connection".toUTF8 }
      else if isClosed then { name := "Connection".toUTF8, value := "close".toUTF8 } else own
    if sameName own.name "Connection".toUTF8 then
      let options := (plain departs.splitsConnection own.value.toList).splitOn 0x2c
      { own with value := ⟨([0x2c].intercalate (if departs.closesLoosely then options.map option else options)).toArray⟩ }
    else if sameName own.name "Transfer-Encoding".toUTF8 then
      let value := plain departs.splitsAnywhere own.value.toList
      { own with value := ⟨(if departs.countsEmptyCoding && value.getLast? == some 0x2c then value ++ [0x27]
        else value).toArray⟩ }
    else own
  let headers : Fields := own.headers.map one
  { own with headers, version := if departs.readsOldChunks then { major := 1, minor := 1 } else own.version }

/-- How long the body of a response is for a stack, or what it does not take in its head; `bytes` are those of the head. -/
def Departures.length (departs : Departures) (reader : Reader) (method : Bytes) (own : Head) (bytes : List UInt8) :
    Except Error Length := do
  if !departs.onlyVersions.all (·.contains own.version) then throw .version
  if let some why := departs.refusedFields? false own.headers bytes then throw why
  let seen := departs.seen own
  let isCounted : Length → Bool
    | .exactly n => departs.mostLength.all (n ≤ ·)
    | _ => true
  -- As it is behind `GET`, with content.
  let whole := lengthOf reader "GET".toUTF8 { seen with status := 200 }
  if departs.checksAllLengths then
    if !isCounted (← whole) then throw .length
  let length ← lengthOf reader method seen
  if isCounted length then return length else throw .length

/-- A response that begins with a name that a stack takes for `HTTP` (`Leeway.takesOtherNames`), with that one instead. -/
def Departures.named (departs : Departures) (bytes : List UInt8) : List UInt8 :=
  let http := "HTTP/".toUTF8.toList
  let others := if departs.takesOtherNames then ["RTSP/", "ICE/"] else []
  match others.find? fun own => own.toUTF8.toList.isPrefixOf bytes with
  | some own => http ++ bytes.drop own.utf8ByteSize
  | none => bytes

/-- The beginning of a response, with the bytes behind its head. -/
def begin (reader : Reader) (method : Bytes) (bytes : List UInt8) (departs : Departures := {}) : Step Reading :=
  let bytes := departs.named bytes
  match head reader bytes with
  | .more => .more
  | .wrong why => .wrong why
  | .done own rest =>
    match departs.length reader method own (bytes.take (bytes.length - rest.length)) with
    | .error why => .wrong why
    | .ok length =>
      let body := match length with
        | .none | .tunnel | .exactly 0 => Body.done
        | .exactly n => .exactly n
        | .chunked => .chunked .size
        | .untilClose => .untilClose
      .done { head := own, length, body, isTunnel := length = .tunnel || departs.alwaysTunnels &&
        method == "CONNECT".toUTF8 } rest

/-- How the connection under a response ended. -/
inductive Ending where
  /-- The peer closed it in order: TCP's end, and in TLS "a valid closure alert" (RFC 9112, 9.8). -/
  | orderly
  /-- It broke, or TLS's end is missing: "an "incomplete close" in TLS would leave the response incomplete" (RFC 9112, 8). -/
  | broken
deriving DecidableEq, Repr

/-- Whether a response is whole when the connection is closed: "A message body that uses the chunked transfer coding is
incomplete if the zero-sized chunk that terminates the encoding has not been received. A message that uses a valid
Content-Length is incomplete if the size of the message body received (in octets) is less than the value given by
Content-Length. A response that has neither chunked transfer coding nor Content-Length is terminated by closure of the
connection and, if the header section was received intact, is considered complete unless an error was indicated by the
underlying connection" (RFC 9112, 8; RFC 9112, 9.8). -/
def Reading.isComplete (own : Reading) (ending : Ending) : Bool :=
  match own.body with
  | .done => true
  | .untilClose => ending = .orderly
  | .exactly _ | .chunked _ => false

/-- The response that was read: one that is not whole says so (RFC 9112, 8). The trailers are apart from the fields (RFC 9112,
7.1.2). -/
def Reading.response (own : Reading) (isComplete : Bool) : Response :=
  { status := own.head.status, reason := own.head.reason, version := own.head.version, headers := own.head.headers, content :=
    own.content,
    trailers := own.trailers, isComplete }

/-! ## Requests -/

/-- How a body is sent. -/
inductive Sending where
  /-- With its length: "a client that sends a request containing a message body SHOULD use a valid Content-Length header field
  if the message body length is known in advance" (RFC 9112, 6.3). -/
  | known (content : Bytes)
  /-- In chunks, when nobody knows how long it gets. `codings` are those that the bytes have got before: "If any transfer coding
  other than chunked is applied to a request's content, the sender MUST apply chunked as the final transfer coding to ensure
  that the message is properly framed" (RFC 9112, 6.1). -/
  | parts (parts : List Bytes) (trailers : Fields) (codings : List Bytes := [])
deriving DecidableEq, Repr

/-- What a client knows of the server that a request goes to, "in the form of specific user configuration or by remembering the
version of a prior received response" (RFC 9112, 6.1). -/
structure Server where
  /-- The version of its last response, where there was one. -/
  version : Option Version := none
  /-- It has HTTP/1.1, although it has not yet said anything. -/
  isTaken : Bool := false
deriving DecidableEq, Repr

/-- Whether the server is known to handle HTTP/1.1 or a later version. -/
def Server.isNew (own : Server) : Bool :=
  match own.version with
  | some version => 1 < version.major || version.major = 1 && 1 ≤ version.minor
  | none => own.isTaken

/-- Whether it is known to have nothing but HTTP/1.0. -/
def Server.isOld (own : Server) : Bool :=
  own.version.isSome && !own.isNew

/-- A request of a client: what it asks for, and its own fields in their order. -/
structure Asked where
  method : Bytes
  target : Target
  /-- What `Host` says: "A client MUST send a Host header field (Section 7.2 of [HTTP]) in all HTTP/1.1 request messages" (RFC
  9112, 3.2), an empty one where the address has no authority. -/
  host : Bytes
  fields : Fields
  body : Option Sending := none
deriving DecidableEq, Repr

/-- The methods whose requests say how long their content is, also when they have none: "A user agent SHOULD send Content-Length
in a request when the method defines a meaning for enclosed content and it is not sending Transfer-Encoding", and "SHOULD NOT
send a Content-Length header field when the request message does not contain content and the method semantics do not anticipate
such data" (RFC 9110, 8.6). -/
def anticipatesContent (method : Bytes) : Bool :=
  ["POST", "PUT", "PATCH"].any (·.toUTF8 == method)

/-- The fields of a request: `Host` first, for "[a] user agent that sends Host SHOULD send it as the first field in the header
section" (RFC 9110, 7.2); its own ones; and one of the two that say where the body ends: "A sender MUST NOT send a
Content-Length header field in any message that contains a Transfer-Encoding header field" (RFC 9112, 6.2). -/
def Asked.headers (own : Asked) : Fields :=
  -- "A sender that intends to generate one or more trailer fields in a message SHOULD generate a Trailer header field in the
  -- header section of that message to indicate which fields might be present in the trailers" (RFC 9110, 6.6.2).
  let trailers := match own.body with
    | some (.parts _ trailers _) => if trailers.isEmpty || own.fields.has "Trailer" then []
        else [{ name := "Trailer".toUTF8, value := join commaSpace (trailers.map (·.name)).eraseDups }]
    | _ => []
  let framing := match own.body with
    | some (.known content) => [field "Content-Length" (toString content.size)]
    | some (.parts _ _ codings) =>
      [{ name := "Transfer-Encoding".toUTF8, value := join commaSpace (codings ++ ["chunked".toUTF8]) }]
    | none => if anticipatesContent own.method then [field "Content-Length" "0"] else []
  { name := "Host".toUTF8, value :=
    own.host } :: withConnectionOptions (own.fields.without ["Host", "Content-Length", "Transfer-Encoding"]) ++ trailers ++
      framing

/-- The fields that are for everybody who gets the content, and so no option of a connection: "A sender MUST NOT send a
connection option corresponding to a field that is intended for all recipients of the content. For example, Cache-Control is
never appropriate as a connection option" (RFC 9110, 7.6.1): all that RFC 9110 and 9111 register, but for the ones of a
connection. -/
def isForAll (option : Bytes) : Bool :=
  !connectionFields.any (sameName option ·.toUTF8) &&
    ((Registry.fields.map (·.1)) ++ Registry.cachingFields.map (·.1)).any (sameName option ·.toUTF8)

/-- What a sender knows of the fields that it sends, for those that no RFC here defines. -/
structure Knowledge where
  /-- The fields that may stand in trailers by their definition: "A sender MUST NOT generate a trailer field unless the sender
  knows the corresponding header field name's definition permits the field to be sent in trailers" (RFC 9110, 6.5.1). -/
  trailers : List String := []
  /-- More fields whose value is a list. -/
  lists : List String := []
deriving DecidableEq, Repr

/-- The fields of RFC 9110 and 9111 whose value is a list, `#element` in their grammar, so that several lines can have them. -/
def listFields : List String :=
  ["Accept", "Accept-Charset", "Accept-Encoding", "Accept-Language", "Accept-Ranges", "Allow", "Authentication-Info",
    "Connection",
    "Content-Encoding", "Content-Language", "Expect", "If-Match", "If-None-Match", "Proxy-Authenticate",
      "Proxy-Authentication-Info",
    "TE", "Trailer", "Upgrade", "Vary", "Via", "WWW-Authenticate", "Cache-Control", "Pragma"]

/-- Whether no field stands there twice whose value is no list: "a sender MUST NOT generate multiple field lines with the same
name in a message (whether in the headers or trailers) […], unless that field's definition allows multiple field line values to
be recombined as a comma-separated list" (RFC 9110, 5.3). -/
def isOnceEach (known : Knowledge) (headers trailers : Fields) : Bool :=
  let names := (headers ++ trailers).map fun own => lower own.name
  let lists := (listFields ++ known.lists).map fun name => lower name.toUTF8
  names.all fun name => lists.contains name || names.count name = 1

/-- Whether a body can be sent to this server. Chunks only go to one that has HTTP/1.1: "A client MUST NOT send a request
containing Transfer-Encoding unless it knows the server will handle HTTP/1.1 requests (or later minor revisions)" (RFC 9112,
6.1), and "MUST NOT use the chunked transfer coding" either (RFC 9112, 6.3). The codings before them have a name, and chunks
come once: "A sender MUST NOT apply the chunked transfer coding more than once to a message body" (RFC 9112, 6.1). A trailer is
a field like the others, with no CR or LF in it (RFC 9112, 2.2), and one that the sender knows to be one. -/
def Sending.isValid (known : Knowledge) (server : Server) : Sending → Bool
  | .known _ => true
  | .parts _ trailers codings =>
    server.isNew && codings.all (fun own => isToken own && lower own != "chunked".toUTF8) &&
      trailers.all fun own => isToken own.name && isValue own.value && known.trailers.any (sameName own.name ·.toUTF8)

/-- Whether a request can be sent to this server: its method is a token, its target and its host have the form that the grammar
asks for, so that there is no white space in them (RFC 9112, 3.2), and the target is one that the method can have, with a few
characters of the URL Standard that the grammar does not have (`isTarget`), for only `CONNECT` has a host and a port alone, which could
be read as an address with a scheme; its fields have the form of fields, so that there is no CR, LF or line folding in them (RFC 9112,
2.2 and 5.2) and each stands there once if it is no list, its body is one that the server can read, and a request that has no content
of its own says so: "A client MUST NOT send content in a TRACE request" (RFC 9110,
9.3.8), and "[a] CONNECT request message does not have content" (RFC 9110, 9.3.6). Codings are part of its body and no field of
its own. "A client MUST NOT send the chunked transfer coding name in TE" (RFC 9112, 7.4), and `Proxy-Connection` does not go
out: "clients are encouraged not to send the Proxy-Connection header field in any requests" (RFC 9112, C.2.2). "A sender MUST
NOT generate protocol elements that do not match the grammar defined by the corresponding ABNF rules" (RFC 9110, 2.2), and does so
here for these characters alone (spec 069 DEC-17). -/
def Asked.isValid (own : Asked) (server : Server) (known : Knowledge := {}) : Bool :=
  isToken own.method && isTarget own.method own.target.write &&
    (own.target matches .authority ..) == (own.method == "CONNECT".toUTF8) &&
    (own.host.size = 0 || (Grammar.Http.Host.find own.host).isSome) &&
  own.headers.all (fun own => isToken own.name && isValue own.value) &&
  isOnceEach known own.headers (match own.body with | some (.parts _ trailers _) => trailers | _ => []) &&
  (connectionOptions own.fields).all (fun option => isToken option && !isForAll option) &&
  !own.fields.has "Transfer-Encoding" && !own.fields.has "Proxy-Connection" &&
  (transferCodings own.fields).all (fun (name, _) => name != "chunked".toUTF8) &&
  own.body.all (·.isValid known server) &&
    (own.body.isNone || !(own.method == "TRACE".toUTF8 || own.method == "CONNECT".toUTF8))

/-- The bytes of a request before its content (RFC 9112, 2.1 and 3): "A request-line begins with a method token, followed by a
single space (SP), the request-target, and another single space (SP), and ends with the protocol version". No white space stands
before the first field. -/
def Asked.writeHead (own : Asked) : Bytes :=
  own.method ++ " ".toUTF8 ++ own.target.write ++ " HTTP/1.1\r\n".toUTF8 ++ writeFields own.headers ++ "\r\n".toUTF8

/-- Those of its content, in chunks where it is sent so (RFC 9112, 6 and 7.1). -/
def Asked.writeContent (own : Asked) : Bytes :=
  match own.body with
  | some (.known content) => content
  | some (.parts parts trailers _) => writeChunks parts trailers
  | none => .empty

/-- All of them, and nothing behind the body: "An HTTP/1.1 user agent MUST NOT preface or follow a request with an extra CRLF"
(RFC 9112, 2.2). -/
def Asked.write (own : Asked) : Bytes :=
  own.writeHead ++ own.writeContent

/-- The content that waits for a `100 Continue`: "A client that will wait for a 100 (Continue) response before sending the
request content MUST send an Expect header field containing a 100-continue expectation" (RFC 9110, 10.1.1), and one that sends
it waits. -/
def Asked.held (own : Asked) : Option Bytes :=
  if own.fields.names? "Expect" "100-continue" && own.writeContent.size != 0 then some own.writeContent else none

/-- The message that a request is, whatever way it goes: its method, its target and its version, its fields, its content as "a
stream of octets sent after the header section" (RFC 9110, 6.4), and its trailers (RFC 9110, 6). -/
def Asked.message (own : Asked) : Request :=
  let (content, trailers) := match own.body with
    | some (.known content) => (some content, [])
    | some (.parts parts trailers _) => (some (join .empty parts), trailers)
    | none => (none, [])
  { method := own.method, target := own.target.write, version := { major := 1, minor := 1 }, headers := own.headers, content,
    trailers }

/-! ## The connection -/

/-- How a client wants its connections. -/
structure Habit where
  /-- A client without persistent connections "MUST send the "close" connection option in every request message" (RFC 9112,
  9.3). -/
  persists : Bool := true
  /-- Whether one that has them asks a server that has only HTTP/1.0 for one that stays: "Clients are also encouraged to
  consider the use of "Connection: keep-alive" in requests carefully; while they can enable persistent connections with HTTP/1.0
  servers, clients using them will need to monitor the connection for "hung" requests […], and this mechanism ought not be used
  by clients at all when a proxy is being used" (RFC 9112, C.2.2). -/
  asksToKeepAlive : Bool := false
  /-- Whether every request says `Connection: keep-alive`, as browsers do; what it means is only said for HTTP/1.0. -/
  alwaysSaysKeepAlive : Bool := false
deriving DecidableEq, Repr

/-- A request with what its client has to say of the connection. One that says `close` already keeps that. "A client that does not
support persistent connections MUST send the "close" connection option in every request message" (RFC 9112, 9.3), also where the
request asks to keep it, and then it doesn't ask for that. -/
def Asked.withHabit (own : Asked) (habit : Habit) (server : Server) (isProxied : Bool) : Asked :=
  let options := connectionOptions own.fields
  let add (option : String) : Asked :=
    let all := (own.fields.members "Connection").filter (lower · != "keep-alive".toUTF8) ++ [option.toUTF8]
    { own with fields := own.fields.set { name := "Connection".toUTF8, value := join commaSpace all } }
  if options.contains "close".toUTF8 then own
  else if !habit.persists then add "close"
  else if options.contains "keep-alive".toUTF8 then own
  else if habit.alwaysSaysKeepAlive || habit.asksToKeepAlive && server.isOld && !isProxied then add "keep-alive"
  else own

/-- Whether a connection can be used again behind a response, by "the protocol version and Connection header field […] in the
most recently received message" (RFC 9112, 9.3):

* "If the "close" connection option is present (Section 9.6), the connection will not persist after the current response; else,
* If the received protocol is HTTP/1.1 (or later), the connection will persist after the current response; else,
* If the received protocol is HTTP/1.0, the "keep-alive" connection option is present, […] and the recipient wishes to honor the
  HTTP/1.0 "keep-alive" mechanism, the connection will persist after the current response; otherwise,
* The connection will close after the current response."

And "all messages on a connection need to have a self-defined message length (i.e., one not defined by closure of the
connection)". -/
def persists (honorsKeepAlive : Bool) (own : Head) (length : Length) : Bool :=
  let options := connectionOptions own.headers
  length != .untilClose && length != .tunnel &&
  if options.contains "close".toUTF8 then false
  else if 1 < own.version.major || own.version.major = 1 && 1 ≤ own.version.minor then true
  else honorsKeepAlive && options.contains "keep-alive".toUTF8

/-- Whether a connection goes on behind a response to a method, by the text (`persists`) or as a stack has it (`Departures`). -/
def Departures.persists (departs : Departures) (reader : Reader) (honorsKeepAlive : Bool) (method : Bytes) (own : Head)
    (length : Length) : Bool :=
  let seen := departs.seen own
  let own := { seen with version := own.version }
  let goesOnBehindGet := match lengthOf reader "GET".toUTF8 seen with
    | .ok .untilClose => false
    | _ => true
  if departs.closesBehindHead && method == "HEAD".toUTF8 && !goesOnBehindGet then false
  else if departs.prefersKeepAlive && (own.version.major = 0 || own.version.minor = 0) then
    length != .untilClose && length != .tunnel && (connectionOptions own.headers).contains "keep-alive".toUTF8
  else Http1.persists honorsKeepAlive own length

/-- A request that waits for its response. -/
structure Waiting where
  method : Bytes
  /-- Whether it said that this is the last one: "Connection: close as a request header field indicates that this is the last
  request that the client will send on this connection" (RFC 9112, 9.6). -/
  isLast : Bool := false
  /-- Its content, while that waits for a `100 Continue` (RFC 9110, 10.1.1): the head has gone out, and this has not. -/
  held : Option Bytes := none
deriving DecidableEq, Repr

/-- A connection of a client: "A client that has more than one outstanding request on a connection MUST maintain a list of
outstanding requests in the order sent and MUST associate each received response message on that connection to the first
outstanding request that has not yet received a final (non-1xx) response" (RFC 9112, 9.2). -/
structure Connection where
  reader : Reader := {}
  /-- What the stack does otherwise. -/
  departs : Departures := {}
  honorsKeepAlive : Bool := true
  waiting : List Waiting := []
  /-- What its responses have said of the server. -/
  server : Server := {}
  /-- Whether nothing has come yet, and the requests on it are those that a connection before it lost: "When retrying pipelined
  requests after a failed connection […], a client MUST NOT pipeline immediately after connection establishment" (RFC 9112,
  9.3.2). -/
  isAfterLoss : Bool := false
  /-- The bytes that nobody has read yet. -/
  bytes : List UInt8 := []
  reading : Option Reading := none
  /-- No request can be sent any more. -/
  isClosing : Bool := false
  /-- The final response to the first request that waits is the last one on the connection: an interim one before it has said
  so, or the content of the request has not gone out and never will. -/
  closesBehind : Bool := false
  isClosed : Bool := false
  /-- Nothing that still comes is read, though a request waits (`Departures.endsBehindInterim`). -/
  isDeaf : Bool := false
deriving DecidableEq, Repr

/-- What a client sees on a connection. -/
inductive Event where
  /-- An interim response, for the first request that waits. -/
  | interim (head : Head)
  /-- The beginning of a final one, as soon as it is there: "it is read as a stream" (RFC 9112, 2.2), and nobody has to wait for
  its end. -/
  | final (head : Head)
  /-- More of its content, without the chunks around it. -/
  | content (bytes : Bytes)
  /-- Its end, with all of it. -/
  | response (own : Response)
  /-- The connection is a tunnel; the bytes behind the response are those of the server that it leads to (RFC 9110, 9.3.6), and for capsules "all bytes on the connection that follow the blank line" of the response's head (RFC 9297, 3.1). [RFC 9297: 3.1/2] -/
  | tunnel (head : Head) (bytes : Bytes)
  /-- It goes on with another protocol, whose first bytes are these (RFC 9110, 7.8). -/
  | switched (head : Head) (bytes : Bytes)
  /-- What came is no HTTP, or belongs to no request; the connection is closed. -/
  | failed (why : Error)
  /-- A request got no answer: "A client that pipelines requests SHOULD retry unanswered requests if the connection closes
  before it receives all of the corresponding responses" (RFC 9112, 9.3.2), on another connection and when that does no harm
  (`canRetry`). -/
  | unanswered (own : Waiting)
deriving DecidableEq, Repr

/-- The fields that a stack tells its program: the first ones, where it has a limit (`Leeway.mostFields`). It goes by all of them itself, so nothing that decides about a message or its connection
looks at what is left here. -/
def Departures.told (departs : Departures) (own : Fields) : Fields :=
  own.take (departs.mostFields.getD own.length)

/-- An event as a stack tells it to its program, once everything was done that follows from it. -/
def Event.told (own : Event) (departs : Departures) : Event :=
  let head (own : Head) : Head := { own with headers := departs.told own.headers }
  match own with
  | .interim own => .interim (head own)
  | .final own => .final (head own)
  | .tunnel own bytes => .tunnel (head own) bytes
  | .switched own bytes => .switched (head own) bytes
  | .response own => .response { own with headers := departs.told own.headers, trailers := departs.told own.trailers }
  | .content _ | .failed _ | .unanswered _ => own

/-- Whether one more request can be sent: on a connection that persists, "until it sends or receives a "close" connection option
or receives an HTTP/1.0 response without a "keep-alive" connection option" (RFC 9112, 9.3), which is known as soon as the fields
of the response are there. While others wait, only a client that sends several at once can, which "SHOULD NOT pipeline requests
after a non-idempotent method, until the final response status code for that method has been received" (RFC 9112, 9.3.2), and
does not begin with that on a connection that comes after one that was lost. None goes out while the content of the one before
it waits: it would stand in the middle of that request. -/
def Connection.canSend (own : Connection) (pipelines : Bool) : Bool :=
  !own.isClosing && !own.isClosed && own.waiting.all (·.held.isNone) && (own.waiting.isEmpty && own.reading.isNone ||
    pipelines && !own.isAfterLoss && own.waiting.all fun waiting => isIdempotent waiting.method)

/-- The requests that nobody answers any more. -/
def lost (waiting : List Waiting) : List Event :=
  waiting.map .unanswered

/-- A connection that is over, whatever still comes. -/
def Connection.over (own : Connection) : Connection :=
  { own with waiting := [], reading := none, bytes := [], isClosing := true, isClosed := true }

/-- With a request more. -/
def Connection.sent (own : Connection) (asked : Asked) : Connection :=
  let isLast := (connectionOptions asked.fields).contains "close".toUTF8 && !own.departs.forgetsClose
  { own with waiting := own.waiting ++ [{ method := asked.method, isLast, held := asked.held }]
             isClosing := own.isClosing || isLast }

/-- A request goes out: the connection, and the bytes, without a content that waits (`Connection.answered`). -/
def Connection.send (own : Connection) (asked : Asked) : Connection × Bytes :=
  (own.sent asked, if asked.held.isSome then asked.writeHead else asked.write)

/-- Whether the connection goes on behind a response to the first request that waits. -/
def Connection.goesOn (own : Connection) (first : Waiting) (reading : Reading) : Bool :=
  !first.isLast && !own.closesBehind &&
    own.departs.persists own.reader own.honorsKeepAlive first.method reading.head reading.length

/-- Some bytes without the empty lines at their beginning, each of which is a CRLF, or an LF where that ends a line (`Reader`). -/
def withoutEmptyLines (reader : Reader) : List UInt8 → List UInt8
  | 0x0d :: 0x0a :: more => withoutEmptyLines reader more
  | 0x0a :: more => if reader.takesLf then withoutEmptyLines reader more else 0x0a :: more
  | own => own

/-- What the bytes that are there say. "If a client receives data on a connection that doesn't have outstanding requests, the
client MUST NOT consider that data to be a valid response; the client SHOULD close the connection, since message delimitation is
now ambiguous, unless the data consists only of one or more CRLF (which can be discarded per Section 2.2)" (RFC 9112, 9.2). -/
def Connection.read : (fuel : Nat) → Connection → Connection × List Event
  | 0, own => (own, [])
  | fuel + 1, own =>
    if own.isClosed then (own, [])
    else match own.reading, own.waiting with
      | none, [] =>
        -- A CR at the end waits for its LF.
        let left := withoutEmptyLines own.reader own.bytes
        if left.isEmpty || left == [0x0d] then ({ own with bytes := left }, []) else (own.over, [.failed .statusLine])
      | none, first :: _ =>
        let isEnd (b : UInt8) := b == 0x0d || b == 0x0a
        let bytes := if own.departs.skipsLinesBefore then own.bytes.dropWhile isEnd else own.bytes
        if own.isDeaf then
          if bytes.isEmpty then ({ own with bytes }, []) else (own.over, .failed .statusLine :: lost (own.waiting.drop 1))
        else match begin own.reader first.method bytes own.departs with
        | .more => (own, [])
        | .wrong why => (own.over, .failed why :: lost (own.waiting.drop 1))
        | .done reading rest =>
          let version := if own.departs.forgetsVersion then own.server.version else some reading.head.version
          let own := { own with server.version := version, isAfterLoss := false }
          let status := reading.head.status
          let isSwitched := status = 101 && (!own.departs.needsUpgrade || !(reading.head.headers.members "Upgrade").isEmpty &&
            (connectionOptions (own.departs.seen reading.head).headers).contains "upgrade".toUTF8)
          if reading.isTunnel then
            ({ own with bytes := [], waiting := [], isClosing := true },
              .tunnel reading.head ⟨rest.toArray⟩ :: lost (own.waiting.drop 1))
          else if isSwitched then
            ({ own with bytes := [], waiting := [], isClosing := true },
              .switched reading.head ⟨rest.toArray⟩ :: lost (own.waiting.drop 1))
          else if isInterim status && status != 101 then
            -- The final response still comes, but "[a] client that receives a "close" connection option MUST cease sending
            -- requests on that connection" (RFC 9112, 9.6), whatever response has it, and none goes out behind one of HTTP/1.0
            -- without `keep-alive` either (RFC 9112, 9.3).
            let isLast := !own.departs.persists own.reader own.honorsKeepAlive first.method reading.head reading.length
            let (own, events) := Connection.read fuel { own with
              bytes := rest, isDeaf := own.departs.endsBehindInterim && isLast
              isClosing := own.isClosing || isLast, closesBehind := own.closesBehind || isLast }
            (own, .interim reading.head :: events)
          else
            -- "A client that receives a "close" connection option MUST cease sending requests on that connection" (RFC 9112,
            -- 9.6): from here on, and not only when its body has come.
            let (own, events) := Connection.read fuel { own with
              bytes := if status = 101 then [] else rest, reading := some reading
              isClosing := own.isClosing || !own.goesOn first reading }
            (own, .final reading.head :: events)
      | some before, first :: more =>
        let (reading, rest) := before.take own.reader own.departs own.bytes
        let part := reading.content.extract before.content.size reading.content.size
        let parts := if part.size = 0 then [] else [Event.content part]
        match reading.body with
        | .chunked (.wrong why) => (own.over, parts ++ .failed why :: lost more)
        | .done =>
          -- "if additional pipelined requests had been sent on the connection, the client SHOULD NOT assume that they will be
          -- processed by the server" (RFC 9112, 9.6).
          let (own, events) :=
            if !own.goesOn first reading then (own.over, lost more)
            else
              let own := { own with bytes := rest, reading := none, waiting := more }
              if more.isEmpty && rest.isEmpty then (own, []) else Connection.read fuel own
          (own, parts ++ .response (reading.response true) :: events)
        | _ => ({ own with bytes := rest, reading := some reading }, parts)
      | some _, [] => (own, [])

/-- With more bytes from the server. -/
def Connection.received (own : Connection) (bytes : Bytes) : Connection × List Event :=
  if own.departs.endsWhenIdle && own.waiting.isEmpty && !own.isClosing && bytes.size != 0 then (own.over, [.failed .statusLine])
  else
    let own := { own with bytes := own.bytes ++ bytes.toList }
    own.read (own.bytes.length + 4)

/-- What becomes of a content that waits, which is that of the last one of `count` requests, by the events: it goes out, `true`,
behind a `100 Continue` for its request, and it does not, `false`, when the final response is there before. A `100 Continue` is
for the first request that has no final response yet (RFC 9112, 9.2). -/
def isReleased (count : Nat) (events : List Event) : Option Bool :=
  (events.foldl (fun (left, found) event => match found, event with
    | some _, _ => (left, found)
    | none, .response _ => (left - 1, none)
    | none, .interim head => (left, if left = 1 && head.status = 100 then some true else none)
    | none, .switched .. => (left, some true)
    | none, .final _ | none, .tunnel .. => (left, if left = 1 then some false else none)
    | none, _ => (left, none)) (count, none)).2

/-- The connection without a content that waits, and that content: it goes out when the server lets it, or when the client has
waited as long as it does (`Http.sendsNow`). -/
def Connection.release (own : Connection) : Connection × Bytes :=
  ({ own with waiting := own.waiting.map ({ · with held := none }) }, (own.waiting.findSome? (·.held)).getD .empty)

/-- With more bytes from the server, the bytes that go out behind them, and the events. Behind a `100 Continue` that is the
content that waits. With another protocol it goes out too, and only then what the application says: "A client cannot begin using
an upgraded protocol on the connection until it has completely sent the request message" (RFC 9110, 7.8). With a final response
it does not go out any more, for that is what waiting is for: a server can "respond with an error message […] before the client
starts filling the pipes with an unnecessary data transfer" (RFC 9110, 10.1.1). Then the request is never whole, no other one
can stand behind it, and the connection ends with this response. -/
def Connection.answered (own : Connection) (bytes : Bytes) : Connection × Bytes × List Event :=
  let (after, events) := own.received bytes
  match own.waiting.findSome? (·.held), isReleased own.waiting.length events with
  | some content, some true => (after.release.1, content, events)
  | some _, some false =>
    let after := { after.release.1 with isClosing := true, closesBehind := true }
    (if after.waiting.isEmpty then after.over else after, .empty, events)
  | _, _ => (after, .empty, events)

/-- With the end of the connection: the response that is being read ends there or is not whole, and the requests behind it have
no answer. -/
def Connection.ended (own : Connection) (ending : Ending) : Connection × List Event :=
  if own.isClosed then (own, [])
  else
    let last := match own.reading with
      | some reading => [Event.response (reading.response (reading.isComplete ending))]
      | none => []
    let left := if own.reading.isSome then own.waiting.drop 1 else own.waiting
    (own.over, last ++ lost left)

/-- What a client does with the connection under it, in this order. -/
inductive Act where
  /-- It stops the body that it is sending. -/
  | stopsSending
  /-- TLS's closure alert: "Clients MUST send a closure alert before closing the connection" (RFC 9112, 9.8). -/
  | closureAlert
  /-- It waits for the server's. -/
  | awaitsAlert
  /-- It closes its side, or all, in order and not by breaking it off. -/
  | closes
deriving DecidableEq, Repr

/-- How a client closes: "A client or server that wishes to time out SHOULD issue a graceful close on the connection" (RFC 9112,
9.5). `waits`: "Clients that do not expect to receive any more data MAY choose not to wait for the server's closure alert and
simply close the connection, thus generating an incomplete close on the server side" (RFC 9112, 9.8). -/
def closing (isSecured waits : Bool) : List Act :=
  (if isSecured then .closureAlert :: if waits then [.awaitsAlert] else [] else []) ++ [.closes]

/-- What a client does when the server has closed its side: "Implementations SHOULD constantly monitor open connections for a
received closure signal and respond to it as appropriate, since prompt closure of both sides of a connection enables allocated
system resources to be reclaimed" (RFC 9112, 9.5). When TLS's closure alert is missing it does the same and nothing breaks: "A
client detecting an incomplete close SHOULD recover gracefully" (RFC 9112, 9.8); what it had read is then not whole, as
`Connection.ended` says. -/
def whenEnded (isSecured : Bool) : List Act :=
  closing isSecured false

/-- What a client does with a response that comes while it is still sending the content: "A client sending a message body SHOULD
monitor the network connection for an error response while it is transmitting the request. If the client sees a response that
indicates the server does not wish to receive the message body and is closing the connection, the client SHOULD immediately
cease transmitting the body and close its side of the connection" (RFC 9112, 9.5). That is an error of a server that says
`close`. -/
def whileSending (own : Head) (isSecured : Bool) : List Act :=
  if (connectionOptions own.headers).contains "close".toUTF8 && 400 ≤ own.status then .stopsSending :: closing isSecured false
  else []

/-- Whether one more connection may be opened to a server: "A client ought to limit the number of simultaneous open connections
that it maintains to a given server. […] this specification does not mandate a particular maximum number of connections but,
instead, encourages clients to be conservative when opening multiple connections" (RFC 9112, 9.4). `most` is what a browser
has. -/
def mayConnect (most open_ : Nat) : Bool :=
  open_ < most

/-- When the first request can go out: for `https` behind the handshake, in which the client begins, and as application data:
"It initiates a connection to the server on the appropriate port and sends the TLS ClientHello to begin the TLS handshake. When
the TLS handshake has finished, the client may then initiate the first HTTP request" (RFC 9112, 9.7). -/
def mayBegin (origin : Origin) (isConnected isSecured : Bool) : Bool :=
  isConnected && (isSecured || origin.scheme != "https".toUTF8)

/-- A message as data of `message/http`: "A recipient of "message/http" data MUST replace any obsolete line folding with one or
more SP characters when the message is consumed" (RFC 9112, 10.1), as `fieldLines` does for all. -/
def messageHead (bytes : List UInt8) : Step Head :=
  head { rejectsSpaceBeforeColon := false } bytes

/-- The type of a message that is data of `message/http`. -/
inductive MessageType where
  | request | response
deriving DecidableEq, Repr

/-- What the parameters of `message/http` say of the message (RFC 9112, 10.1), and where one is not there, its first line:
"version: The HTTP-version number of the enclosed message (e.g., "1.1"). If not present, the version can be determined from the
first line of the body. msgtype: The message type -- "request" or "response". If not present, the type can be determined from
the first line of the body." -/
def messageKind (parameters : List Parameter) (bytes : List UInt8) : Option Version × Option MessageType :=
  let first : List UInt8 := match line {} bytes with
    | .done own _ => own
    | _ => bytes
  let response := version? (first.takeWhile (· != 0x20))
  let request := version? (first.reverse.takeWhile (· != 0x20)).reverse
  let value (name : String) : Option String :=
    (parameters.find? fun own => sameName own.1 name.toUTF8).bind fun own => String.fromUTF8? own.2
  let version := (value "version").bind (fun own => version? s!"HTTP/{own}".toUTF8.toList) <|> response <|> request
  let kind := match value "msgtype" with
    | some "request" => some MessageType.request
    | some "response" => some .response
    | _ => if response.isSome then some .response else if request.isSome then some .request else none
  (version, kind)

/-- Whether a request that got no answer may be sent again without asking anybody: "A client SHOULD NOT automatically retry a
request with a non-idempotent method unless it has some means to know that the request semantics are actually idempotent,
regardless of the method, or some means to detect that the original request was never applied" (RFC 9110, 9.2.2). `neverApplied`
is such a means. "A client SHOULD NOT automatically retry a failed automatic retry." -/
def canRetry (method : Bytes) (neverApplied isRetry : Bool) : Bool :=
  !isRetry && (isIdempotent method || neverApplied)

end Net.Http1
