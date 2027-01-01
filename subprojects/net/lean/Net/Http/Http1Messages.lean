import Net.Http.Http1

/-!
# HTTP/1.1, one message after the other

A reader of what comes on a connection, for a server and for whoever keeps the books of its requests itself (RFC 9112): it takes
bytes and tells what is in them, one thing at a time and with the bytes that are left behind it, so that anybody can stop between
two things and go on later. Behind the head of a message it waits for an answer, `Follows`: only who has sent a request knows
whether its response has content, and only a server whether it goes on with another protocol.

A server says what is wrong with a request, with the status code that belongs to it (`Error.status`), and closes the connection; a
client only closes it.
-/

namespace Net.Http1

open Net.Http

/-! ## Choices -/

/-- What a server does with a request where the texts let it choose, beside `Reader` and `Leeway`. -/
structure Serving where
  /-- A line that goes on with the one before it makes the request faulty, or is a part of that one: "A server that receives an
  obs-fold in a request message […] MUST either reject the message by sending a 400 (Bad Request) […] or replace each received
  obs-fold with one or more SP octets" (RFC 9112, 5.2). -/
  rejectsFolds : Bool := true
  /-- The methods that it has, or any: "An origin server that receives a request method that is unrecognized or not implemented
  SHOULD respond with the 501 (Not Implemented) status code" (RFC 9110, 9.1). -/
  methods : Option (List Bytes) := none
  /-- The longest target that it reads (RFC 9112, 3). -/
  mostTarget : Nat := 65536
  /-- How many bytes can stand behind the sizes of all chunks of one request, or any number: "A server ought to limit the total length
  of chunk extensions received in a request to an amount reasonable for the services provided" (RFC 9112, 7.1.1). -/
  mostExtensions : Option Nat := some 65536
  /-- The major versions that it speaks this way: it "can send a 505 (HTTP Version Not Supported) response if it wishes, for any
  reason, to refuse service of the client's major protocol version" (RFC 9110, 6.2). -/
  majors : List Nat := [1]
  /-- Several spaces can stand between the parts of the first line, and no other white space, where `Reader.takesAnySpace` takes
  any: llhttp. -/
  takesSpaces : Bool := false
  /-- Names that can stand where a version has `HTTP`, each with the methods that a request can have then: llhttp takes `RTSP` and
  `ICE`. One "MAY attempt to recover a usable protocol element from an invalid construct" (RFC 9110, 2.4). -/
  otherNames : List (String × List Bytes) := []
  /-- A request of HTTP/1.1 has to have `Host`; or whoever uses this reader answers one without it. -/
  needsHost : Bool := true
  /-- A request asks for another protocol also with an `Upgrade` that names none, but has commas (RFC 9110, 7.8): llhttp. -/
  asksWithoutName : Bool := false
deriving DecidableEq, Repr

/-- What a server does with a request although a text says something else, for the comparison with Node alone (spec 069 DEC-15);
`DIFFERENCES.md` has each. -/
structure Served extends Serving where
  /-- A target needs not have the form of the grammar, where one that does not match it "SHOULD" be answered with 400 (RFC 9112, 2.2
  and 3.2); and an address has letters and `://` in front, where every `absolute-form` "MUST" be taken (RFC 9112, 3.2.2):
  llhttp (`isAnyTarget`). -/
  takesAnyTarget : Bool := false
  /-- A first line can end behind the target, as in HTTP/0.9, which is none by RFC 9112, 3: llhttp. -/
  takesNoVersion : Bool := false
  /-- `Host` can be there several times, and can be no host, where a server "MUST respond with a 400 (Bad Request) status code" (RFC
  9112, 3.2): llhttp does not look at it, and Node only asks that there is one. -/
  takesAnyHost : Bool := false
  /-- Codings that nobody knows can stand before `chunked`, where a server "SHOULD respond with 501" (RFC 9112, 6.1): llhttp. -/
  takesUnknownCodings : Bool := false
  /-- `Upgrade` counts in a request of HTTP/1.0 too, where a server "MUST ignore that Upgrade field" (RFC 9110, 7.8): llhttp. -/
  switchesOld : Bool := false
  /-- A request without `chunked` as the last coding is told, and is an error only behind its head, where "the server MUST respond with
  the 400 (Bad Request) status code" (RFC 9112, 6.3): llhttp, and a program in Node can answer it with another one. -/
  tellsUnreadable : Bool := false
  /-- The bytes behind a request that asks for another protocol are not read, also when the server ignores its `Upgrade` "to continue
  using the current protocol on that connection" (RFC 9110, 7.8): llhttp, and Node throws them away. -/
  stopsForUpgrade : Bool := false
  /-- What comes behind the last request is an error, which a server answers with 400, also before the last response has gone out, where it
  "MUST NOT process any further requests received on that connection" (RFC 9112, 9.6): llhttp. -/
  refusesLate : Bool := false
  /-- `Connection` in the trailers of a message says as much as in its head, though "[a] recipient MUST NOT merge a trailer field into a
  header section unless the recipient understands the corresponding header field definition and that definition explicitly permits" it
  (RFC 9110, 6.5.1), and so does `Transfer-Encoding` of a response: llhttp. Node's client has a new reader for each response, so no
  program sees it there. -/
  countsTrailers : Bool := false
deriving DecidableEq, Repr

/-! ## The first line of a request -/

/-- Whether a target is one that llhttp takes (`Served.takesAnyTarget`): any visible characters behind `/` or `*`; letters and `://`,
a host of some characters without two `@` in a row, and then a path or a query of any; and for `CONNECT` what can stand behind
`://`. -/
def isAnyTarget (method target : Bytes) : Bool :=
  let own := target.toList
  let isLetter (b : UInt8) : Bool := 0x61 ≤ lowerByte b && lowerByte b ≤ 0x7a
  let isOfHost (b : UInt8) : Bool := isLetter b || 0x30 ≤ b && b ≤ 0x39 || "-_.!~*'()%;:&=+$,[]@".toUTF8.toList.contains b
  let isHost (own : List UInt8) : Bool :=
    let (host, rest) := own.span fun b => b != 0x2f && b != 0x3f
    host.all isOfHost && !(host.zip (host.drop 1)).contains (0x40, 0x40) && rest.all fun b => 0x21 ≤ b && b ≤ 0x7e
  if method == "CONNECT".toUTF8 then isHost own
  else if own.head?.any fun b => b == 0x2f || b == 0x2a then own.all fun b => 0x21 ≤ b && b ≤ 0x7e
  else own.head?.any isLetter && "://".toUTF8.toList.isPrefixOf (own.dropWhile isLetter) && isHost ((own.dropWhile isLetter).drop 3)

/-- The first line of a request: "A request-line begins with a method token, followed by a single space (SP), the request-target,
and another single space (SP), and ends with the protocol version" (RFC 9112, 3), or with any white space between them where the
reader takes that. No white space can be in a target, and nobody guesses which one was meant: "A recipient SHOULD NOT attempt to
autocorrect and then process the request without a redirect" (RFC 9112, 3.2). -/
def requestLine (reader : Reader) (departs : Departures) (served : Served) (own : List UInt8) :
    Except Error (Bytes × Bytes × Version) := do
  let isBetween (b : UInt8) := if reader.takesAnySpace then isSpace b else b == 0x20
  let words := own.splitOnP isBetween
  let words := if reader.takesAnySpace then words.filter (!·.isEmpty) else match words with
    | method :: more => if !served.takesSpaces then words else if more.all List.isEmpty then method :: more.take 1
        else if more.getLast?.any List.isEmpty then words else method :: more.filter (!·.isEmpty)
    | [] => []
  let some method := words[0]? | throw .statusLine
  let method : Bytes := ⟨method.toArray⟩
  if !isToken method then throw .statusLine
  let other := (words[2]?).bind fun own => served.otherNames.find? fun (name, _) => (name ++ "/").toUTF8.toList.isPrefixOf own
  -- Without a version it can be any of them.
  let methods : Option (List Bytes) := match other, words[2]? with
    | some (_, methods), _ => some methods
    | none, none => served.methods.map (· ++ served.otherNames.flatMap (·.2))
    | none, some _ => served.methods
  if !methods.all (·.contains method) then throw .method
  let some target := words[1]? | throw .target
  let target : Bytes := ⟨target.toArray⟩
  if served.mostTarget < target.size then throw .longTarget
  if !(if served.takesAnyTarget then isAnyTarget method target else isTarget method target) then throw .target
  match words.drop 2 with
  | [] => if served.takesNoVersion then return (method, target, { major := 0, minor := 9 }) else throw .version
  | [version] =>
    let version := match other with
      | some (name, _) => "HTTP".toUTF8.toList ++ version.drop name.utf8ByteSize
      | none => version
    let some version := version? version | throw .version
    if !departs.onlyVersions.all (·.contains version) then throw .version
    if !served.majors.contains version.major then throw .major
    return (method, target, version)
  | _ => throw .target

/-! ## How long its content is -/

/-- Where the body of a request ends, by the rules of RFC 9112, 6.3 that are about one: in chunks when `chunked` is the last
coding; "[i]f a Transfer-Encoding header field is present in a request and the chunked transfer coding is not the final encoding,
the message body length cannot be determined reliably", and so when the field is there with nothing in it; by its length; and "[i]f
this is a request message and none of the above are true, then the message body length is zero". A coding that nobody knows is an
error of its own (RFC 9112, 6.1), and so is one in a request of HTTP/1.0, whose framing is faulty. `chunked` twice is what no sender
may do (RFC 9112, 6.1). -/
def requestLength (reader : Reader) (departs : Departures) (served : Served) (version : Version) (headers : Fields) :
    Except Error Length := do
  let own := codings headers
  if headers.has "Transfer-Encoding" then
    if version.major = 0 || version.major = 1 && version.minor = 0 then
      if !departs.readsOldChunks then throw .coding
    if reader.rejectsBothLengths && headers.has "Content-Length" then throw .length
    if reader.rejectsCodingParameters && own.any Coding.isWrong then throw .coding
    if (own.getLast?.bind Coding.known?) != some .chunked || (own.dropLast.any (·.known? == some .chunked)) then throw .coding
    if !served.takesUnknownCodings && own.any (·.known?.isNone) then throw .unknownCoding
    return .chunked
  match contentLength reader.isStrictLength headers with
  | none => throw .length
  | some (some n) => if departs.mostLength.all (n ≤ ·) then return .exactly n else throw .length
  | some none => return .none

/-- Whether `Host` is right in a request: "A server MUST respond with a 400 (Bad Request) status code to any HTTP/1.1 request
message that lacks a Host header field and to any request message that contains more than one Host header field line or a Host
header field with an invalid field value" (RFC 9112, 3.2). One can be empty, for an address without an authority. -/
def isHostRight (served : Served) (version : Version) (headers : Fields) : Bool :=
  match headers.values "Host" with
  | [] => !served.needsHost || version.major = 0 || version.major = 1 && version.minor = 0
  | [own] => served.takesAnyHost || own.size = 0 || (Grammar.Http.Host.find own).isSome
  | _ => served.takesAnyHost

/-- What a server answers to a faulty request, before it closes the connection: "the server SHOULD respond with a 400 (Bad
Request) response and close the connection" (RFC 9112, 2.2), and with a wrong framing it has to (RFC 9112, 6.3). "A server that
receives a method longer than any that it implements SHOULD respond with a 501 (Not Implemented) status code. A server that
receives a request-target longer than any URI it wishes to parse MUST respond with a 414 (URI Too Long) status code" (RFC 9112,
3). "A server that receives a request message with a transfer coding it does not understand SHOULD respond with 501 (Not
Implemented)" (RFC 9112, 6.1). "A server that receives a request header field line, field value, or set of fields larger than it
wishes to process MUST respond with an appropriate 4xx (Client Error) status code" (RFC 9110, 5.4), which 400 is, and one ought to
be the answer to extensions that are too long (RFC 9112, 7.1.1). -/
def Error.status : Error → Nat
  | .method | .unknownCoding => 501
  | .longTarget => 414
  | .major => 505
  | _ => 400

/-! ## Messages -/

/-- What a message begins with. -/
inductive Start where
  | request (method target : Bytes)
  | response (status : Nat) (reason : Bytes)
deriving DecidableEq, Repr

/-- The head of a message, and what it says of the connection. -/
structure Message where
  start : Start
  version : Version
  headers : Fields
  /-- The connection goes on behind it (RFC 9112, 9.3), when its response has content as one to `GET` has. -/
  persists : Bool
  /-- It asks for another protocol, or is what one begins with: `CONNECT`, `Upgrade` that `Connection` lists too (RFC 9110,
  7.8), or a 101. "A server that receives an Upgrade header field in an HTTP/1.0 request MUST ignore that Upgrade field" (RFC
  9110, 7.8). -/
  switches : Bool
deriving DecidableEq, Repr

/-- What comes behind a head, as whoever reads it says: only they know what was asked for, and what they do with it. -/
structure Follows where
  /-- Its content, if its fields say that there is some: not behind a response to `HEAD`. A server that does not read that of a request
  reads nothing behind it either, no request and no other protocol: it "MUST read the entire request message body or close the
  connection after sending its response; otherwise, the remaining data on a persistent connection would be misinterpreted as the next
  request" (RFC 9112, 9.3). -/
  content : Bool := true
  /-- Another protocol, behind that content. -/
  another : Bool := false
deriving DecidableEq, Repr

/-- What is told of a connection. -/
inductive Piece where
  /-- The first byte of a message is there. -/
  | begins
  | head (own : Message)
  /-- A chunk of so many bytes, with so many bytes in its extensions; the last one has none. -/
  | chunk (size extensions : Nat)
  /-- Some of the content, however it was cut. -/
  | content (bytes : Bytes)
  /-- The end of a chunk that has bytes. -/
  | chunkEnds
  /-- The trailers of a message in chunks, when it has some. -/
  | trailers (fields : Fields)
  /-- The end of a message, and whether another one can come behind it. -/
  | ends (persists : Bool)
  /-- It is no HTTP, from the bytes on that are left. -/
  | failed (why : Error)
deriving DecidableEq, Repr

/-- A piece as a stack tells it to its program (`Departures.told`). -/
def Piece.told (own : Piece) (departs : Departures) : Piece :=
  match own with
  | .head own => .head { own with headers := departs.told own.headers }
  | .trailers own => .trailers (departs.told own)
  | own => own

/-- The lines of a section of fields that are there, the last one first: those that go on put behind the one before them, and as
they came; and how much more they may have. -/
structure Lines where
  lines : List (List UInt8) := []
  came : List (List UInt8) := []
  room : Nat
deriving DecidableEq, Repr

/-- The bytes of the lines as they came, each with its end. -/
def Lines.bytes (own : Lines) : List UInt8 :=
  (own.came.reverse.map (· ++ [0x0d, 0x0a])).flatten

/-- Where a reader is. -/
inductive Place where
  /-- No message has begun. -/
  | before
  | firstLine
  | fields (start : Start) (version : Version) (own : Lines)
  /-- Behind a head, until somebody says what follows. -/
  | answer (own : Message) (length : Except Error Length)
  | exactly (left : Nat)
  | untilClose
  | size
  | data (left : Nat)
  | behind
  | trailers (own : Lines)
  /-- The message is over, and nobody has been told. -/
  | done
  /-- The last message is over: "The server MUST NOT process any further requests received on that connection" (RFC 9112,
  9.6). -/
  | last
  /-- What comes is another protocol. -/
  | another
  | failed (why : Error)
deriving Repr

/-- A reader of messages. -/
structure Parser where
  /-- It reads requests, or responses. -/
  isServer : Bool
  reader : Reader := {}
  departs : Departures := {}
  served : Served := {}
  honorsKeepAlive : Bool := true
  place : Place := .before
  /-- The beginning of a line that is not whole, the last byte first, and how many bytes it has. -/
  held : List UInt8 := []
  size : Nat := 0
  /-- What was said to follow the message that is being read, and whether the connection goes on behind it. -/
  follows : Follows := {}
  persists : Bool := true
  /-- It is an interim response, and the final one still comes. -/
  isInterim : Bool := false
  /-- How many bytes have stood behind the sizes of its chunks. -/
  extended : Nat := 0
  /-- Its head, for what its trailers change (`Served.countsTrailers`). -/
  head : Option Message := none
deriving Repr

/-- One more line of a section, or that it is wrong. -/
def Lines.add (own : Lines) (reader : Reader) (rejectsFolds : Bool) (line : List UInt8) : Except Error Lines := do
  if own.room < line.length then throw .tooLong
  let own := { own with room := own.room - line.length, came := line :: own.came }
  if line.head?.any isBlank then
    match own.lines with
    | [] => if reader.rejectsSpaceBeforeFields then throw .space else return own
    | last :: before =>
      if rejectsFolds then throw .field
      let last := (last.reverse.dropWhile isBlank).reverse ++ [0x20] ++ line.dropWhile isBlank
      let _ ← fieldLine reader last
      return { own with lines := last :: before }
  else
    let _ ← fieldLine reader line
    return { own with lines := line :: own.lines }

/-- The fields of a section that is whole. -/
def Lines.fields (own : Lines) (reader : Reader) : Except Error Fields :=
  own.lines.reverse.mapM (fieldLine reader)

/-- The reader of fields: "A server MUST reject, with a response status code of 400 (Bad Request), any received request message
that contains whitespace between a header field name and colon" (RFC 9112, 5.1). -/
def Parser.ofFields (own : Parser) : Reader :=
  if own.isServer then { own.reader with rejectsSpaceBeforeColon := true } else own.reader

/-- A head that is whole, and how long its content is. "Regardless, the server MUST close the connection after responding to such
a request to avoid the potential attacks" (RFC 9112, 6.1): one that has a length and a transfer coding. -/
def Parser.whole (own : Parser) (start : Start) (version : Version) (lines : Lines) :
    Except Error (Message × Except Error Length) := do
  let headers ← lines.fields own.ofFields
  let departs := own.departs
  match start with
  | .request method target =>
    if departs.mostHead.any (· ≤ target.size + sizeOfHead true lines.bytes) then throw .tooLong
    -- Fields are not left out: "Ignoring such header fields would increase the server's vulnerability to request smuggling
    -- attacks" (RFC 9110, 5.4).
    if departs.mostFields.any (· < headers.length) then throw .tooLong
    if let some why := { departs with mostHead := none }.refusedFields? true headers lines.bytes then throw why
    if !isHostRight own.served version headers then throw .host
    let seen := departs.seen { version, status := 0, reason := .empty, headers }
    let length := requestLength own.reader departs own.served version seen.headers
    let isUnreadable := (codings seen.headers).all (·.known? != some .chunked) && length matches .error .coding
    if let .error why := length then if !(own.served.tellsUnreadable && isUnreadable) then throw why
    -- "A CONNECT request message does not have content" (RFC 9110, 9.3.6).
    let isTunnel := method == "CONNECT".toUTF8
    let isOld := version.major = 0 || version.major = 1 && version.minor = 0
    let asks := (!(headers.members "Upgrade").isEmpty ||
        own.served.asksWithoutName && (headers.values "Upgrade").any (!·.isEmpty)) &&
      (connectionOptions seen.headers).contains "upgrade".toUTF8 && (!isOld || own.served.switchesOld)
    let length := if isTunnel || asks && isUnreadable then .ok .none else length
    let hasBoth := headers.has "Content-Length" && headers.has "Transfer-Encoding"
    let persists := !hasBoth && departs.persists own.reader own.honorsKeepAlive "GET".toUTF8
      { version, status := 200, reason := .empty, headers } (length.toOption.getD .none)
    return ({ start, version, headers, persists, switches := asks || isTunnel }, length)
  | .response status reason =>
    let head : Head := { version, status, reason, headers }
    -- The number of a status has three digits, also one that begins with 0.
    let digits := (toString status).toUTF8.toList
    let line := (writeVersion version).toList ++ [0x20] ++ List.replicate (3 - digits.length) 0x30 ++ digits ++ [0x20] ++ reason.toList ++ [0x0d, 0x0a]
    if let some why := departs.refusedFields? false headers (line ++ lines.bytes) then throw why
    let length := departs.length own.reader "GET".toUTF8 head (line ++ lines.bytes)
    if let .error why := length then if departs.checksAllLengths then throw why
    let persists := length.toOption.any (departs.persists own.reader own.honorsKeepAlive "GET".toUTF8 head ·)
    let names := !(headers.members "Upgrade").isEmpty && (connectionOptions (departs.seen head).headers).contains "upgrade".toUTF8
    return ({ start, version, headers, persists, switches := status = 101 && (names || !departs.needsUpgrade) }, length)

/-- Whether the connection goes on behind a message with these trailers: they say nothing of that, but where a stack counts them
(`Served.countsTrailers`). -/
def Parser.persistsBehind (own : Parser) (trailers : Fields) : Bool :=
  match own.served.countsTrailers, own.head with
  | true, some head =>
    if trailers.isEmpty then own.persists else
    let status := match head.start with
      | .request .. => 200
      | .response status _ => status
    let all : Head := { version := head.version, status, reason := .empty, headers := head.headers ++ trailers }
    let length : Length := if own.isServer then .chunked
      else ((lengthOf own.reader "GET".toUTF8 (own.departs.seen all)).toOption).getD .untilClose
    own.departs.persists own.reader own.honorsKeepAlive "GET".toUTF8 all length
  | _, _ => own.persists

/-- The first thing that these bytes tell, with those behind it, or nothing before there are more. Behind an error it is the same
for ever. Behind the last request nothing is told: "The server MUST NOT process any further requests received on that connection" (RFC
9112, 9.6). "In the interest of robustness, a server that is expecting to receive and parse a request-line SHOULD ignore at least one
empty line (CRLF) received prior to the request-line" (RFC 9112, 2.2): it ignores all. -/
def Parser.next (own : Parser) (bytes : List UInt8) : Parser × Option Piece × List UInt8 :=
  let fail (why : Error) : Parser × Option Piece × List UInt8 :=
    ({ own with place := .failed why, held := [], size := 0 }, some (.failed why), bytes)
  let at_ (place : Place) : Parser := { own with place, held := [], size := 0 }
  let hold (own : Parser) (held : List UInt8) (size : Nat) : Parser × Option Piece × List UInt8 := ({ own with held, size }, none, [])
  -- A line, or that there is none yet.
  let line (then_ : List UInt8 → List UInt8 → Parser × Option Piece × List UInt8) (limit : Unit → Error) :=
    match restOfLine own.reader (own.reader.line - own.size) own.held bytes with
    | .more => hold own (bytes.reverse ++ own.held) (own.size + bytes.length)
    | .wrong _ => fail (limit ())
    | .done line rest => then_ line rest
  -- Here only a CR can have been held.
  let all := own.held ++ bytes
  let skipped : List UInt8 :=
    if own.departs.skipsLinesBefore then all.dropWhile fun b => b == 0x0d || b == 0x0a
    else withoutEmptyLines own.reader all
  match own.place with
  | .failed why => (own, some (.failed why), bytes)
  | .answer .. | .another => (own, none, bytes)
  | .before =>
    let left := if own.isServer || own.departs.skipsLinesBefore then skipped else all
    if left.isEmpty || own.isServer && left == [0x0d] then hold own left left.length
    else ({ at_ .firstLine with persists := true, follows := {}, isInterim := false, extended := 0, head := none }, some .begins, left)
  | .last =>
    if own.isServer && !own.served.refusesLate then (at_ .last, none, [])
    else if skipped.isEmpty || skipped == [0x0d] then hold own skipped skipped.length else fail .late
  | .firstLine =>
    -- One that is too long is so by its method, by its target, or by what stands behind both.
    let limit (_ : Unit) : Error := if !own.isServer then .tooLong else
      let first := ((own.held.reverse ++ bytes).take own.reader.line).dropWhile isBlank
      let target := (first.dropWhile (!isBlank ·)).dropWhile isBlank
      if target.isEmpty then .method else if target.any isBlank then .tooLong else .longTarget
    line (limit := limit) fun line rest =>
      let lines : Lines := { room := own.reader.fields }
      if own.isServer then match requestLine own.reader own.departs own.served line with
        | .ok (method, target, version) => (at_ (.fields (.request method target) version lines), none, rest)
        | .error why => fail why
      else match statusLine own.reader (own.departs.named line) with
        | .ok (version, status, reason) =>
          if !own.departs.onlyVersions.all (·.contains version) then fail .version
          else (at_ (.fields (.response status reason) version lines), none, rest)
        | .error why => fail why
  | .fields start version lines => line (limit := fun _ => .tooLong) fun line rest =>
    if line.isEmpty then
      match own.whole start version lines with
      | .ok (head, length) => (at_ (.answer head length), some (.head head), rest)
      | .error why => fail why
    else match lines.add own.ofFields (own.isServer && own.served.rejectsFolds) line with
      | .ok lines => (at_ (.fields start version lines), none, rest)
      | .error why => fail why
  | .exactly left =>
    if bytes.isEmpty then (own, none, [])
    else
      let part := bytes.take left
      let left := left - part.length
      (at_ (if left = 0 then .done else .exactly left), some (.content ⟨part.toArray⟩), bytes.drop part.length)
  | .untilClose => if bytes.isEmpty then (own, none, []) else (own, some (.content ⟨bytes.toArray⟩), [])
  | .size => line (limit := fun _ => .extension) fun line rest =>
    let digits := line.takeWhile fun b => (hexValue? b).isSome
    match chunkSize own.reader own.departs line with
    | none => fail (if (hexadecimal? digits).any (fun size => own.departs.mostLength.all (size ≤ ·)) then .extension else .chunk)
    | some size =>
      let behind := line.drop digits.length
      let extended := own.extended + behind.length
      if own.isServer && own.served.mostExtensions.any (· < extended) then fail .extension
      else
        let extensions := (extensions? (!own.departs.refusesBadSpace) behind).getD behind.length
        let place := if size = 0 then .trailers { room := own.reader.fields } else .data size
        ({ at_ place with extended }, some (.chunk size extensions), rest)
  | .data left =>
    if bytes.isEmpty then (own, none, [])
    else
      let part := bytes.take left
      let left := left - part.length
      (at_ (if left = 0 then .behind else .data left), some (.content ⟨part.toArray⟩), bytes.drop part.length)
  | .behind => match Http1.line own.reader (all.take 2) with
    | .done [] _ => match Http1.line own.reader all with
      | .done _ rest => (at_ .size, some .chunkEnds, rest)
      | _ => fail .chunkEnd
    | .more => if all.isEmpty || all == [0x0d] then hold own all all.length else fail .chunkEnd
    | _ => fail .chunkEnd
  | .trailers lines => line (limit := fun _ => .tooLong) fun line rest =>
    if line.isEmpty then
      match lines.fields own.ofFields with
      | .error why => fail why
      | .ok trailers => match own.departs.refusedFields? true trailers lines.bytes with
        | some why => fail why
        | none =>
          if own.departs.checksAllLengths && trailers.has "Content-Length" then fail .length
          else if own.departs.checksAllLengths && own.isServer && trailers.has "Transfer-Encoding" then fail .coding
          else if own.isServer && own.departs.mostFields.any (· < trailers.length) then fail .tooLong
          else ({ at_ .done with persists := own.persistsBehind trailers }, if trailers.isEmpty then none else some (.trailers trailers),
            rest)
    else match lines.add own.ofFields (own.isServer && own.served.rejectsFolds) line with
      | .ok lines => (at_ (.trailers lines), none, rest)
      | .error why => fail why
  | .done =>
    let persists := own.persists || own.isInterim && !own.departs.endsBehindInterim
    (at_ (if own.follows.another then .another else if persists then .before else .last), some (.ends persists), bytes)

/-- What follows the head that was told last. Its length is only looked at when there is content: "Any response to a HEAD request
[…] is always terminated by the first empty line after the header fields, regardless of the header fields present in the message"
(RFC 9112, 6.3). A response to `HEAD` leaves the connection as it is, though it says nothing of a length (RFC 9112, 9.3). Behind a
request whose content is not read nothing is a request any more, whatever is called then (`nothing_behind_unread`). -/
def Parser.answer (own : Parser) (follows : Follows) : Parser :=
  match own.place with
  | .answer head length =>
    let isInterim := match head.start with
      | .response status _ => Http.isInterim status && status != 101
      | .request .. => false
    -- Without content nothing is read to the end of the connection.
    let without := match head.start with
      | .response status reason => { own.departs with closesBehindHead := false }.persists own.reader own.honorsKeepAlive "HEAD".toUTF8
          { version := head.version, status, reason, headers := head.headers } .none
      | .request .. => head.persists
    let isSwitch := head.switches || head.start matches .response 101 _
    let follows := { follows with another := follows.another || own.served.stopsForUpgrade && isSwitch }
    let own := { own with follows, isInterim, persists := if follows.content then head.persists else without, head := some head }
    let isUnread := (head.start matches .request ..) && !(length matches .ok .none | .ok (.exactly 0))
    if !follows.content then
      if isUnread then { own with place := .done, persists := false, follows := { content := false, another := false } }
      else { own with place := .done }
    else match length with
      | .error why => { own with place := .failed why }
      | .ok .none | .ok .tunnel | .ok (.exactly 0) => { own with place := .done }
      | .ok (.exactly n) => { own with place := .exactly n }
      | .ok .chunked => { own with place := .size }
      | .ok .untilClose => { own with place := .untilClose }
  | _ => own

/-- The server closes the connection behind its answer: "A server that sends a "close" connection option MUST initiate closure of
the connection (see below) after it sends the response containing the "close" connection option. The server MUST NOT process any
further requests received on that connection" (RFC 9112, 9.6). -/
def Parser.closes (own : Parser) : Parser :=
  match own.place with
  | .before => { own with place := .last }
  | .answer head length => { own with place := .answer { head with persists := false } length }
  | _ => { own with persists := false, head := none }

/-- The next message, behind another protocol that was none after all. Only who has got the bytes behind `another` can say so: what
somebody has read of them there is gone, and what this reader gets next has to be the beginning of a message. -/
def Parser.again (own : Parser) : Parser :=
  match own.place with
  | .another => { own with place := if own.persists then .before else .last }
  | _ => own

/-- The end of the connection: that of a message whose content goes so far, nothing where no message is being read, or an error,
for "the recipient MUST consider the message to be incomplete and close the connection" (RFC 9112, 6.3). -/
def Parser.finish (own : Parser) : Parser × Option Piece :=
  match own.place with
  | .before | .last | .another => ({ own with held := [], size := 0 }, none)
  | .failed why => (own, some (.failed why))
  | .untilClose => ({ own with place := .last }, some (.ends false))
  | .done => ({ own with place := .last }, some (.ends own.persists))
  | _ => ({ own with place := .failed .cut, held := [], size := 0 }, some (.failed .cut))

/-- Something that was told, with the reader behind it and the bytes that it had not read: who stops there goes on with these two. -/
structure Told where
  piece : Piece
  after : Parser
  left : List UInt8
deriving Repr

/-- All that some bytes tell, up to the next head that waits for an answer, and where the reader is then. Two things at most come
without a byte of their own, the beginning of a message and its end, and lines of a head tell nothing. -/
def Parser.read (own : Parser) (bytes : List UInt8) : Parser × List Told × List UInt8 :=
  go (3 * bytes.length + 4) own bytes []
where
  go : Nat → Parser → List UInt8 → List Told → Parser × List Told × List UInt8
    | 0, own, bytes, told => (own, told.reverse, bytes)
    | fuel + 1, own, bytes, told =>
      let (after, one, left) := own.next bytes
      let told := match one with
        | some piece => { piece, after, left } :: told
        | none => told
      match after.place, one with
      | .answer .., _ | .failed _, _ | .another, none => (after, told.reverse, left)
      | _, some _ | .done, none => go fuel after left told
      -- Nothing was told: a line of a head was read, or all bytes wait for more.
      | _, none => if left.isEmpty then (after, told.reverse, left) else go fuel after left told

end Net.Http1
