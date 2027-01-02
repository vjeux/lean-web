import Net.Http.Http1Messages
import Net.Http.Http2Server
import Net.Profile.Node
import Net.Run.Read
import Net.Run.Values

/-!
# Connections of HTTP/1.1 and HTTP/2, asked line by line

It is one end of a connection, the client's where nothing else is said, and whoever asks carries its bytes. `ask` is one of these, with
bytes in hexadecimal digits:

- `http1` begins a connection of HTTP/1.1. `reader` has what it does with bytes that are no HTTP, by the names of
  `Net.Http1.Reader`, and `leeway` what else the texts leave open, by those of `Net.Http1.Leeway`; or `profile` is `node`, which
  is there for the comparison with it. `server` is the version that the server is known to have, `[1, 1]`, without which
  no request goes out in chunks (RFC 9112, 6.1); `honorsKeepAlive`, `pipelines` and `isAfterLoss` can be there.
- `messages` begins to read messages of HTTP/1.1 for somebody who keeps the books of the requests: those of a client, `isServer`,
  with what the server does by the names of `Net.Http1.Serving` in `serving`; else those of a server. `reader`, `leeway`,
  `honorsKeepAlive` and `profile` are as above. `feed` has `bytes`, and its `events` say how many of them are `left` behind each. `at`
  says where the reader is: at an `answer` it needs one behind a head, `answer` with `content` and `another`, before the bytes that are
  left can be read; `another` is another protocol, `last` the end of the last message, and `before` the place between two.
  `closes` says that the server ends the connection behind its answer, `again` that another protocol was none,
  and `finish` that the connection has ended.
- `http2` begins one of HTTP/2 with its `settings`, `[<number>, <value>]`, or those that go with the choices, and with
  `choices` and `leeway`, by the names of `Net.Http2.Choices` and `Net.Http2.Leeway`, or with the `profile` `node`. With `isServer` it is
  the server's end (`Net.Http2.Server`), with `choices` and with `serving`, by the names of `Net.Http2.Serving`. There a request comes with the `tunnel` that it asks for, its `site`, which is the
  authority that it is for, and how soon the client wants the response, in `priorities`. `respond` answers on a `stream` with `status` and
  `fields`, and `isEnd` when nothing follows; `promise` makes a request `on` the stream of another one, for one of the `hosts`; `alternatives`
  says with a `value` of `Alt-Svc` where else the resources of an `origin` are, or those of the origin of a `stream`, and `origins` for which
  `origins` the connection is; and `announce` says that the end comes, which `leave` is.
- `request` sends one: `method`, `uri` and `fields`; then its `content`, or `parts` of it with `trailers`, in HTTP/1.1, whose
  `habit` says how it wants its connections, and `isProxied` that it goes to a proxy. In HTTP/2 `hasContent` says that more
  comes, `protocol` is that of an extended CONNECT, `isWebSocket` that this is one, `indexing`, `huffman` and the names in `sensitive`
  say how its fields are written (`Net.Hpack.Encoder`), and `priority` is that of RFC 7540, `[<exclusive>, <stream>, <weight>]`. `isServer` says that the request is for
  the server and not for one of its resources.
- `receive` has `bytes` of the server, `end` says that its side is over, and `isBroken` that it broke off.
- `wait` says how many milliseconds, `time`, have gone by since a request of HTTP/1.1 whose content waits for `100 Continue`,
  which its `waits` said; a client waits for `most` of them.
- In HTTP/2 there are `data` for a `stream` with `isEnd` and `padding`, which a head can have too, `trailers`, `skip` with the number that
  the next `stream` gets, `room` for a stream or for the whole
  connection, `cancel` with a `code`, `closeTunnel` and `breakTunnel`, `prioritize` with a `value`, `ping`, `settings`, `leave`,
  which can say a `code`, `bytes` for who looks for a fault, and the `last` stream that is taken, `calm` and `timeout`. The names of the
  fields that are never to be indexed come as `sensitive` in front of the head that has them.

The answer has the bytes for the server, `out`, the `events`, and what can go on: `canSend` or `canOpen`. For responses of
HTTP/1.1 `left` has the transfer codings that are still to be taken off, and a request comes back as the `message` that it is.
-/

namespace Net.Run

open Protocol (Json)
open Net.Http

/-- A connection, and what else it was told. -/
inductive Http where
  | one (own : Http1.Connection) (pipelines : Bool)
  /-- With the bytes that are no whole frame. -/
  | two (own : Http2.Stack) (bytes : Bytes)
  | server (own : Http2.Server) (bytes : Bytes)
  | messages (own : Http1.Parser)

/-- What comes back for a request. -/
def said (out : Bytes) (events : List Json) (more : List (String × Json) := []) : Json :=
  .obj ([("out", .ofHex out), ("events", .arr events)] ++ more)

def event (what : String) (more : List (String × Json) := []) : Json := .obj (("is", .str what) :: more)

/-- A request that cannot be sent now, or never. -/
def refused (why : String) : Json := said .empty [event why]

/-! ## HTTP/1.1 -/

def reader (r : Json) : Except String Http1.Reader := do
  let own : Http1.Reader := {}
  let r ← r.getD "reader" some (.obj [])
  r.only ["takesLf", "rejectsBareCr", "takesAnySpace", "rejectsSpaceBeforeFields", "rejectsSpaceBeforeColon",
    "rejectsBadValues",
    "isStrictLength", "rejectsBothLengths", "rejectsCodingParameters", "line", "fields"]
  return {
    takesLf := ← flag r "takesLf" own.takesLf, rejectsBareCr := ← flag r "rejectsBareCr" own.rejectsBareCr
    takesAnySpace := ← flag r "takesAnySpace" own.takesAnySpace
    rejectsSpaceBeforeFields := ← flag r "rejectsSpaceBeforeFields" own.rejectsSpaceBeforeFields
    rejectsSpaceBeforeColon := ← flag r "rejectsSpaceBeforeColon" own.rejectsSpaceBeforeColon
    rejectsBadValues := ← flag r "rejectsBadValues" own.rejectsBadValues
    isStrictLength := ← flag r "isStrictLength" own.isStrictLength
    rejectsBothLengths := ← flag r "rejectsBothLengths" own.rejectsBothLengths
    rejectsCodingParameters := ← flag r "rejectsCodingParameters" own.rejectsCodingParameters
    line := ← r.getD "line" Json.nat? own.line, fields := ← r.getD "fields" Json.nat? own.fields }

/-- What a client does where the texts say nothing. -/
def leeway (r : Json) : Except String Http1.Leeway := do
  let r ← r.getD "leeway" some (.obj [])
  r.only ["takesOtherNames", "skipsLinesBefore", "refusesControls", "mostLength", "mostHead", "checksExtensions",
    "mostExtensions", "mostFields", "checksAllLengths", "splitsConnection", "closesLoosely", "closesByProxyConnection",
    "closesBehindHead", "endsWhenIdle", "needsUpgrade"]
  return {
    takesOtherNames := ← flag r "takesOtherNames", skipsLinesBefore := ← flag r "skipsLinesBefore"
    refusesControls := ← flag r "refusesControls", mostLength := ← nat? r "mostLength", mostHead := ← nat? r "mostHead"
    checksExtensions := ← flag r "checksExtensions", mostExtensions := ← nat? r "mostExtensions"
    mostFields := ← nat? r "mostFields", checksAllLengths := ← flag r "checksAllLengths"
    splitsConnection := ← flag r "splitsConnection", closesLoosely := ← flag r "closesLoosely"
    closesByProxyConnection := ← flag r "closesByProxyConnection"
    closesBehindHead := ← flag r "closesBehindHead", endsWhenIdle := ← flag r "endsWhenIdle"
    needsUpgrade := ← flag r "needsUpgrade" }

def headOf (own : Http1.Head) : List (String × Json) :=
  let known : List Version := [{ major := 1, minor := 0 }, { major := 1, minor := 1 }]
  [("status", ofNat own.status), ("reason", .ofBytes own.reason), ("fields", ofFields own.headers),
    ("version", .ofBytes (Http1.writeVersion own.version)),
    ("readAs", ofOption (.ofBytes ∘ Http1.writeVersion) (Version.processed known own.version))]

def eventOf1 : Http1.Event → Json
  | .interim head => event "interim" (headOf head)
  | .final head => event "final" (headOf head)
  | .content bytes => event "content" [("bytes", .ofHex bytes)]
  | .response own => event "response" [("response", ofResponse own),
      ("codings", .arr ((contentCodings own.headers).map .ofBytes))]
  | .tunnel head bytes => event "tunnel" (headOf head ++ [("bytes", .ofHex bytes)])
  | .switched head bytes => event "switched" (headOf head ++ [("bytes", .ofHex bytes)])
  | .failed why => event "failed" [("why", named why)]
  | .unanswered own => event "unanswered" [("method", .ofBytes own.method),
      ("canRetry", .bool (Http1.canRetry own.method false false))]

/-- What a client does with the connection behind these events: with a response that comes while it still sends, `isSending`,
and with the end of the other side. -/
def actsOf (events : List Http1.Event) (isSending isSecured : Bool) : List Http1.Act :=
  events.flatMap fun
    | .interim head | .final head | .tunnel head _ | .switched head _ => if isSending then Http1.whileSending head isSecured
        else []
    | .failed _ => Http1.closing isSecured false
    | .content _ | .response _ | .unanswered _ => []

/-- The transfer codings that each response still has, the last one first (`leftCodings`): chunks are gone. The first one is for
the first request that waited. -/
def codingsOf (own : Http1.Connection) (events : List Http1.Event) : List Json :=
  let heads := events.filterMap fun
    | .response own =>
      some ({ version := own.version, status := own.status, reason := own.reason, headers := own.headers } : Http1.Head)
    | _ => none
  (heads.zip own.waiting).map fun (head, waiting) => match Http1.lengthOf own.reader waiting.method head with
    | .ok length => .arr ((Http1.leftCodings head length).map fun one => .ofBytes one.name)
    | .error why => named why

def answer1 (own : Http1.Connection) (pipelines : Bool) (out : Bytes) (events : List Http1.Event) (acts : List Http1.Act := [])
    (codings : List Json := []) : Json × Option Http :=
  (said out (events.map fun one => eventOf1 (one.told own.departs)) ([("canSend", .bool (own.canSend pipelines)), ("isClosed", .bool own.isClosed)] ++
    (if acts.isEmpty then [] else [("acts", .arr (acts.map named))]) ++
    if codings.isEmpty then [] else [("left", .arr codings)]), some (.one own pipelines))

/-- What a request says of its connection. -/
def habit (r : Json) : Except String Http1.Habit := do
  if (← r.getD "habit" some .null) == .str "node" then return Node.habit
  let r ← r.getD "habit" some (.obj [])
  return { persists := ← flag r "persists" true, asksToKeepAlive := ← flag r "asksToKeepAlive"
           alwaysSaysKeepAlive := ← flag r "alwaysSaysKeepAlive" }

/-- What a client knows of fields that no text here defines. -/
def knowledge (r : Json) : Except String Http1.Knowledge :=
  return { trailers := ← strings r "mayTrail", lists := ← strings r "lists" }

def request1 (r : Json) (own : Http1.Connection) (pipelines : Bool) : Except String (Json × Option Http) := do
  let method ← bytes r "method"
  let uri ← uri r "uri"
  let isProxied ← flag r "isProxied"
  let known ← knowledge r
  let content ← bytes? r "content"
  let parts ← r.getD "parts" (fun own => (own.arr?.bind (·.mapM Json.bytes?)).map some) none
  let trailers ← fields r "trailers"
  let codings := (← strings r "codings").map String.toUTF8
  let body : Option Http1.Sending := (parts.map (.parts · trailers codings)).orElse fun _ => content.map .known
  -- A content that waits for `100 Continue` says so.
  let headers := (← fields r) ++ expects (content.orElse fun _ => parts.map (join .empty)) (← flag r "waits")
  match targetFor method uri isProxied (← flag r "isServer") with
  | none => return (refused "noTarget", some (.one own pipelines))
  | some target =>
    let asked : Http1.Asked := { method, target, host := hostOf uri, fields := headers, body }
    let asked := asked.withHabit (← habit r) own.server isProxied
    if !asked.isValid own.server known then return (refused "isRefused", some (.one own pipelines))
    if !own.canSend pipelines then return (refused "notNow", some (.one own pipelines))
    let message := asked.message
    let (after, out) := own.send asked
    let (said, after) := answer1 after pipelines out []
    let shown := Json.obj [("method", .ofBytes message.method), ("target", .ofBytes message.target),
      ("version", .ofBytes (Http1.writeVersion message.version)), ("fields", ofFields message.headers),
      ("content", ofOption .ofBytes message.content), ("trailers", ofFields message.trailers)]
    return (match said with | .obj all => .obj (all ++ [("message", shown)]) | other => other, after)

def ask1 (r : Json) (own : Http1.Connection) (pipelines : Bool) (ask : String) : Except String (Json × Option Http) := do
  match ask with
  | "request" => request1 r own pipelines
  | "receive" =>
    let isSending ← flag r "isSending"
    let (after, out, events) := own.answered (← r.get "bytes" Json.hex?)
    return answer1 after pipelines out events (actsOf events isSending (← flag r "isSecured")) (codingsOf own events)
  | "wait" =>
    let behavior : Behavior := { waitsForContinue := ← r.getD "most" Json.nat? ({} : Behavior).waitsForContinue }
    let (after, out) := if sendsNow behavior false (← r.get "time" Json.nat?) then own.release else (own, .empty)
    return answer1 after pipelines out []
  | "end" =>
    let (after, events) := own.ended (if ← flag r "isBroken" then .broken else .orderly)
    return answer1 after pipelines .empty events (Http1.whenEnded (← flag r "isSecured")) (codingsOf own events)
  | other => throw s!"HTTP/1.1 has no `{other}`"

/-! ## Messages of HTTP/1.1 -/

/-- What a server does with a request where the texts let it choose. -/
def serving (r : Json) : Except String Http1.Serving := do
  let own : Http1.Serving := {}
  let methods ← r.getD "serving" (fun r => match r.field? "methods" with
    | none => some none
    | some all => (all.arr?.bind (·.mapM Json.bytes?)).map some) none
  let majors ← r.getD "serving" (fun r => match r.field? "majors" with
    | none => some own.majors
    | some all => all.arr?.bind (·.mapM Json.nat?)) own.majors
  let r ← r.getD "serving" some (.obj [])
  r.only ["rejectsFolds", "methods", "mostTarget", "mostExtensions", "majors", "takesSpaces", "needsHost", "asksWithoutName"]
  return {
    methods, majors, rejectsFolds := ← flag r "rejectsFolds" own.rejectsFolds
    mostTarget := ← r.getD "mostTarget" Json.nat? own.mostTarget, takesSpaces := ← flag r "takesSpaces"
    mostExtensions := ← r.getD "mostExtensions" (fun | .null => some none | own => own.nat?.map some) own.mostExtensions
    needsHost := ← flag r "needsHost" own.needsHost, asksWithoutName := ← flag r "asksWithoutName" }

def messageOf (own : Http1.Message) : List (String × Json) :=
  (match own.start with
    | .request method target => [("method", .ofBytes method), ("target", .ofBytes target)]
    | .response status reason => [("status", ofNat status), ("reason", .ofBytes reason)]) ++
  [("version", .ofBytes (Http1.writeVersion own.version)), ("fields", ofFields own.headers), ("persists", .bool own.persists),
    ("switches", .bool own.switches)]

/-- An event with how many bytes are left behind it. A fault has the status code that a server answers with. -/
def eventOfPiece (own : Http1.Told) : Json :=
  let left := ("left", ofNat own.left.length)
  match own.piece.told own.after.departs with
  | .begins => event "begins" [left]
  | .head own => event "head" (messageOf own ++ [left])
  | .chunk size extensions => event "chunk" [("size", ofNat size), ("extensions", ofNat extensions), left]
  | .content bytes => event "content" [("bytes", .ofHex bytes), left]
  | .chunkEnds => event "chunkEnds" [left]
  | .trailers fields => event "trailers" [("fields", ofFields fields), left]
  | .ends persists => event "ends" [("persists", .bool persists), left]
  | .failed why => event "failed" [("why", named why), ("status", ofNat why.status), left]

def answerOf (own : Http1.Parser) (pieces : List Http1.Told) : Json × Option Http :=
  let at_ := match own.place with
    | .before => "before"
    | .answer .. => "answer"
    | .last => "last"
    | .another => "another"
    | .failed _ => "failed"
    | _ => "message"
  (.obj [("events", .arr (pieces.map eventOfPiece)), ("at", .str at_)], some (.messages own))

def askMessages (r : Json) (own : Http1.Parser) (ask : String) : Except String (Json × Option Http) := do
  match ask with
  | "feed" =>
    let (own, pieces, _) := own.read (← r.get "bytes" Json.hex?).toList
    return answerOf own pieces
  | "answer" => return answerOf (own.answer { content := ← flag r "content" true, another := ← flag r "another" }) []
  | "closes" => return answerOf own.closes []
  | "again" => return answerOf own.again []
  | "finish" =>
    let (own, piece) := own.finish
    return answerOf own (piece.toList.map ({ piece := ·, after := own, left := [] }))
  | other => throw s!"messages have no `{other}`"

/-! ## HTTP/2 -/

def choices (r : Json) : Except String Http2.Choices := do
  let own : Http2.Choices := {}
  let r ← r.getD "choices" some (.obj [])
  r.only ["isStrict", "checksPadding", "takesPushes", "mostReserved", "leastRoom", "mostIdle", "mostBlock", "endsForStreams",
    "detectsLate", "longestValue", "mostFields"]
  return { own with
    hpack := { own.hpack with string := ← r.getD "longestValue" Json.nat? own.hpack.string }
    isStrict := ← flag r "isStrict" own.isStrict, checksPadding := ← flag r "checksPadding" own.checksPadding
    takesPushes := ← flag r "takesPushes" own.takesPushes, mostReserved := ← r.getD "mostReserved" Json.nat? own.mostReserved
    leastRoom := ← r.getD "leastRoom" Json.nat? own.leastRoom, mostIdle := ← r.getD "mostIdle" Json.nat? own.mostIdle
    mostBlock := ← r.getD "mostBlock" Json.nat? own.mostBlock, endsForStreams := ← flag r "endsForStreams" own.endsForStreams
    detectsLate := ← flag r "detectsLate" own.detectsLate, mostFields := ← nat? r "mostFields" }

/-- What a client does with frames where the texts say nothing. -/
def leeway2 (r : Json) : Except String Http2.Leeway := do
  let r ← r.getD "leeway" some (.obj [])
  r.only ["dropsBehindEnd", "checksEveryScheme", "endsForOrder", "endsForWindows", "endsForSizes", "endsForNoPadding",
    "endsForLength", "endsForPongs", "endsWithPeer", "checksLast", "keepsCodes", "checksLengths", "mostContinuations",
    "mostSettings", "mostFields", "dropsCutOrigins", "endsForNoValue"]
  return {
    dropsBehindEnd := ← flag r "dropsBehindEnd", checksEveryScheme := ← flag r "checksEveryScheme"
    endsForOrder := ← flag r "endsForOrder", endsForWindows := ← flag r "endsForWindows", endsForSizes := ← flag r "endsForSizes"
    endsForNoPadding := ← flag r "endsForNoPadding", endsForLength := ← flag r "endsForLength"
    endsForPongs := ← flag r "endsForPongs", endsWithPeer := ← flag r "endsWithPeer", checksLast := ← flag r "checksLast"
    keepsCodes := ← flag r "keepsCodes", checksLengths := ← flag r "checksLengths"
    mostContinuations := ← nat? r "mostContinuations", mostSettings := ← nat? r "mostSettings"
    dropsCutOrigins := ← flag r "dropsCutOrigins", endsForNoValue := ← flag r "endsForNoValue"
    mostFields := ← nat? r "mostFields" }

def settings (r : Json) : Except String (List Http2.Setting) :=
  r.getD "settings" (fun own => own.arr?.bind (·.mapM fun
    | .arr [.num (.ofNat identifier), .num (.ofNat value)] => some { identifier, value }
    | _ => none)) []

def headOf2 (own : Http2.Head) : Json :=
  .obj [("method", .ofBytes own.method), ("scheme", ofOption .ofBytes own.scheme),
    ("authority", ofOption .ofBytes own.authority),
    ("path", ofOption .ofBytes own.path), ("protocol", ofOption .ofBytes own.protocol), ("fields", ofFields own.headers)]

def tunnelOf : Http2.Tunnel → Json
  | .host authority => .obj [("host", .ofBytes authority)]
  | .service protocol => .obj [("service", .ofBytes protocol)]

def eventOf2 : Http2.Event → Json
  | .part id (.request head) => event "request" [("stream", ofNat id), ("request", headOf2 head),
      ("tunnel", ofOption tunnelOf head.tunnel?), ("site", ofOption .ofBytes head.site)]
  | .part id (.interim status headers) => event "interim" [("stream", ofNat id), ("status", ofNat status),
      ("fields", ofFields headers)]
  | .part id (.final status headers) => event "response" [("stream", ofNat id), ("status", ofNat status),
      ("fields", ofFields headers)]
  | .part id (.content bytes) => event "data" [("stream", ofNat id), ("bytes", .ofHex bytes)]
  | .part id (.trailers fields) => event "trailers" [("stream", ofNat id), ("fields", ofFields fields)]
  | .done id => event "done" [("stream", ofNat id)]
  | .reset id code canRetry => event "reset" [("stream", ofNat id), ("code", ofNat code), ("canRetry", .bool canRetry)]
  | .promised id on request => event "promised" [("stream", ofNat id), ("on", ofNat on), ("request", headOf2 request)]
  | .failed code => event "failed" [("code", ofNat code)]
  | .leaving code last debug => event "leaving" ([("code", ofNat code), ("last", ofNat last)] ++
      if debug.size = 0 then [] else [("bytes", .ofHex debug)])
  | .prioritized id priority => event "prioritized" [("stream", ofNat id), ("priority", .ofBytes priority.write)]
  | .pong data => event "pong" [("bytes", .ofHex data)]
  | .ping data => event "ping" [("bytes", .ofHex data)]
  | .sensitive id names => event "sensitive" [("stream", ofNat id), ("names", .arr (names.map .ofBytes))]
  | .room => event "room"
  | .settings => event "settings"
  | .acknowledged => event "acknowledged"
  | .unread id size => event "unread" [("stream", ofOption ofNat id), ("size", ofNat size)]
  | .extension (.alternatives about value) =>
    let (id, origin) : Option Nat × Option Origin := match about with
      | .stream id => (some id, none)
      | .origin own => (none, some own)
    event "alternatives" [("stream", ofOption ofNat id), ("origin", ofOption (.ofBytes ·.ascii) origin), ("value", .ofBytes value)]
  | .extension (.origins all) => event "origins" [("origins", .arr (all.map (.ofBytes ·.ascii)))]

/-- What goes out behind a step, what whoever asked gets to know, and what the connection is at. -/
def said2 (own : Http2.Connection) (frames : List Http2.Frame) (events : List Http2.Event) (first : Bytes)
    (more : List (String × Json)) : Json :=
  let out := first ++ (Http2.writeFrames frames).getD .empty
  -- What a stream is at, by its number.
  let streams := own.streams.map fun one => Json.arr [ofNat one.id, named one.state, ofNat (own.room one.id)]
  said out (events.map eventOf2) ([("isClosed", .bool own.isClosed), ("isDone", .bool own.isDone), ("next", ofNat own.next),
    ("streams", .arr streams)] ++ more)

def answer2 (stack : Http2.Stack) (rest : Bytes) (frames : List Http2.Frame) (events : List Http2.Event)
    (first : Bytes := .empty) (more : List (String × Json) := []) : Json × Option Http :=
  (said2 stack.own frames events first more, some (.two stack rest))

def priority? (r : Json) : Except String (Option (Bool × Nat × Nat)) :=
  r.getD "priority" (fun
    | .arr [.bool isExclusive, .num (.ofNat on), .num (.ofNat weight)] => some (some (isExclusive, on, weight))
    | _ => none) none

/-- How the fields of a block are written: by the encoder that is asked for. -/
def picked (r : Json) (own : Http2.Connection) (fields : Fields) : Except String (List Hpack.Representation) := do
  return own.pick (← encoder r) fields

/-- The frames of a head, with the `padding` that it is to have. -/
def padded (r : Json) (own : Http2.Connection) (frames : List Http2.Frame) : Except String (Option (List Http2.Frame)) := do
  return match ← nat? r "padding" with
    | none => some frames
    | some padding => Http2.padHead own.peer.maxFrameSize padding frames

/-- And what a step gives with them. -/
def padsHead {own : Type} (r : Json) (before : Http2.Connection) (step : Option (own × List Http2.Frame)) :
    Except String (Option (own × List Http2.Frame)) := do
  match step with
  | none => return none
  | some (after, frames) => return (← padded r before frames).map fun frames => (after, frames)

def request2 (r : Json) (stack : Http2.Stack) (rest : Bytes) : Except String (Json × Option Http) := do
  let own := stack.own
  let method ← bytes r "method"
  let uri ← uri r "uri"
  let headers ← fields r
  let isProxied ← flag r "isProxied"
  let head ← if ← flag r "isWebSocket" then pure (Http2.webSocketThrough isProxied uri headers)
    else pure (Http2.Head.of method uri (← flag r "isServer") headers (← bytes? r "protocol"))
  let hasContent ← flag r "hasContent"
  match head with
  | none => return (refused "noTarget", some (.two stack rest))
  | some head =>
    let known ← knowledge r
    if !head.isValid known then return (refused "isRefused", some (.two stack rest))
    if !own.canOpen head then return (refused "notNow", some (.two stack rest))
    let picked ← picked r own (Http2.splitCookies head.fields)
    match own.request head hasContent picked (priority := ← priority? r) (known := known) with
    | none => return (refused "isRefused", some (.two stack rest))
    | some (after, id, frames) =>
      let some frames ← padded r own frames | return (refused "notNow", some (.two stack rest))
      let more := [("stream", ofNat id), ("mayBeEarly", .bool (Http2.mayBeEarly head hasContent)),
        ("promised", ofOption ofNat (own.promisedFor? head))]
      return answer2 { stack with own := after } rest frames [] (more := more)

/-- What a program says itself when it ends a connection: the code, more for who looks for a fault, and the last stream that it takes. -/
def ending (r : Json) : Except String (Nat × Bytes × Option Nat) := do
  return ((← nat? r "code").getD 0, ← r.getD "bytes" Json.hex? .empty, ← nat? r "last")

/-- What a server may answer for: any address, or only those whose authority is one of `hosts`. -/
def authority (r : Json) : Except String (Http2.Head → Bool) := do
  match r.field? "hosts" with
  | none => return fun _ => true
  | some _ =>
    let hosts ← strings r "hosts"
    return fun head => head.authority.any fun own => hosts.any (·.toUTF8 == own)

def ask2 (r : Json) (stack : Http2.Stack) (rest : Bytes) (ask : String) : Except String (Json × Option Http) := do
  let own := stack.own
  let id := r.getD "stream" Json.nat? 0
  let sent (after : Option (Http2.Connection × List Http2.Frame)) : Json × Option Http := match after with
    | some (after, frames) => answer2 { stack with own := after } rest frames []
    | none => (refused "notNow", some (.two stack rest))
  let outcome : Http2.Outcome → Json × Option Http := fun (after, frames, events) =>
    answer2 { stack with own := after } rest frames events
  match ask with
  | "request" => request2 r stack rest
  | "receive" =>
    let ((after, frames, events), rest) := stack.received (← authority r) (rest ++ (← r.get "bytes" Json.hex?))
    return answer2 after rest frames events
  | "data" =>
    return sent (own.sendData (← id) ((← bytes? r "content").getD .empty) (← flag r "isEnd") (← nat? r "padding"))
  | "trailers" =>
    let known ← knowledge r
    let fields ← fields r
    let written := ((own.stream? (← id)).bind fun stream => Http2.trailers? known stream.said fields).getD []
    return sent (← padsHead r own (own.sendTrailers (← id) known fields (← picked r own written)))
  | "skip" => return sent ((own.skipTo (← nat r "stream")).map fun after => (after, []))
  | "room" => return sent (own.giveRoom (← nat? r "stream") (← nat r "size"))
  | "cancel" =>
    let code ← nat? r "code"
    return sent (some (code.elim (own.cancel (← id)) (own.abort (← id))))
  | "closeTunnel" => return sent (own.closeTunnel (← id))
  | "breakTunnel" => return sent (some (own.breakTunnel (← id) (← flag r "isWebSocket")))
  | "prioritize" =>
    let value ← bytes r "value"
    return sent (do return (own, ← own.prioritize (← id.toOption) (← Priority.parse [value])))
  | "ping" => match own.ping (← r.get "bytes" Json.hex?) with
    | some frame => return answer2 stack.pinged rest [frame] []
    | none => return sent none
  | "settings" => return sent (own.changeSettings (← settings r))
  | "leave" =>
    let isSaid := ["code", "bytes", "last"].any fun name => (r.field? name).isSome
    return sent (← if isSaid then do let (code, debug, last) ← ending r; pure (own.tellEnd code debug last) else pure (some own.leave))
  | "calm" => return sent (some (own.calm (← nat r "size"), []))
  | "timeout" => return outcome own.settingsTimeout
  | "end" => let (after, events) := own.ended; return answer2 { stack with own := after } .empty [] events
  | other => throw s!"HTTP/2 has no `{other}`"

/-- What a server of HTTP/2 does where the texts leave it open. -/
def serving2 (r : Json) : Except String Http2.Serving := do
  let own : Http2.Serving := {}
  let r ← r.getD "serving" some (.obj [])
  r.only ["answersFaults", "letsRetry", "endsForPriorities"]
  return {
    answersFaults := ← flag r "answersFaults" own.answersFaults, letsRetry := ← flag r "letsRetry" own.letsRetry
    endsForPriorities := ← flag r "endsForPriorities" own.endsForPriorities }

/-- What a server of HTTP/2 does. What both ends do has the same names. -/
def askServer (r : Json) (server : Http2.Server) (rest : Bytes) (ask : String) : Except String (Json × Option Http) := do
  let id := r.getD "stream" Json.nat? 0
  let answer (after : Http2.Server) (rest : Bytes) (frames : List Http2.Frame) (events : List Http2.Event := [])
      (more : List (String × Json) := []) : Json × Option Http :=
    (said2 after.own frames events .empty more, some (.server after rest))
  let sent (after : Option (Http2.Server × List Http2.Frame)) (more : List (String × Json) := []) : Json × Option Http := match after with
    | some (after, frames) => answer after rest frames [] more
    | none => (refused "notNow", some (.server server rest))
  match ask with
  | "receive" =>
    let ((after, frames, events), rest) := server.received (rest ++ (← r.get "bytes" Json.hex?))
    let priorities := events.filterMap fun
      | .part id (.request head) => some (.arr [ofNat id, .ofBytes (after.priorityOf id head).write])
      | _ => none
    return answer after rest frames events [("priorities", .arr priorities)]
  | "respond" =>
    let status ← nat r "status"
    let headers ← fields r
    let known ← knowledge r
    let method := ((server.own.stream? (← id)).map (·.inbound.method)).getD .empty
    let written := (Http2.responseFields? known method status headers).getD []
    return sent (← padsHead r server.own (server.respond (← id) status headers (← flag r "isEnd") (← picked r server.own written) known))
  | "skip" => return sent ((server.skipTo (← nat r "stream")).map fun after => (after, []))
  | "data" => return sent (server.sendData (← id) ((← bytes? r "content").getD .empty) (← flag r "isEnd") (← nat? r "padding"))
  | "trailers" =>
    let known ← knowledge r
    let fields ← fields r
    let written := ((server.own.stream? (← id)).bind fun stream => Http2.trailers? known stream.said fields).getD []
    return sent (← padsHead r server.own (server.sendTrailers (← id) known fields (← picked r server.own written)))
  | "promise" =>
    let known ← knowledge r
    let request := Http2.Head.of (← bytes r "method") (← uri r "uri") false (← fields r)
    let picked ← picked r server.own (request.elim [] fun request => Http2.splitCookies request.fields)
    let on ← nat r "on"
    let isAuthoritative ← authority r
    let made := request.bind fun request => server.promise isAuthoritative on request picked known
    return sent (← padsHead r server.own (made.map fun (after, _, frames) => (after, frames))) [("stream", ofOption ofNat (made.map (·.2.1)))]
  | "room" => return sent (server.giveRoom (← nat? r "stream") (← nat r "size"))
  | "cancel" => return sent (server.abort (← id) ((← nat? r "code").getD Http2.ErrorCode.CANCEL))
  | "closeTunnel" => return sent (server.closeTunnel (← id))
  | "breakTunnel" => return sent (server.breakTunnel (← id) (← flag r "isWebSocket"))
  | "ping" => match server.ping (← r.get "bytes" Json.hex?) with
    | some frame => return answer server rest [frame]
    | none => return sent none
  | "settings" => return sent (server.changeSettings (← settings r))
  | "alternatives" =>
    let value ← bytes r "value"
    let about : Option Http2.About ← match ← bytes? r "origin" with
      | some own => pure ((Origin.parse? own).map .origin)
      | none => pure (some (.stream (← id)))
    return sent ((about.bind fun about => server.tellAlternatives about value).map fun frame => (server, [frame]))
  | "origins" =>
    let all := (← strings r "origins").mapM fun own => Origin.parse? own.toUTF8
    return sent ((all.bind server.tellOrigins).map fun frames => (server, frames))
  | "announce" => return sent server.announceEnd
  | "leave" =>
    let isSaid := ["code", "bytes", "last"].any fun name => (r.field? name).isSome
    return sent (← if isSaid then do let (code, debug, last) ← ending r; pure (server.tellEnd code debug last) else pure (some server.leave))
  | "calm" => return sent (some (server.calm (← nat r "size"), []))
  | "timeout" => let (after, frames, events) := server.settingsTimeout; return answer after rest frames events
  | "end" => let (after, events) := server.ended; return answer after .empty [] events
  | other => throw s!"a server of HTTP/2 has no `{other}`"

/-! ## Both -/

/-- The answer to a request, and the connection behind it. `none` when it is for no connection. -/
def askHttp (own : Option Http) (r : Json) : Except String (Option (Json × Option Http)) := do
  match ← r.get "ask" Json.str?, own with
  | "http1", _ =>
    let version : Option Version ← r.getD "server" (fun
      | .arr [.num (.ofNat major), .num (.ofNat minor)] => some (some { major, minor })
      | _ => none) none
    let own : Http1.Connection := {
      honorsKeepAlive := ← flag r "honorsKeepAlive" true, isAfterLoss := ← flag r "isAfterLoss", server := { version } }
    let begun ← match ← r.getD "profile" Json.str? "" with
      | "" => pure { own with reader := ← reader r, departs := { toLeeway := ← leeway r } }
      | "node" => pure { own with reader := Node.reader, departs := Node.departures }
      | other => throw s!"no profile `{other}`"
    return some (answer1 begun (← flag r "pipelines") .empty [])
  | "messages", _ =>
    let own : Http1.Parser := { isServer := ← flag r "isServer", honorsKeepAlive := ← flag r "honorsKeepAlive" true }
    let begun ← match ← r.getD "profile" Json.str? "" with
      | "" => pure { own with reader := ← reader r, departs := { toLeeway := ← leeway r }, served := { toServing := ← serving r } }
      | "node" => pure { own with reader := Node.reader, departs := Node.departures, served := Node.served }
      | other => throw s!"no profile `{other}`"
    return some (answerOf begun [])
  | "http2", _ =>
    let (choices, departs) ← match ← r.getD "profile" Json.str? "" with
      | "" => pure (← choices r, ({ toLeeway := ← leeway2 r } : Http2.Departures))
      | "node" => pure (Node.choices, Node.departures2)
      | other => throw s!"no profile `{other}`"
    if ← flag r "isServer" then
      -- What a stack does otherwise is known of clients alone.
      if (r.field? "leeway").isSome || (r.field? "profile").isSome then throw "a server of HTTP/2 has no `leeway` and no `profile`"
      let settings ← if (r.field? "settings").isNone then pure Http2.Server.settings else settings r
      match Http2.Server.start choices settings (← serving2 r) with
      | some (server, first) => return some (said2 server.own [] [] first [], some (.server server .empty))
      | none => return some (refused "noSettings", none)
    let settings ← if (r.field? "settings").isNone then pure choices.settings else settings r
    match Http2.Connection.start choices settings with
    | some (own, first) => return some (answer2 { own, departs } .empty [] [] first)
    | none => return some (refused "noSettings", none)
  | ask, some (.one own pipelines) => some <$> ask1 r own pipelines ask
  | ask, some (.two stack rest) => some <$> ask2 r stack rest ask
  | ask, some (.server server rest) => some <$> askServer r server rest ask
  | ask, some (.messages own) => some <$> askMessages r own ask
  | _, none => return none

end Net.Run
