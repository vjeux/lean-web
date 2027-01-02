import Net.Http.Cache
import Net.Http.Hpack
import Net.Http.Priority
import Net.Http.Structured
import Net.Run.Read

/-!
# One value in, and one out

What the texts of HTTP say of a value by itself: how it is read, what it means, and how it is written again. `ask` is one of
these; `value` has its bytes unless something else is said, and an answer of `null` says that it is none.

- `structured` reads a field of RFC 9651 with its `kind` (`list`, `dictionary` or `item`) from `lines`, and writes it again;
  `members` has names of members or places in the value whose values are wanted, and `type` is the one that an item has to have:
  `integer`, `decimal`, `string`, `token`, `bytes`, `boolean`, `date` or `display`. `structuredWrite` writes a `value` of a `kind`, said in the same way: a decimal is
  a number of thousandths, or of the parts `of` another number.
- `date` reads a date of RFC 9110, seen at `now`, and `isLenient` like a browser; `writeDate` writes one.
- `mediaType`, `accept` (with `types`, whose weights are wanted), `weights` (with `names`), `languages`, `coding` (which of
  `codings` is best), `challenges`, `credentials`, `entityTag` (with another one, `other`), `ranges` (of a content that has
  `length` bytes), `contentRange`, `directives`, `retryAfter`, `vary`, `priority`, `list` and `parameters` are fields.
- `uri` takes an address apart, `resolve` finds one from its `base`, `same` says whether two are the same.
- `method` and `status` say what these mean.
- `hpack` decodes `blocks` one after the other, with the `sizes` that the table may have in front of each, and `hpackEncode`
  writes the fields of `blocks` with `indexing` and `huffman`.
- `decode` takes the codings of `fields` away from `content`, and `split` gives the parts of a response with ranges.
-/

namespace Net.Run

open Protocol (Json)
open Net.Http

/-! ## Structured fields -/

/-- A number with three digits behind its point, as many as a decimal has (RFC 9651, 3.3.2). -/
def ofDecimal (own : Rat) : Json :=
  let n := (own * 1000).floor
  .obj [("decimal", .num n)]

open Structured in
def ofBare : Bare → Json
  | .integer n => .num n
  | .decimal own => ofDecimal own
  | .string own => .str own
  | .token own => .obj [("token", .str own)]
  | .bytes own => .obj [("bytes", .ofHex own)]
  | .boolean own => .bool own
  | .date n => .obj [("date", .num n)]
  | .display own => .obj [("display", .str own)]

open Structured in
def ofItem (own : Item) : Json :=
  .arr [ofBare own.bare, .arr (own.parameters.map fun (key, value) => .arr [.str key, ofBare value])]

open Structured in
def ofMember : Member → Json
  | .item own => ofItem own
  | .inner items parameters =>
    .arr [.arr (items.map ofItem), .arr (parameters.map fun (key, value) => .arr [.str key, ofBare value])]

open Structured in
def ofValue : Value → Json
  | .list own => .arr (own.map ofMember)
  | .dictionary own => .arr (own.map fun (key, member) => .arr [.str key, ofMember member])
  | .item own => ofItem own

open Structured in
def structured (r : Json) : Answer := do
  let kind ← oneOf [("list", Kind.list), ("dictionary", .dictionary), ("item", .item)] r "kind"
  let some lines := (← r.get "lines" Json.arr?).mapM Json.bytes? | throw "a line is bytes"
  let type ← r.getD "type" Json.str? ""
  -- A field that has only one type of items says so, and any other value is none.
  let isRight : Value → Bool
    | .item own => type.isEmpty || nameOf own.bare == type
    | _ => type.isEmpty
  match readAs kind (fun own => if isRight own then some own else none) lines with
  | none => return .null
  | some own =>
    let written := match write own with
      | some (some bytes) => .ofBytes bytes
      | some none => .str ""
      | none => .null
    let wanted ← r.getD "members" Json.arr? []
    let members : List Json := match own with
      | .dictionary all => wanted.map fun one => match one with
        | .str key => ofOption ofMember (all.get? key)
        | .num (.ofNat i) => ofOption (fun (key, member) => .arr [.str key, ofMember member]) (all.at? i)
        | _ => .null
      | _ => []
    return .obj ([("value", ofValue own), ("written", written)] ++ if wanted.isEmpty then [] else [("members", .arr members)])

open Structured in
/-- A value as `ofBare` says it. A decimal is this many thousandths, or this many parts `of` another number. -/
def toBare : Json → Option Bare
  | .num n => some (.integer n)
  | .str own => some (.string own)
  | .bool own => some (.boolean own)
  | own => do
    if let some n := own.field? "decimal" then
      return .decimal (mkRat (← n.int?) (← ((own.field? "of").getD (.num 1000)).nat?))
    if let some text := own.field? "token" then return .token (← text.str?)
    if let some digits := own.field? "bytes" then return .bytes (← digits.hex?)
    if let some n := own.field? "date" then return .date (← n.int?)
    .display <$> (← own.field? "display").str?

open Structured in
def toMap {α : Type} (one : Json → Option α) (own : Json) : Option (Map α) := do
  (← own.arr?).mapM fun | .arr [.str key, value] => do return (key, ← one value) | _ => none

open Structured in
def toItem : Json → Option Item
  | .arr [bare, parameters] => do return { bare := ← toBare bare, parameters := ← toMap toBare parameters }
  | _ => none

open Structured in
def toMember : Json → Option Member
  | .arr [.arr items, parameters] => do return .inner (← items.mapM toItem) (← toMap toBare parameters)
  | own => .item <$> toItem own

open Structured in
def toValue (kind : Kind) (own : Json) : Option Value :=
  match kind with
  | .list => do return .list (← (← own.arr?).mapM toMember)
  | .dictionary => .dictionary <$> toMap toMember own
  | .item => .item <$> toItem own

def structuredWrite (r : Json) : Answer := do
  let kind ← oneOf [("list", Structured.Kind.list), ("dictionary", .dictionary), ("item", .item)] r "kind"
  return match Structured.write (← r.get "value" (toValue kind)) with
    | some own => .ofBytes (own.getD .empty)
    | none => .null

/-! ## Fields with a grammar of their own -/

def mediaTypeOf (own : MediaType) : Json :=
  .obj [("type", .ofBytes own.type), ("subtype", .ofBytes own.subtype), ("parameters", ofParameters own.parameters),
    ("written", .ofBytes own.write), ("charset", ofOption .ofBytes (own.parameter? "charset"))]

def challengeOf (own : Challenge) : Json :=
  .obj [("scheme", .ofBytes own.scheme), ("token68", ofOption .ofBytes own.token68),
    ("parameters", ofParameters own.parameters),
    ("realm", ofOption .ofBytes own.realm?), ("written", .ofBytes (own.write ((String.fromUTF8? own.scheme).getD "")))]

def tagOf (own : EntityTag) : Json :=
  .obj [("isWeak", .bool own.isWeak), ("tag", .ofBytes own.opaque_), ("written", .ofBytes own.write)]

def tagsOf : Tags → Json
  | .any => .str "*"
  | .these all => .arr (all.map tagOf)

def contentRangeOf (own : ContentRange) : Json :=
  .obj ((match own with
    | .part first last length => [("first", ofNat first), ("last", ofNat last), ("length", ofOption ofNat length)]
    | .none length => [("length", ofNat length)]) ++ [("written", .ofBytes own.write)])

/-- A priority: that of a field, `lines`, or of a `purpose`; whether it comes before `other`; the frame of HTTP/3 that says it
for an `element`, a request stream below the `limit` or a push that was `promised`; and what is wrong with such a frame that
comes in. -/
def priority (r : Json) : Answer := do
  let some lines := (← r.getD "lines" Json.arr? []).mapM Json.bytes? | throw "a line is bytes"
  let own ← match r.field? "purpose" with
    | none => pure (Priority.parse lines)
    | some _ =>
      let purpose ← oneOf [("document", Purpose.document), ("background", .background),
        ("other", .other ((Priority.parse lines).getD {}))] r "purpose"
      pure (some purpose.priority)
  let some other := (← r.getD "other" Json.arr? []).mapM Json.bytes? | throw "a line is bytes"
  let element ← nat? r "element"
  let promised ← r.getD "promised" (fun own => own.arr?.bind (·.mapM Json.nat?)) []
  let limit ← r.getD "limit" Json.nat? 0
  let isPush ← flag r "isPush"
  let frame := own.bind fun own => element.bind fun id =>
    Http3.priorityUpdate? limit (promised.contains ·) own (if isPush then .push id else .request id)
  let value := (lines.head?).getD .empty
  return .obj [("value", ofOption (fun own => .obj [("urgency", ofNat own.urgency), ("comesInParts", .bool own.isIncremental),
      ("written", .ofBytes own.write)]) own),
    ("isBefore", ofOption .bool (do return (← own).isBefore (← Priority.parse other))),
    ("frame", ofOption .ofHex (frame.bind fun frame => (Http3.Frame.codec.write frame).toOption)),
    ("failures", .arr [ofOption named (Http2.priorityFailure? value),
      ofOption ofNat (Http3.priorityFailure? (← flag r "isClient" true) (← flag r "isOnControl" true) value)])]

/-- What a field says, by its name in `ask`. -/
def readings : List (String × (Json → Answer)) := [
  ("structured", structured),
  ("structuredWrite", structuredWrite),
  ("date", fun r => do
    return ofOption .num (readDate (← time r "now") (← bytes r "value") (← flag r "isLenient"))),
  ("writeDate", fun r => return .ofBytes (writeDate (← time r "value"))),
  ("mediaType", fun r => do
    let own := MediaType.parse (← bytes r "value")
    let other := (← bytes? r "other").bind MediaType.parse
    return .obj [("value", ofOption mediaTypeOf own),
      ("isSame", ofOption .bool (do return (← own).isSame (← other)))]),
  ("accept", fun r => do
    let ranges := accepted (← bytes r "value")
    let types ← strings r "types"
    let one (own : MediaRange) : Json := .obj [("written", .ofBytes own.write), ("weight", ofNat own.weight),
      ("precision", ofNat own.precision)]
    let weights := types.map fun type => ofOption (ofNat ∘ weightOfType ranges) (MediaType.parse type.toUTF8)
    let listed := types.filterMap fun type => (MediaType.parse type.toUTF8).map fun own => (Uri.parse type.toUTF8, own)
    return .obj [("ranges", .arr (ranges.map one)), ("weights", .arr weights),
      ("best", ofOption ofUri (selected ranges listed))]),
  ("weights", fun r => do
    let value ← bytes r "value"
    let all := preferences value
    return .obj [("all", .arr (all.map fun (name, weight) => .arr [.ofBytes name, .str (writeWeight weight)])),
      ("weights", .arr ((← strings r "names").map fun name => ofNat (weightOfName all name.toUTF8))),
      ("isAccepted", .arr ((← strings r "names").map fun name =>
        .bool (acceptsCoding (some value) (if name.isEmpty then none else some name.toUTF8))))]),
  ("languages", fun r => do
    let all ← r.get "languages" fun own => own.arr?.bind (·.mapM fun one => match one with
      | .arr [name, .num (.ofNat weight)] => name.bytes?.map (·, weight)
      | _ => none)
    return .obj [("field", ofOption .ofBytes (acceptLanguage all)),
      ("subtags", .arr (all.map fun (tag, _) => .arr ((subtags tag).map .ofBytes)))]),
  ("coding", fun r => do
    return ofOption .ofBytes (bestCoding (← bytes r "value") ((← strings r "codings").map String.toUTF8))),
  ("challenges", fun r => do
    let all := challenges (← fields r) (← r.getD "name" Json.str? "WWW-Authenticate")
    return .obj [("all", .arr (all.map challengeOf)), ("chosen", ofOption challengeOf (chosen (← strings r "known") all))]),
  ("credentials", fun r => do
    let isProxy ← flag r "isProxy"
    let before := (challenges (← fields r "before")).head?
    let now := (challenges (← fields r)).head?
    return .obj [("fields", ofFields (withCredentials (← fields r "own") (← bytes r "value") isProxy)),
      ("asksAgain", ofOption .bool (now.map (asksAgain before))),
      ("info", ofParameters (authenticationInfo (← fields r) (← fields r "trailers") isProxy (← flag r "allowsTrailers")))]),
  ("entityTag", fun r => do
    let own := EntityTag.parse (← bytes r "value")
    let other := (← bytes? r "other").bind EntityTag.parse
    let both (is : EntityTag → EntityTag → Bool) : Json := ofOption .bool (do return is (← own) (← other))
    return .obj [("value", ofOption tagOf own), ("isStrongMatch", both (·.isStrongMatch ·)),
      ("isWeakMatch", both (·.isWeakMatch ·))]),
  ("entityTags", fun r => return ofOption tagsOf (Tags.parse (← bytes r "value"))),
  ("ranges", fun r => do
    let length ← nat r "length"
    let method := (← bytes? r "method").getD "GET".toUTF8
    return ofOption (fun own => .obj [("written", .ofBytes own.write), ("isGood", .bool (own.isGood method)),
      ("satisfied", .arr ((own.satisfied length).map fun (first, last) => .arr [ofNat first, ofNat last]))])
      (Ranges.parse (← bytes r "value"))),
  ("contentRange", fun r => return ofOption contentRangeOf (ContentRange.parse (← bytes r "value"))),
  ("directives", fun r => do
    let name ← r.getD "name" Json.str? "Cache-Control"
    let own ← fields r
    let (policy, isTargeted) := policyOf (← strings r "targets") own
    let shown (all : List Directive) : Json := .arr (all.map fun (name, value) => .arr [.ofBytes name, ofOption .ofBytes value])
    return .obj [("all", shown (directives own name)), ("policy", shown policy), ("isTargeted", .bool isTargeted),
      ("seconds", .arr ((← strings r "names").map fun name => ofOption ofNat (secondsOf policy name).value?)),
      ("names", .arr ((← strings r "names").map fun name => ofOption (.arr ∘ List.map .ofBytes) (namesOf policy name)))]),
  ("writtenDirective", fun r => do
    return .ofBytes (writeDirective (← r.get "name" Json.str?) (← bytes? r "value") (← flag r "isList"))),
  ("retryAfter", fun r => return ofOption .num (retryAfter (← time r "now") (← fields r))),
  ("vary", fun r => return match Vary.of (← fields r) with
    | .everything => .str "*"
    | .fields names => .arr (names.map .ofBytes)),
  ("priority", priority),
  ("about", fun r => do
    let own ← fields r
    return .obj [("acceptsRanges", ofOption .bool (acceptsRanges own)),
      ("languages", .arr ((contentLanguages own).map .ofBytes)),
      ("cookies", .arr (own.cookies.map .ofBytes)), ("type", ofOption mediaTypeOf (contentType own)),
      ("value", ofOption .ofBytes (own.value? (← r.getD "name" Json.str? "")))]),
  ("list", fun r => return .arr ((members (← bytes r "value")).map .ofBytes)),
  ("parameters", fun r =>
    let shown := fun (own, all) => Json.obj [("value", .ofBytes own), ("parameters", ofParameters all)]
    return shown (withParameters (← bytes r "value"))),
  ("quoted", fun r => do
    let own ← bytes r "value"
    return .obj [("quoted", .ofBytes (quoted own)), ("written", .ofBytes (written own)),
      ("unquoted", .ofBytes (unquoted own))]),
  ("fieldLine", fun r => do
    let name ← bytes r "name"
    let value ← bytes r "value"
    return .obj [("isToken", .bool (isToken name)), ("isValue", .bool (isValue value)),
      ("received", ofOption .ofBytes (receivedValue (← flag r "rejects") value))])]

/-! ## Addresses, methods and codes -/

def originOf (own : Origin) : Json := .ofBytes own.write

/-- What an address, a method or a status is. -/
def meanings : List (String × (Json → Answer)) := [
  ("uri", fun r => do
    let own ← uri r "value"
    let authority := own.authority.map Authority.parse
    return .obj [("scheme", ofOption .ofBytes own.scheme), ("authority", ofOption .ofBytes own.authority),
      ("userinfo", ofOption .ofBytes (authority.bind (·.userinfo))), ("host", ofOption .ofBytes (authority.map (·.host))),
      ("port", ofOption .ofBytes (authority.bind (·.port))), ("path", .ofBytes own.path),
        ("query", ofOption .ofBytes own.query),
      ("fragment", ofOption .ofBytes own.fragment), ("written", ofUri own),
        ("normal", ofUri (own.normal (← flag r "isOptions"))),
      ("origin", ofOption originOf own.origin?), ("isAccepted", .bool (own.isAccepted (← flag r "isTrusted"))),
      ("hostField", .ofBytes (hostOf own)), ("withoutUserinfo", ofOption .ofBytes (own.authority.map withoutUserinfo)),
      ("referer", .ofBytes (referer own))]),
  ("resolve", fun r => do
    let (base, reference) := (← uri r "base", ← uri r "value")
    return .obj [("uri", ofUri (base.resolve reference)), ("target", ofUri (targetOf base reference)),
      ("redirected", ofUri (redirected base (← bytes r "value")))]),
  ("same", fun r => return .bool ((← uri r "value").isSame (← uri r "other"))),
  ("target", fun r => do
    let own := targetFor (← bytes r "method") (← uri r "value") (← flag r "isProxied") (← flag r "isServer")
    return ofOption (fun own => .ofBytes own.write) own),
  ("method", fun r => do
    let own ← bytes r "value"
    return .obj [("isSafe", .bool (isSafe own)), ("isIdempotent", .bool (isIdempotent own)),
      ("isCacheable", .bool (isCacheableMethod own)), ("anticipatesContent", .bool (Http1.anticipatesContent own)),
      ("maxForwards", ofFields (maxForwards own (← r.getD "forwards" Json.nat? 0))),
      ("mayHaveContent", .bool (mayHaveContent own (← fields r) (← flag r "isWanted"))),
      ("canRetry", .bool (Http1.canRetry own (← flag r "neverApplied") (← flag r "isRetry")))]),
  ("status", fun r => do
    let own ← nat r "value"
    let method := (← bytes? r "method").getD "GET".toUTF8
    return .obj [("class", named (Class.of own)), ("understood", ofNat (understood definedCodes own)),
      ("isInterim", .bool (isInterim own)), ("hasContent", .bool (hasContent method own)),
        ("isTunnel", .bool (isTunnel method own)),
      ("isPermanent", .bool (isPermanent own)), ("isHeuristicallyCacheable", .bool (heuristicallyCacheable.contains own)),
      ("interim", named (Interim.of (← flag r "isWaiting") ((← strings r "protocols").map String.toUTF8) own (← fields r)))])]

/-! ## Compression of fields, and content -/

/-- One line of the library's tables for each block: what it says, or what is wrong. -/
def hpack (r : Json) : Answer := do
  let some blocks := (← r.get "blocks" Json.arr?).mapM Json.hex? | throw "a block is in hexadecimal digits"
  let some sizes := (← r.getD "sizes" Json.arr? []).mapM Json.nat? | throw "a size is a number"
  let limits : Hpack.Limits := {
    number := (← nat? r "mostNumber").getD (2 ^ 32 - 1), string := (← nat? r "mostString").getD (2 ^ 32 - 1) }
  let (_, _, out) := (blocks.zipIdx).foldl (fun (table, isWrong, out) (block, i) =>
    if isWrong then (table, isWrong, out)
    else
      let limit := (sizes[min i (sizes.length - 1)]?).getD 4096
      match Hpack.decode limits limit table block with
      | .error why => (table, true, out ++ [Json.obj [("wrong", named why)]])
      | .ok (table, fields) => (table, false, out ++ [.obj [("fields", ofFields fields), ("size", ofNat table.size)]]))
    (({ maximum := (sizes[0]?).getD 4096 } : Hpack.Table), false, [])
  return .arr out

def indexings : List (String × Hpack.Indexing) := [("incremental", .incremental), ("without", .without), ("never", .never)]

/-- How fields are written: what a literal does to the table (`indexing`), whether strings are in HPACK's code (`huffman`), and the names of the
fields that are kept out of the tables (`sensitive`), which are those of an encoder that chooses nothing when nobody names any. -/
def encoder (r : Json) : Except String Hpack.Encoder := do
  let own : Hpack.Encoder := {}
  let indexing ← match r.field? "indexing" with
    | none => pure own.indexing
    | some _ => oneOf indexings r "indexing"
  let sensitive ← if (r.field? "sensitive").isNone then pure own.sensitive
    else pure ((← strings r "sensitive").map fun name => lower name.toUTF8)
  return { indexing, isHuffman := ← flag r "huffman" own.isHuffman, sensitive }

def hpackEncode (r : Json) : Answer := do
  let encoder ← encoder r
  let some blocks := (← r.get "blocks" Json.arr?).mapM (fun own =>
    (fields (.obj [("fields", own)])).toOption) | throw "no fields"
  let some sizes := (← r.getD "sizes" Json.arr? []).mapM Json.nat? | throw "a size is a number"
  let begun : Hpack.Table := { maximum := (sizes[0]?).getD 4096 }
  let (_, out) := blocks.foldl (fun (table, out) (fields : Fields) =>
    let all := encoder.pickAll table fields
    match Hpack.run table.maximum false table all with
    | .ok (next, _) => (next, out ++ [Json.ofHex (Hpack.encode all)])
    | .error why => (table, out ++ [named why])) (begun, [])
  return .arr out

def contents : List (String × (Json → Answer)) := [
  ("hpack", hpack),
  ("hpackEncode", hpackEncode),
  ("decode", fun r => do
    let limits : Compression.Limits := { output := ← nat? r "most" }
    let own := decodedContent limits (← fields r) (← r.get "content" Json.hex?)
    return .obj [("codings", .arr ((contentCodings (← fields r)).map .ofBytes)), ("content", ofOption .ofHex own)]),
  ("split", fun r => do
    let read (own : List UInt8) : Option (Fields × List UInt8) := match Http1.fields {} own with
      | .done fields rest => some (fields, rest)
      | _ => none
    let own := enclosed read (← response r)
    return ofOption (fun all => .arr (all.map fun (range, content) => .arr [contentRangeOf range, .ofBytes content])) own)]

end Net.Run
