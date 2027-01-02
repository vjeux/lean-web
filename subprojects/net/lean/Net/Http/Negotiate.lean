import Compression.Gzip
import Compression.Zlib
import Net.Http.Status

/-!
# What a client prefers, and what a message is

The preferences of a client with their weights (RFC 9110, 12), and the fields that say what a representation is: media types,
codings and languages (RFC 9110, 8).
-/

namespace Net.Http

open Net.Grammar

/-! ## Weights -/

/-- A weight in thousandths: "The weight is normalized to a real number in the range 0 through 1, where 0.001 is the least
preferred and 1 is the most preferred; a value of 0 means "not acceptable"" (RFC 9110, 12.4.2). -/
abbrev Weight := Nat

/-- The weight of some digits: `qvalue = ( "0" [ "." 0*3DIGIT ] ) / ( "1" [ "." 0*3("0") ] )` (RFC 9110, 12.4.2). -/
def weight? (own : Bytes) : Option Weight :=
  if !Http.qvalue.accepts own then none
  else match own.toList with
    | first :: rest =>
      let part := (rest.drop 1 ++ [0x30, 0x30, 0x30]).take 3
      some ((first.toNat - 0x30) * 1000 + part.foldl (fun n b => 10 * n + (b.toNat - 0x30)) 0)
    | [] => none

/-- A weight as a sender writes it: "A sender of qvalue MUST NOT generate more than three digits after the decimal point" (RFC
9110, 12.4.2). -/
def writeWeight (own : Weight) : String :=
  if 1000 ≤ own then "1" else if own = 0 then "0"
  else "0." ++ String.ofList ((digits 3 own).toList.reverse.dropWhile (· == '0')).reverse

/-- The weight among some parameters, and the others: ""q" (case-insensitive) […] If no "q" parameter is present, the default
weight is 1" (RFC 9110, 12.4.2), and "[r]ecipients SHOULD process any parameter named "q" as weight, regardless of parameter
ordering" (RFC 9110, 12.5.1). One that is no weight counts as 1. -/
def weighted (parameters : List Parameter) : Weight × List Parameter :=
  let isWeight (own : Parameter) := own.1 == "q".toUTF8
  (((parameters.find? isWeight).bind fun own => weight? own.2).getD 1000, parameters.filter fun own => !isWeight own)

/-! ## Media types -/

/-- A media type: "The type and subtype tokens are case-insensitive", so they are in lower case here, and the names of its
parameters too (RFC 9110, 8.3.1). -/
structure MediaType where
  type : Bytes
  subtype : Bytes
  parameters : List Parameter := []
deriving DecidableEq, Repr

/-- A media type from its text, when the grammar gives it: `media-type = type "/" subtype parameters` (RFC 9110, 8.3.1). [RFC 2046: 5.1.1/15, 17, 19] -/
def MediaType.parse (own : Bytes) : Option MediaType := do
  guard (Http.media_type.accepts own)
  let (name, parameters) := withParameters own
  let (type, rest) := name.toList.span (· != 0x2f)
  return { type := lower ⟨type.toArray⟩, subtype := lower ⟨(rest.drop 1).toArray⟩, parameters }

/-- How one is written. Values that are tokens have no quotation marks: of four that mean the same "the first is preferred for
consistency" (RFC 9110, 8.3.1). -/
def MediaType.write (own : MediaType) : Bytes :=
  own.type ++ "/".toUTF8 ++ own.subtype ++
    join .empty (own.parameters.map fun (name, value) => ";".toUTF8 ++ name ++ "=".toUTF8 ++ written value)

/-- The value of a parameter; the name of an encoding is compared without looking at case (RFC 9110, 8.3.2). -/
def MediaType.parameter? (own : MediaType) (name : String) : Option Bytes :=
  own.parameters.lookup name.toUTF8

/-- Whether two media types are the same: with the same parameters in any order, and the values of `charset` in any case (RFC
9110, 8.3.1; RFC 9110, 8.3.2). -/
def MediaType.isSame (a b : MediaType) : Bool :=
  let all (own : MediaType) := own.parameters.map fun (name, value) =>
    (name, if name == "charset".toUTF8 then lower value else value)
  a.type == b.type && a.subtype == b.subtype && (all a).all (all b).contains && (all b).all (all a).contains

/-- What a recipient takes the content for: "The "Content-Type" header field indicates the media type of the associated
representation" (RFC 9110, 8.3). "If a Content-Type header field is not present, the recipient MAY either assume a media type of
"application/octet-stream" ([RFC2046], Section 4.5.1) or examine the data to determine its type": `none` leaves that to whoever
asks, and so does a value that is no media type. -/
def contentType (headers : Fields) : Option MediaType :=
  (headers.value? "Content-Type").bind MediaType.parse

/-- A range of media types: "The asterisk "*" character is used to group media types into ranges, with "*/*" indicating all
media types and "type/*" indicating all subtypes of that type. The media-range can include media type parameters that are
applicable to that range" (RFC 9110, 12.5.1). -/
structure MediaRange where
  type : Option Bytes
  subtype : Option Bytes
  parameters : List Parameter := []
  weight : Weight := 1000
deriving DecidableEq, Repr

/-- The ranges of an `Accept` (RFC 9110, 12.5.1). -/
def accepted (value : Bytes) : List MediaRange :=
  (members value).filterMap fun own =>
    let (name, parameters) := withParameters own
    let (weight, parameters) := weighted parameters
    let (type, rest) := name.toList.span (· != 0x2f)
    let part (own : List UInt8) : Option Bytes := if own == [0x2a] then none else some (lower ⟨own.toArray⟩)
    if rest.isEmpty then none else some { type := part type, subtype := part (rest.drop 1), parameters, weight }

/-- Whether a range has a type in it. -/
def MediaRange.covers (range : MediaRange) (own : MediaType) : Bool :=
  range.type.all (· == own.type) && range.subtype.all (· == own.subtype) && range.parameters.all own.parameters.contains

/-- How much a range says: "Media ranges can be overridden by more specific media ranges or specific media types. If more than
one media range applies to a given type, the most specific reference has precedence", so `text/plain;format=flowed` goes before
`text/plain`, that before `text/*`, and all before `*/*` (RFC 9110, 12.5.1). -/
def MediaRange.precision (range : MediaRange) : Nat :=
  range.type.isSome.toNat + range.subtype.isSome.toNat + range.parameters.length

/-- The weight of a type: "The media type quality factor associated with a given type is determined by finding the media range
with the highest precedence that matches the type" (RFC 9110, 12.5.1). One that no range has is not acceptable (RFC 9110,
12.4.3). -/
def weightOfType (ranges : List MediaRange) (own : MediaType) : Weight :=
  let covering := ranges.filter (·.covers own)
  match covering with
  | [] => 0
  | first :: more => (more.foldl (fun best range => if best.precision < range.precision then range else best) first).weight

/-- One range as `Accept` has it, its weight behind its parameters: "Senders using weights SHOULD send "q" last (after all
media-range parameters)" (RFC 9110, 12.5.1). -/
def MediaRange.write (range : MediaRange) : Bytes :=
  let part (own : Option Bytes) := own.getD "*".toUTF8
  part range.type ++ "/".toUTF8 ++ part range.subtype ++
    join .empty (range.parameters.map fun (name, value) => ";".toUTF8 ++ name ++ "=".toUTF8 ++ written value) ++
    if range.weight = 1000 then .empty else (";q=" ++ writeWeight range.weight).toUTF8

/-! ## Names with weights: encodings, codings, languages -/

/-- The names of `Accept-Charset`, `Accept-Encoding` or `Accept-Language` with their weights: "Each codings value MAY be given
an associated quality value (weight) representing the preference for that encoding" (RFC 9110, 12.5.3), and so for the others
(RFC 9110, 12.5.2 and 12.5.4). All are in lower case. -/
def preferences (value : Bytes) : List (Bytes × Weight) :=
  (members value).map fun own =>
    let (name, parameters) := withParameters own
    (lower name, (weighted parameters).1)

/-- The weight of a name: its own, or that of `*`, which "matches every charset that is not mentioned elsewhere in the field"
(RFC 9110, 12.5.2), and codings in the same way (RFC 9110, 12.5.3). "If no wildcard is present, values that are not explicitly
mentioned in the field are considered unacceptable" (RFC 9110, 12.4.3). -/
def weightOfName (all : List (Bytes × Weight)) (name : Bytes) : Weight :=
  ((all.lookup (lower name)).or (all.lookup "*".toUTF8)).getD 0

/-- A content coding under its own name: "A recipient SHOULD consider "x-compress" to be equivalent to "compress"" (RFC 9110,
8.4.1.1), and so `x-gzip` (RFC 9110, 8.4.1.3). "All content codings are case-insensitive" (RFC 9110, 8.4.1). -/
def codingName (own : Bytes) : Bytes :=
  let own := lower own
  if own == "x-gzip".toUTF8 then "gzip".toUTF8 else if own == "x-compress".toUTF8 then "compress".toUTF8 else own

/-- Whether a client takes a coding, `none` for one that is not coded (RFC 9110, 12.5.3): "If no Accept-Encoding header field is
in the request, any content coding is considered acceptable"; "[i]f the representation has no content coding, then it is
acceptable by default unless specifically excluded by the Accept-Encoding header field stating either "identity;q=0" or "*;q=0"
without a more specific entry for "identity""; and a coding that is listed "is acceptable unless it is accompanied by a qvalue
of 0". An empty value "implies that the user agent does not want any content coding in response". -/
def acceptsCoding (value : Option Bytes) (coding : Option Bytes) : Bool :=
  match value, coding with
  | none, _ => true
  | some value, none =>
    let all := preferences value
    ((all.lookup "identity".toUTF8).or (all.lookup "*".toUTF8)).getD 1000 != 0
  | some value, some coding => weightOfName (preferences value) (codingName coding) != 0

/-- The best of some codings: "When selecting between multiple content codings that have the same purpose, the acceptable
content coding with the highest non-zero qvalue is preferred" (RFC 9110, 12.5.3). -/
def bestCoding (value : Bytes) (codings : List Bytes) : Option Bytes :=
  let all := (codings.map fun own => (own, weightOfName (preferences value) (codingName own))).filter (·.2 != 0)
  match all with
  | [] => none
  | first :: more => some (more.foldl (fun best own => if best.2 < own.2 then own else best) first).1

/-- The content codings of a message in the order in which they were applied: "the sender that applied the encodings MUST
generate a Content-Encoding header field that lists the content codings in the order in which they were applied" (RFC 9110,
8.4). They have to be undone from the last one on, to get the data of the media type: "representation-data := Content-Encoding(
Content-Type( data ) )" (RFC 9110, 8.1). "Note that the coding named "identity" is reserved for its special role in
Accept-Encoding and thus SHOULD NOT be included", so it says nothing here. -/
def contentCodings (headers : Fields) : List Bytes :=
  ((headers.members "Content-Encoding").map codingName).filter (· != "identity".toUTF8)

/-- What decodes a content coding: LZW as the program `compress` has it (RFC 9110, 8.4.1.1), the zlib format with DEFLATE in it
(RFC 9110, 8.4.1.2), or a file of gzip (RFC 9110, 8.4.1.3). The other ones have their own texts. -/
inductive ContentCoding where
  | compress | deflate | gzip
deriving DecidableEq, Repr

/-- The coding of a name, among those of RFC 9110. -/
def ContentCoding.of? (name : Bytes) : Option ContentCoding :=
  [("compress".toUTF8, ContentCoding.compress), ("deflate".toUTF8, .deflate), ("gzip".toUTF8, .gzip)].lookup (codingName name)

/-- The data of a coding, or none when it is not in its format or when nobody here can read it. "The "deflate" coding is a
"zlib" data format [RFC1950] containing a "deflate" compressed data stream [RFC1951]" (RFC 9110, 8.4.1.2), and "[t]he "gzip"
coding is an LZ77 coding with a 32-bit Cyclic Redundancy Check (CRC) that is commonly produced by the gzip file compression
program [RFC1952]" (RFC 9110, 8.4.1.3). `compress` has no text that says its bytes, and no browser reads it. -/
def ContentCoding.decode (own : ContentCoding) (limits : Compression.Limits) (bytes : Bytes) : Option Bytes :=
  let all {ε : Type} (decoded : Compression.Decoded ε) : Option Bytes := match decoded.ended with
    | .done => some decoded.output
    | _ => none
  match own with
  | .compress => none
  | .deflate => all (Compression.Zlib.decode bytes limits)
  | .gzip => all (Compression.Gzip.decodeFile bytes limits)

/-- The data of a message without its content codings, the last one undone first. -/
def decodedContent (limits : Compression.Limits) (headers : Fields) (content : Bytes) : Option Bytes :=
  (contentCodings headers).reverse.foldlM (fun bytes name => (ContentCoding.of? name).bind (·.decode limits bytes)) content

/-! ## Languages -/

/-- The languages that a content is for: "If no Content-Language is specified, the default is that the content is intended for
all language audiences" (RFC 9110, 8.5), which is an empty list. "Multiple languages MAY be listed for content that is intended
for multiple audiences", and for any media type. -/
def contentLanguages (headers : Fields) : List Bytes :=
  headers.members "Content-Language"

/-- The parts of a tag of a language: "A language tag is a sequence of one or more case-insensitive subtags, each separated by a
hyphen character" (RFC 9110, 8.5.1). -/
def subtags (tag : Bytes) : List Bytes :=
  go [] tag.toList
where
  go (now : List UInt8) : List UInt8 → List Bytes
    | [] => [lower ⟨now.reverse.toArray⟩]
    | b :: more => if b == 0x2d then lower ⟨now.reverse.toArray⟩ :: go [] more else go (b :: now) more

/-- What `Accept-Language` says of the languages of a user, the first ones preferred: a user's list without weights in the order
that they have (RFC 9110, 12.5.4). A user agent "that does not provide such control to the user MUST NOT send an Accept-Language
header field", so an empty list sends none. -/
def acceptLanguage (languages : List (Bytes × Weight)) : Option Bytes :=
  if languages.isEmpty then none
  else some (join commaSpace (languages.map fun (tag, weight) => tag ++ if weight = 1000 then .empty
    else (";q=" ++ writeWeight weight).toUTF8))

/-! ## What a response depends on -/

/-- What `Vary` names: "either the wildcard member "*" or a list of request field names, known as the selecting header fields"
(RFC 9110, 12.5.5). -/
inductive Vary where
  /-- "other aspects of the request might have played a role in selecting the response representation". Nobody can say whether
  another request would get the same one. -/
  | everything
  /-- These fields, in lower case. -/
  | fields (names : List Bytes)
deriving DecidableEq, Repr

/-- The selecting fields of a response (RFC 9110, 12.5.5): "Within Vary, the wildcard value means that the variance is
unlimited" (RFC 9110, 12.4.3). -/
def Vary.of (headers : Fields) : Vary :=
  let names := headers.names "Vary"
  if names.contains "*".toUTF8 then .everything else .fields names

/-! ## `TE` and `Trailer` -/

/-- Whether a client takes trailers: "The presence of the keyword "trailers" in the TE header field (Section 10.1.4) of a
request indicates that the client is willing to accept trailer fields" (RFC 9110, 6.5.1). -/
def takesTrailers (headers : Fields) : Bool :=
  (headers.members "TE").any fun own => lower own == "trailers".toUTF8

/-- The transfer codings that a client takes, with their weights and parameters (RFC 9110, 10.1.4; RFC 9112, 7.4). "A client
MUST NOT send the chunked transfer coding name in TE; chunked is always acceptable for HTTP/1.1 recipients", and one that is not
coded is, too. `trailers` is no coding. -/
def transferCodings (headers : Fields) : List (Bytes × Weight × List Parameter) :=
  (headers.members "TE").filterMap fun own =>
    let (name, parameters) := withParameters own
    let (weight, parameters) := weighted parameters
    if lower name == "trailers".toUTF8 then none else some (lower name, weight, parameters)

/-- The names of the fields that a sender may put behind the content, `Trailer`: "A sender that intends to generate one or more
trailer fields in a message SHOULD generate a Trailer header field in the header section of that message to indicate which
fields might be present in the trailers" (RFC 9110, 6.6.2). -/
def trailerNames (headers : Fields) : List Bytes :=
  headers.names "Trailer"

/-- The trailers that a recipient can put among the fields: "A recipient MUST NOT merge a trailer field into a header section
unless the recipient understands the corresponding header field definition and that definition explicitly permits and defines
how trailer field values can be safely merged" (RFC 9110, 6.5.1). None of RFC 9110 does, so they stay apart
(`Response.trailers`). `mergeable` are the names of those that do. -/
def merged (mergeable : List String) (headers trailers : Fields) : Fields × Fields :=
  let (own, left) := trailers.partition fun own => mergeable.any fun name => sameName own.name name.toUTF8
  (headers ++ own, left)

end Net.Http
