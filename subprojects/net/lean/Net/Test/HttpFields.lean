import Net.Gen.Examples.Shown9110
import Net.Http.Client
import Net.Http.Http1

/-!
# Tests of HTTP's fields

What RFC 9110 shows of preferences, challenges, validators, ranges and redirects, read from its own examples, with what it says
of each.
-/

namespace Net.Test.HttpFields

open Net.Http

/-- The values of a field that RFC 9110 shows, in their order. -/
def shown (name : String) : List Bytes :=
  (Examples.Shown9110.fields.filter (·.1 == name)).map (·.2.toUTF8)

/-- One of them. -/
def nth (name : String) (n : Nat) : Bytes :=
  (shown name).getD n .empty

/-- spec 069 FR5: the weights of media types, codings and languages that RFC 9110 shows (12.5.1, 12.5.3 and 12.5.4). The last
row of its table 5 is wrong by erratum 7138, which is verified: `text/html;level=3` has 0.3, by `text/*`. And the names of
character sets are plain tokens in `Accept-Charset`, not in `Accept-Encoding` (8.3.2 with erratum 7419, which is verified). -/
def preferences_of_rfc9110 : Bool :=
  let weight (n : Nat) (type : String) : Option Weight :=
    (MediaType.parse type.toUTF8).map (weightOfType (accepted (nth "Accept" n)))
  -- "any audio type if it is the best available after an 80% markdown in quality" (RFC 9110, 12.5.1)
  weight 0 "audio/basic" == some 1000 && weight 0 "audio/ogg" == some 200 && weight 0 "text/html" == some 0 &&
  weight 1 "text/html" == some 1000 && weight 1 "text/x-dvi" == some 800 && weight 1 "text/plain" == some 500 &&
  ["text/plain;format=flowed", "text/plain", "text/html", "image/jpeg", "text/plain;format=fixed",
    "text/html;level=3"].map (weight 3) ==
    [some 1000, some 700, some 300, some 500, some 400, some 300] &&
  acceptsCoding (some (nth "Accept-Encoding" 0)) (some "GZIP".toUTF8) &&
    !acceptsCoding (some (nth "Accept-Encoding" 0)) (some "br".toUTF8) && acceptsCoding (some (nth "Accept-Encoding" 0)) none &&
  !acceptsCoding (some (nth "Accept-Encoding" 1)) (some "gzip".toUTF8) &&
    acceptsCoding (some (nth "Accept-Encoding" 2)) (some "br".toUTF8) &&
  bestCoding (nth "Accept-Encoding" 3) ["compress".toUTF8, "x-gzip".toUTF8] == some "x-gzip".toUTF8 &&
    acceptsCoding (some (nth "Accept-Encoding" 4)) none && !acceptsCoding (some (nth "Accept-Encoding" 4)) (some "br".toUTF8) &&
  preferences (nth "Accept-Language" 0) == [("da".toUTF8, 1000), ("en-gb".toUTF8, 800), ("en".toUTF8, 700)] &&
    acceptLanguage (preferences (nth "Accept-Language" 0)) == some (nth "Accept-Language" 0) &&
  preferences "UTF-8, ISO-8859-1;q=0.5, *;q=0".toUTF8 == [("utf-8".toUTF8, 1000), ("iso-8859-1".toUTF8, 500), ("*".toUTF8, 0)] &&
  [("0.5", some 500), ("1.000", some 1000), ("0.1234", none), ("1.001", none), (".5", none)].all fun (own, weight) =>
    weight? own.toUTF8 == weight

#guard preferences_of_rfc9110

/-- spec 069 FR5: the two challenges in one line that RFC 9110 shows (11.6.1), one with a word for all, and credentials as they
are written (11.2 and 11.5). -/
def challenges_of_rfc9110 : Bool :=
  let all := challenges [{ name := "www-authenticate".toUTF8, value := nth "WWW-Authenticate" 0 }]
  let two := challenges [field "WWW-Authenticate" "Negotiate YWJj==, Basic Realm=\"a, b\" , charset=\"UTF-8\"",
    field "WWW-Authenticate" "Digest a=1, a=2"]
  all.map (fun own => (own.scheme, own.parameters)) ==
    [("basic".toUTF8, [("realm".toUTF8, "simple".toUTF8)]),
      ("newauth".toUTF8, [("realm".toUTF8, "apps".toUTF8), ("type".toUTF8, "1".toUTF8),
      ("title".toUTF8, "Login to \"apps\"".toUTF8)])] &&
  two.map (fun own => (own.scheme, own.token68, own.realm?)) == [("negotiate".toUTF8, some "YWJj==".toUTF8, none),
    ("basic".toUTF8, none, some "a, b".toUTF8)] &&
  (all.map fun own => own.write "Newauth").getLast? ==
      some "Newauth realm=\"apps\", type=1, title=\"Login to \\\"apps\\\"\"".toUTF8 &&
    (chosen ["newauth", "basic"] all).map (·.scheme) == some "newauth".toUTF8

#guard challenges_of_rfc9110

/-- spec 069 FR5: entity tags and the two ways to compare them, as table 3 of RFC 9110 has it (8.8.3.2), and when a last change
is a strong validator (8.8.2.2). -/
def validators_of_rfc9110 : Bool :=
  let tag (own : String) : EntityTag := (EntityTag.parse own.toUTF8).getD { opaque_ := .empty }
  let compared (a b : String) : Bool × Bool := ((tag a).isStrongMatch (tag b), (tag a).isWeakMatch (tag b))
  compared "W/\"1\"" "W/\"1\"" == (false, true) && compared "W/\"1\"" "W/\"2\"" == (false, false) &&
    compared "W/\"1\"" "\"1\"" == (false, true) && compared "\"1\"" "\"1\"" == (true, true) &&
  (shown "ETag").map (fun own => (EntityTag.parse own).map EntityTag.write) == (shown "ETag").map some &&
    EntityTag.parse "xyzzy".toUTF8 == none &&
  Tags.parse (nth "If-None-Match" 3) == some (.these [{ isWeak := true, opaque_ := "xyzzy".toUTF8 },
    { isWeak := true, opaque_ := "r2d2xxxx".toUTF8 }, { isWeak := true, opaque_ := "c3piozzzz".toUTF8 }]) &&
  Tags.parse (nth "If-None-Match" 4) == some .any &&
  ({ modified := some 10, date := some 11 } : Validators).isStrongDate &&
    !({ modified := some 10, date := some 10 } : Validators).isStrongDate

#guard validators_of_rfc9110

/-- spec 069 FR5: the ranges that RFC 9110 shows of 10,000 bytes (14.1.2), those that are wrong or have nothing, and what
`Content-Range` says (14.4). -/
def ranges_of_rfc9110 : Bool :=
  let of (own : String) (length : Nat := 10000) : Option (List (Nat × Nat)) :=
    (Ranges.parse own.toUTF8).map (·.satisfied length)
  of "bytes=0-499" == some [(0, 500)] && of "bytes=500-999" == some [(500, 1000)] && of "bytes=-500" == some [(9500, 10000)] &&
    of "bytes=9500-" == some [(9500, 10000)] && of "bytes=0-0,-1" == some [(0, 1), (9999, 10000)] &&
  of "bytes= 0-999, 4500-5499, -1000" == some [(0, 1000), (4500, 5500), (9000, 10000)] &&
    of "bytes=500-700,601-999" == some [(500, 701), (601, 1000)] && of "BYTES=0-" 5 == some [(0, 5)] &&
  of "bytes=5-4" == none && of "bytes=" == none && of "lines=1-2" == none && of "bytes=10000-" == some [] &&
    of "bytes=-0" == some [] && of "bytes=-20000" == some [(0, 10000)] &&
  (shown "Content-Range").all (fun own => (ContentRange.parse own).map ContentRange.write == some own) &&
    ContentRange.parse "bytes 5-4/10".toUTF8 == none && ContentRange.parse "bytes 0-9/9".toUTF8 == none &&
  acceptsRanges [field "Accept-Ranges" "bytes"] == some true && acceptsRanges [field "Accept-Ranges" "none"] == some false &&
    acceptsRanges [] == none

#guard ranges_of_rfc9110

/-- The bytes of a response that RFC 9110 shows, with a content. -/
def response (start : String) (content : String) : Response :=
  let text := ((Examples.Shown9110.messages.find? fun own => own.startsWith start).getD "").splitOn "\r\n\r\n" |>.headD ""
  match Http1.head {} (text ++ "\r\n\r\n").toUTF8.toList with
  | .done own _ => { status := own.status, version := own.version, headers := own.headers.without ["Content-Length"], content :=
                     content.toUTF8 }
  | _ => { status := 0, version := { major := 1 }, headers := [] }

/-- spec 069 FR5: several parts of one representation in a response (RFC 9110, 14.6), and parts that a client puts together, the
last ones first and one over the other (15.3.7.3). -/
def parts_of_rfc9110 : Bool :=
  let two := response "HTTP/1.1 206 Partial Content\r\nDate: Tue, 14 Nov 1995"
    "\r\n--THIS_STRING_SEPARATES\r\nContent-Type: video/example\r\nContent-Range: exampleunit 1.2-4.3/25\r\n\r\nx\r\n\
      --THIS_STRING_SEPARATES--\r\n"
  let content := "--THIS_STRING_SEPARATES\r\nContent-Type: a/b\r\nContent-Range: bytes 500-502/8000\r\n\r\nabc\r\n\
    --THIS_STRING_SEPARATES  \r\nContent-Range: bytes 7000-7001/8000\r\n\r\n\r\n\r\n--THIS_STRING_SEPARATES--"
  let readFields (bytes : List UInt8) : Option (Fields × List UInt8) := match Http1.fields {} bytes with
    | .done fields rest => some (fields, rest)
    | _ => none
  let whole := ((({ length := some 6, pieces := [] } : Partial).add 4 "ef".toUTF8).add 0 "abc".toUTF8)
  enclosed readFields two == none && enclosed readFields { two with content := content.toUTF8 } ==
    some [(.part 500 502 (some 8000), "abc".toUTF8), (.part 7000 7001 (some 8000), "\r\n".toUTF8)] &&
  whole.whole? == none && whole.prefix? == none && (whole.add 2 "cde".toUTF8).whole? == some "abcdef".toUTF8 &&
    (whole.add 3 "d".toUTF8).pieces == [(0, "abcdef".toUTF8)]

#guard parts_of_rfc9110

/-- spec 069 FR5: the message with two parts that RFC 2046, 5.1.1 shows, between what comes before the first and behind the last one, which are for nobody: the first part has no fields and no line behind it, and the
second one has both. And the three values of `Content-Type` there, one of which is not valid without its quotation marks. -/
def parts_of_rfc2046 : Bool :=
  let boundary (own : String) := (MediaType.parse own.toUTF8).bind (·.parameter? "boundary")
  let content := "This is the preamble.  It is to be ignored, though it\r\nis a handy place for composition agents to include an\r\nexplanatory note to non-MIME conformant readers.\r\n\r\n\
    --simple boundary\r\n\r\nThis is implicitly typed plain US-ASCII text.\r\nIt does NOT end with a linebreak.\r\n\
    --simple boundary\r\nContent-type: text/plain; charset=us-ascii\r\n\r\nThis is explicitly typed plain US-ASCII text.\r\nIt DOES end with a linebreak.\r\n\r\n\
    --simple boundary--\r\n\r\nThis is the epilogue.  It is also to be ignored.\r\n"
  let readFields (bytes : List UInt8) : Option (Fields × List UInt8) := match Http1.fields {} bytes with
    | .done fields rest => some (fields, rest)
    | _ => none
  boundary "multipart/mixed; boundary=gc0p4Jq0M2Yt08j34c0p" == some "gc0p4Jq0M2Yt08j34c0p".toUTF8 && boundary "multipart/mixed; boundary=gc0pJq0M:08jU534c0p" == none &&
  boundary "multipart/mixed; boundary=\"gc0pJq0M:08jU534c0p\"" == some "gc0pJq0M:08jU534c0p".toUTF8 &&
  readParts readFields "gc0pJq0M:08jU534c0p".toUTF8 "--gc0pJq0M:08jU534c0p\r\n\r\na\r\n--gc0pJq0M:08jU534c0p--".toUTF8 == some [{ headers := [], content := "a".toUTF8 }] &&
  readParts readFields "simple boundary".toUTF8 content.toUTF8 == some [
    { headers := [], content := "This is implicitly typed plain US-ASCII text.\r\nIt does NOT end with a linebreak.".toUTF8 },
    { headers := [field "Content-type" "text/plain; charset=us-ascii"], content := "This is explicitly typed plain US-ASCII text.\r\nIt DOES end with a linebreak.\r\n".toUTF8 }]

#guard parts_of_rfc2046

/-- spec 069 FR5: what can be a boundary, and its lines (RFC 2046, 5.1.1): 70 characters at most, none that is not in the list, and no space at the end; a line that goes on behind the boundary is one too, and so is the last one;
a part without a field, without the empty line, and without both; and a content whose last line is missing, or that has only this one, is none. -/
def boundaries_of_rfc2046 : Bool :=
  let boundary (own : String) := (MediaType.parse s!"multipart/byteranges; boundary=\"{own}\"".toUTF8).bind boundary?
  let long (count : Nat) := String.ofList (List.replicate count 'a')
  let readFields (bytes : List UInt8) : Option (Fields × List UInt8) := match Http1.fields {} bytes with
    | .done fields rest => some (fields, rest)
    | _ => none
  let parts (own : String) := (readParts readFields "b".toUTF8 own.toUTF8).map (·.map fun part => (part.headers.length, String.fromUTF8! part.content))
  [long 1, long 70, "a b", "aZ09'()+_,-./:=?"].all (fun own => boundary own == some own.toUTF8) && ["", long 71, "a ", " ", "a*", "a\\\\"].all (fun own => boundary own == none) &&
  parts "--b\r\n\r\nx\r\n--b--" == some [(0, "x")] && parts "--b \t\r\n\r\nx\r\n--b-- \r\n" == some [(0, "x")] && parts "--b and more\r\n\r\nx\r\n--b--and more" == some [(0, "x")] &&
  parts "--b\r\nA: c\r\n\r\n--b--" == some [(1, "")] && parts "--b\r\n\r\n--b--" == some [(0, "")] && parts "--b\r\n\r\n\r\n--b\r\nA: c\r\n\r\n--b--" == some [(0, ""), (1, "")] &&
  parts "before\r\n--b\r\n\r\nx--b\r\n --b\r\n--b--\r\nbehind\r\n--b\r\n\r\ny" == some [(0, "x--b\r\n --b")] &&
  parts "--b\r\n\r\nx" == none && parts "--b\r\n\r\nx\r\n--b" == none && parts "x" == none && parts "--b\r\nA\r\n\r\n--b--" == none && parts "--b--" == none

#guard boundaries_of_rfc2046

/-- spec 069 FR5: where a redirect leads (RFC 9110, 10.2.2), and what becomes of the method, the content and the fields
(15.4). -/
def redirects_of_rfc9110 : Bool :=
  let wanted (method uri : String) : Wanted :=
    { method := method.toUTF8, uri := Uri.parse uri.toUTF8, headers :=
      [field "Content-Type" "a/b", field "Authorization" "x", field "X" "y"], own := [field "User-Agent" "z"], content :=
      some "c".toUTF8 }
  let next (method uri location : String) (status : Nat) : Option (String × String × List String × Bool) :=
    (follow true (wanted method uri) status [field "Location" location]).map fun own =>
      (String.fromUTF8! own.method, String.fromUTF8! own.uri.write, own.headers.map fun own => String.fromUTF8! own.name,
        own.content.isSome)
  -- "a GET request generated for the URI reference "http://www.example.org/~tim" might result in a 303 (See Other) response
  -- containing the header field" (RFC 9110, 10.2.2)
  next "GET" "http://www.example.org/~tim" (String.fromUTF8! (nth "Location" 0)) 303 == some ("GET",
    "http://www.example.org/People.html#tim", ["Content-Type", "Authorization", "X"], true) &&
  next "GET" "http://www.example.org/index.html#larry" (String.fromUTF8! (nth "Location" 1)) 301 == some ("GET",
    "http://www.example.net/index.html#larry", ["Content-Type", "X"], true) &&
  next "POST" "http://a/" "/b" 302 == some ("GET", "http://a/b", ["Authorization", "X"], false) &&
    next "PUT" "http://a/" "/b" 302 == some ("PUT", "http://a/b", ["Content-Type", "Authorization", "X"], true) &&
  next "POST" "http://a/" "/b" 307 == some ("POST", "http://a/b", ["Content-Type", "Authorization", "X"], true) &&
    next "HEAD" "http://a/" "/b" 303 == some ("HEAD", "http://a/b", ["Content-Type", "Authorization", "X"], true) &&
  next "GET" "http://a/" "/b" 304 == none && next "GET" "http://a/" "/b" 200 == none

#guard redirects_of_rfc9110

/-- spec 069 FR5: what a certificate has to say for a host (RFC 9110, 4.3.4 and 4.3.5): an address by its bytes, a name as a
name. -/
def hosts_of_rfc9110 : Bool :=
  let v6 (bytes : List UInt8) : Reference := .address ⟨bytes.toArray⟩
  Reference.of "192.0.2.7".toUTF8 == v6 [192, 0, 2, 7] &&
    Reference.of "[2001:db8::7]".toUTF8 == v6 [0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] &&
  Reference.of "[::ffff:1.2.3.4]".toUTF8 == v6 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 1, 2, 3, 4] &&
    Reference.of "[::]".toUTF8 == v6 (List.replicate 16 0) && Reference.of "256.0.2.7".toUTF8 == .name "256.0.2.7".toUTF8 &&
  Reference.of "Example.com".toUTF8 == .name "example.com".toUTF8 &&
  (Reference.of "192.0.2.7".toUTF8).matches (fun _ _ => true) { names := ["x".toUTF8], addresses :=
                                                                [⟨#[192, 0, 2, 8]⟩] } == false

#guard hosts_of_rfc9110

/-- spec 069 FR5: the fields of parts that are put together (RFC 9110, 15.3.7.3), what the content of a request is (6.4.2), its
type (8.3), how long it waits (10.1.1), a protocol by another case (7.8), and a client that no user looks at (4.3.4). -/
def choices_of_rfc9110 : Bool :=
  let type := MediaType.parse "a/b".toUTF8
  combinedFields (206, [field "X" "1", field "X" "2", field "Content-Range" "bytes 0-1/2"])
      [(206, [field "x" "0", field "Y" "3", field "X" "4"])] == [field "Y" "3", field "X" "1", field "X" "2"] &&
  Identified.ofRequest none [] == .none && Identified.ofRequest (some .empty) [] == .unknown &&
    Identified.ofRequest (some .empty) [field "Content-Location" "/a"] == .claimed "/a".toUTF8 &&
  withContentType type (some .empty) [] == [field "Content-Type" "a/b"] && withContentType type none [] == [] &&
    withContentType type (some .empty) [field "content-type" "c/d"] == [field "content-type" "c/d"] &&
    withContentType none (some .empty) [] == [] &&
  !sendsNow {} false 999 && sendsNow {} false 1000 && sendsNow {} true 0 &&
  Interim.of false ["websocket".toUTF8] 101 [field "Upgrade" "WebSocket, x"] == .switch ["websocket".toUTF8, "x".toUTF8] &&
  Unverified.of {} true == .ask && Unverified.of {} false == .terminateAndLog &&
    Unverified.of { checksIdentity := false } false == .goOn &&
      Unverified.of { asksForWrongCertificates := false } true == .terminate

#guard choices_of_rfc9110

/-- spec 069 FR5: content without its codings, the last one first, by their names in any case (RFC 9110, 8.4.1): `hello` in
blocks that are stored, as gzip and as zlib have them. -/
def codings_of_rfc9110 : Bool :=
  let stored (content : Bytes) : Bytes := ⟨#[1, UInt8.ofNat content.size, 0, UInt8.ofNat (255 - content.size), 255]⟩ ++ content
  let little (n : Nat) : Bytes := ⟨((List.range 4).map fun i => UInt8.ofNat (n >>> (8 * i))).toArray⟩
  let big (n : Nat) : Bytes := ⟨((List.range 4).reverse.map fun i => UInt8.ofNat (n >>> (8 * i))).toArray⟩
  let zlib : Bytes := ⟨#[0x78, 1]⟩ ++ stored "hello".toUTF8 ++ big 0x062c0215
  let gzip : Bytes := ⟨#[0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 255]⟩ ++ stored "hello".toUTF8 ++ little 0x3610a686 ++ little 5
  let read (coding : String) (bytes : Bytes) : Option Bytes := decodedContent {} [field "Content-Encoding" coding] bytes
  read "Deflate" zlib == some "hello".toUTF8 && read "X-GZIP" gzip == some "hello".toUTF8 && read "gzip" zlib == none &&
    read "identity" zlib == some zlib && read "compress" zlib == none && read "br" zlib == none &&
    decodedContent { output := some 4 } [field "Content-Encoding" "gzip"] gzip == none

#guard codings_of_rfc9110

/-- spec 069 FR8, FR10: the names that go into the handshakes on the way of a request (RFC 6066, 3; RFC 9113, 9.2): that of the
server that the way leads to, also behind the `CONNECT` of a proxy, whose own comes first when it is secured too; none for an
address, and none without TLS. -/
def names_on_the_way : Bool :=
  let names (uri : String) (proxy : Option String := none) : Option (List (Option String)) := do
    let proxy := proxy.bind fun own => (Uri.parse own.toUTF8).origin?
    let way ← Route.of (fun _ => proxy) (Uri.parse uri.toUTF8)
    return way.serverNames.map (·.bind String.fromUTF8?)
  names "https://A.test/" == some [some "a.test"] && names "https://a.test./" == some [some "a.test"] &&
    names "http://a.test/" == some [] && names "https://192.0.2.1/" == some [none] &&
    names "https://[2001:db8::1]/" == some [none] &&
  names "https://a.test/" (some "http://proxy.test:3128") == some [some "a.test"] &&
    names "https://a.test/" (some "https://proxy.test") == some [some "proxy.test", some "a.test"] &&
    names "http://a.test/" (some "https://proxy.test") == some [some "proxy.test"] &&
    names "http://a.test/" (some "http://proxy.test:3128") == some []

#guard names_on_the_way

end Net.Test.HttpFields
