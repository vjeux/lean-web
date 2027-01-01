import Net.Http.Http1Messages
import Net.Profile.Node

/-!
# Tests of messages of HTTP/1.1 one after the other

Requests as a server reads them, and responses for whoever keeps the books of its requests itself: what is told, in which order,
where an error is, and that it is the same however the bytes are cut (RFC 9112).
-/

namespace Net.Test.Http1Messages

open Net.Http Net.Http1

/-- What is told, in short. -/
def short : Piece → String
  | .begins => "begins"
  | .head own =>
    let one (own : Field) : String := String.fromUTF8! own.name ++ "=" ++ String.fromUTF8! own.value
    let start := match own.start with
      | .request method target => s!"{String.fromUTF8! method} {String.fromUTF8! target}"
      | .response status reason => s!"{status} {String.fromUTF8! reason}"
    s!"{start} {own.version.major}.{own.version.minor} [{", ".intercalate (own.headers.map one)}]{if own.persists then ""
      else " last"}{if own.switches then " switches" else ""}"
  | .chunk size extensions => s!"chunk {size}{if extensions = 0 then "" else s!";{extensions}"}"
  | .content bytes => s!"\"{String.fromUTF8! bytes}\""
  | .chunkEnds => "|"
  | .trailers fields => s!"trailers {fields.length}"
  | .ends persists => if persists then "ends" else "ends, last"
  | .failed why => s!"failed {((toString (repr why)).splitOn ".").getLast!}"

/-- Pieces of a content that follow each other as one. -/
def joined : List Piece → List Piece
  | [] => []
  | one :: more => match one, joined more with
    | .content a, .content b :: rest => .content (a ++ b) :: rest
    | _, rest => one :: rest

/-- All that is told of some pieces, with an answer for each head, and how many bytes of the last piece are left. -/
def all (own : Parser) (answers : Message → Follows) (pieces : List (List UInt8)) (isEnded : Bool) : List Piece × Nat :=
  let rec go : Nat → Parser → List UInt8 → List Piece → Parser × List Piece × List UInt8
    | 0, own, bytes, told => (own, told, bytes)
    | fuel + 1, own, bytes, told =>
      let (own, more, left) := own.read bytes
      let told := told ++ more.map (·.piece)
      match own.place with
      | .answer head _ => go fuel (own.answer (answers head)) left told
      | _ => (own, told, left)
  let (own, told, left) := pieces.foldl (fun (own, told, _) piece => match own.place with
    | .failed _ => (own, told, [])
    | _ => go 100 own piece told) (own, [], [])
  match own.place, isEnded with
  | .failed _, _ | _, false => (told, left.length)
  | _, true => (told ++ own.finish.2.toList, left.length)

/-- What is told, all at once and byte by byte, which has to be the same. -/
def seen (own : Parser) (bytes : String) (answers : Message → Follows := fun _ => {}) (isEnded : Bool := false) : List String :=
  let whole := all own answers [bytes.toUTF8.toList] isEnded
  let slowly := all own answers (bytes.toUTF8.toList.map ([·])) isEnded
  if joined whole.1 = joined slowly.1 then (joined whole.1).map short else ["other in pieces:"] ++ (joined whole.1).map short ++
    ["and"] ++ (joined slowly.1).map short

/-- A server that leaves `Host` to whoever uses it, so that the lines here are short. -/
def server : Parser := { isServer := true, served := { needsHost := false } }
def client : Parser := { isServer := false }

/-- One request with these lines behind the first one, as its server hears of it. -/
def heard (first : String) (fields : List String := []) (content : String := "") (own : Parser := server) : List String :=
  seen own ("\r\n".intercalate (first :: fields ++ ["", content]))

/-- spec 069 FR7: requests one after the other, with contents of both kinds, empty lines before them, trailers, and targets of
all four forms (RFC 9112, 2.2, 3.2, 6.3 and 7.1). -/
def requests_as_they_come : Bool :=
  seen server "\r\n\r\nPOST /a?b HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\r\nabc\r\nPUT http://a/ HTTP/1.1\r\n\
      Transfer-Encoding: gzip, chunked\r\n\r\n2;x=y\r\nde\r\n1\r\nf\r\n0\r\nT: u\r\n\r\nGET / HTTP/1.0\r\n\r\n" ==
    ["begins", "POST /a?b 1.1 [Host=a, Content-Length=3]", "\"abc\"", "ends", "begins",
      "PUT http://a/ 1.1 [Transfer-Encoding=gzip, chunked]", "chunk 2;2", "\"de\"", "|", "chunk 1", "\"f\"", "|", "chunk 0",
      "trailers 1", "ends", "begins", "GET / 1.0 [] last", "ends, last"] &&
    heard "OPTIONS * HTTP/1.1" == ["begins", "OPTIONS * 1.1 []", "ends"] &&
    heard "CONNECT [::1]:80 HTTP/1.1" == ["begins", "CONNECT [::1]:80 1.1 [] switches", "ends"] &&
    heard "CONNECT a:80 HTTP/1.1" ["Content-Length: 5"] == ["begins", "CONNECT a:80 1.1 [Content-Length=5] switches", "ends"] &&
    heard "GET\t /  HTTP/1.1 " == ["begins", "GET / 1.1 []", "ends"] && seen server "\r\n\r" == [] &&
    heard "FOO / HTTP/1.7" == ["begins", "FOO / 1.7 []", "ends"] &&
    -- An address with the scheme `a`: `absolute-form`.
    heard "GET a:80 HTTP/1.1" == ["begins", "GET a:80 1.1 []", "ends"]

#guard requests_as_they_come

/-- spec 069 FR7: what makes a request faulty, each with what it is and with the status code of the answer: the first line (RFC
9112, 2.2, 3 and 3.2; RFC 9110, 9.3.6), its fields (RFC 9112, 5.1 and 5.2), and how long it is (RFC 9112, 6.1 and 6.3). -/
def faulty_requests : Bool :=
  let is (told : List String) (why : String) : Bool := told.getLast? == some s!"failed {why}"
  let coding (value : String) : List String := heard "POST / HTTP/1.1" [s!"Transfer-Encoding: {value}"]
  ["GET /a b HTTP/1.1", "GET a HTTP/1.1", "GET /\"a\" HTTP/1.1", "GET /é HTTP/1.1", "CONNECT / HTTP/1.1", "CONNECT a HTTP/1.1",
      "CONNECT a:0 HTTP/1.1", "CONNECT a:65536 HTTP/1.1", "GET a#b HTTP/1.1", "GET", "GET * HTTP/1.1", "GET [::1]:80 HTTP/1.1",
      "CONNECT :80 HTTP/1.1",
      "GET http:///a HTTP/1.1", "GET https:/a HTTP/1.1", "GET http://:80/ HTTP/1.1"].all (fun own => is (heard own) "target") &&
    ["GET /", "GET / http/1.1", "GET / HTTP/11"].all (fun own => is (heard own) "version") && is (heard "GET / HTTP/2.0") "major" &&
    ["G(T / HTTP/1.1", ": / HTTP/1.1"].all (fun own => is (heard own) "statusLine") &&
    is (heard "FOO / HTTP/1.1" [] "" { server with served := { needsHost := false, methods := some ["GET".toUTF8] } }) "method" &&
    is (heard "GET /abc HTTP/1.1" [] "" { server with served := { needsHost := false, mostTarget := 3 } }) "longTarget" &&
    is (seen { server with reader := { line := 9 } } "GET /abcdefgh") "longTarget" &&
    is (seen { server with reader := { line := 9 } } "ABCDEFGHIJKL") "method" &&
    is (seen { server with reader := { line := 9 } } "GET / HTTP/1.1") "tooLong" &&
  is (heard "GET / HTTP/1.1" ["A : b"] "" { server with reader := { rejectsSpaceBeforeColon := false } }) "field" &&
    is (heard "GET / HTTP/1.1" ["A: b", " c"]) "field" &&
    heard "GET / HTTP/1.1" ["A: b", " c"] "" { server with served := { needsHost := false, rejectsFolds := false } } ==
      ["begins", "GET / 1.1 [A=b c]", "ends"] && is (heard "GET / HTTP/1.1" [" A: b"]) "space" &&
  is (coding "chunked, gzip") "coding" && is (coding "gzip") "coding" && is (coding "chunked, chunked") "coding" &&
    -- A field that is there with nothing in it says as little of the end, and no length beside it counts.
    ["", ",", " , "].all (fun own => is (coding own) "coding" &&
      is (heard "POST / HTTP/1.1" ["Content-Length: 3", s!"Transfer-Encoding: {own}"] "abc") "coding") &&
    is (coding "x, chunked") "unknownCoding" && is (coding "chunked;a=b") "coding" &&
    is (heard "POST / HTTP/1.0" ["Transfer-Encoding: chunked"]) "coding" && is (heard "POST / HTTP/1.1" ["Content-Length: x"]) "length" &&
    is (heard "POST / HTTP/1.1" ["Content-Length: 1", "Content-Length: 2"]) "length" &&
  -- All that stands behind the sizes of one request counts, and that of the next one by itself (RFC 9112, 7.1.1).
  (let own : Parser := { server with served := { needsHost := false, mostExtensions := some 6 } }
   let request (last : String) : String := s!"PUT / HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n1;a=b\r\nx\r\n0{last}\r\n\r\n"
   (seen own (request ";c" ++ request ";c")).filter (· == "ends") == ["ends", "ends"] && is (seen own (request ";cd")) "extension") &&
  [Error.method, .unknownCoding, .longTarget, .major, .version, .target, .statusLine, .field, .length, .coding, .tooLong].map
    Error.status == [501, 501, 414, 505, 400, 400, 400, 400, 400, 400, 400]

#guard faulty_requests

/-- spec 069 FR7: `Host` is there once in a request of HTTP/1.1, and is a host or empty; one of HTTP/1.0 can be without it, and none
has two (RFC 9112, 3.2). -/
def hosts_of_requests : Bool :=
  let is (version : String) (hosts : List String) : Bool :=
    let told := heard s!"GET / HTTP/{version}" (hosts.map ("Host: " ++ ·)) "" { isServer := true }
    told.length = 3 && Error.host.status = 400 || told.getLast? != some "failed host"
  is "1.1" ["a.b"] && is "1.1" ["[::1]:8080"] && is "1.1" [""] && is "1.0" [] &&
    !is "1.1" [] && !is "1.1" ["a", "a"] && !is "1.0" ["a", "b"] && !is "1.1" ["a b"] && !is "1.1" ["a/b"] && !is "1.0" ["u@a"]

#guard hosts_of_requests

/-- spec 069 FR7: when a request is the last one: behind `close`, behind HTTP/1.0 without `keep-alive`, behind a length beside a
transfer coding, which counts, and when its content is not read (RFC 9112, 6.1, 9.3 and 9.6). Of what comes then nothing is told: it is no
request any more. -/
def last_requests : Bool :=
  let behind (fields : List String) (version : String := "1.1") (more : String := "GET") : List String :=
    seen server ("\r\n".intercalate (s!"GET / HTTP/{version}" :: fields ++ ["", more]))
  (behind ["Connection: x, close"]).drop 2 == ["ends, last"] &&
    (behind ["Connection: close"] "1.1" "\r\n\r").drop 2 == ["ends, last"] &&
    (behind [] "1.0").drop 2 == ["ends, last"] &&
    (behind ["Connection: keep-alive"] "1.0").drop 2 == ["ends", "begins"] &&
    (behind ["Transfer-Encoding: chunked", "Content-Length: 5"] "1.1" "0\r\n\r\nG").drop 2 == ["chunk 0", "ends, last"] &&
    -- `Connection` in trailers says nothing.
    (behind ["Transfer-Encoding: chunked"] "1.1" "0\r\nConnection: close\r\n\r\nG").drop 2 == ["chunk 0", "trailers 1", "ends", "begins"] &&
  -- A request that hides in a content is none, whatever says how long that is; and one without content is read by itself.
  (let unread (fields : List String) (content : String) : List String :=
    (seen server ("\r\n".intercalate ("POST / HTTP/1.1" :: fields ++ ["", content])) fun _ => { content := false }).drop 2
   let hidden := "GET /hidden HTTP/1.1\r\n\r\n"
   unread ["Content-Length: 24"] hidden == ["ends, last"] &&
     unread ["Transfer-Encoding: chunked"] ("18\r\n" ++ hidden) == ["ends, last"] &&
     unread [] hidden == ["ends", "begins", "GET /hidden 1.1 []", "ends"] &&
     unread ["Content-Length: 0"] hidden == ["ends", "begins", "GET /hidden 1.1 []", "ends"]) &&
  -- The server says `close` in its answer, before the request is over or behind it.
  (let first := "GET / HTTP/1.1\r\n\r\n".toUTF8.toList
   let told (own : Parser) : List String := (own.read "GET".toUTF8.toList).2.1.map (short ·.piece)
   let (asked, _, rest) := server.read first
   let whole := ((asked.answer {}).read rest).1
   told whole == ["begins"] && told whole.closes == [] &&
     told (asked.answer {}).closes == ["ends, last"] && told (asked.closes.answer {}) == ["ends, last"]) &&
  -- A client has no request for what comes behind the last response, and that is an error.
  (seen client "HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 0\r\n\r\nH").drop 2 == ["ends, last", "failed late"]

#guard last_requests

/-- spec 069 FR7: what the answer behind a head does: another protocol at once or behind a content (RFC 9110, 7.8), not in
HTTP/1.0, and no content behind a response to `HEAD`, whatever its fields say (RFC 9112, 6.3); interim responses, a content up to
the end of the connection, and messages that are cut off (RFC 9112, 8). -/
def what_follows_a_head : Bool :=
  let upgrade := ["Upgrade: x", "Connection: upgrade"]
  let asks (own : Message) : Follows := { another := own.switches }
  let sent (version : String) (fields : List String) (content : String) : String :=
    "\r\n".intercalate (s!"PUT / HTTP/{version}" :: upgrade ++ fields ++ ["", content])
  let first (parser : Parser) (bytes : String) (answers : Message → Follows) : List String × Nat :=
    let (told, left) := all parser answers [bytes.toUTF8.toList] false
    (told.map short |>.drop 2, left)
  first server (sent "1.1" [] "xy") asks == (["ends"], 2) &&
    first server (sent "1.1" ["Content-Length: 2"] "abxy") asks == (["\"ab\"", "ends"], 2) &&
    (seen server (sent "1.0" [] "GET /") asks).drop 2 == ["ends, last"] &&
    -- A content that is not read is no other protocol either.
    first server (sent "1.1" ["Content-Length: 2"] "abxy") (fun _ => { content := false, another := true }) == (["ends, last"], 0) &&
  seen client "HTTP/1.1 103 E\r\nConnection: close\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: x\r\n\r\nHTTP/1.1 204 No\r\n\r\n"
      (fun own => { content := own.start matches .response 103 _ }) ==
    ["begins", "103 E 1.1 [Connection=close] last", "ends", "begins", "200 OK 1.1 [Content-Length=x] last", "ends", "begins",
      "204 No 1.1 []", "ends"] &&
  (seen client "HTTP/1.1 200 OK\r\nContent-Length: x\r\n\r\n").getLast? == some "failed length" &&
  -- A response with an empty `Transfer-Encoding` goes to the end of the connection, whatever its length says.
  ["", ","].all (fun own =>
    let told := seen client s!"HTTP/1.1 200 OK\r\nTransfer-Encoding: {own}\r\nContent-Length: 1\r\n\r\nabc" (fun _ => {}) true
    told.drop 2 == ["\"abc\"", "ends, last"]) &&
  (seen client "HTTP/1.1 200 OK\r\n\r\nabc" (fun _ => {}) true).drop 2 == ["\"abc\"", "ends, last"] &&
    (seen client "HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nabc" (fun _ => {}) true).drop 2 == ["\"abc\"", "failed cut"] &&
    seen client "" (fun _ => {}) true == [] && seen client "H" (fun _ => {}) true == ["begins", "failed cut"] &&
  (seen client "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\ng\r\n").getLast? == some "failed chunk" &&
    (seen client "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1 a\r\n").getLast? == some "failed extension" &&
    (seen client "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\naXX\r\n").getLast? == some "failed chunkEnd"

#guard what_follows_a_head

/-- spec 069 FR7: who tells its program only the first fields of responses and trailers goes by all of them itself: a response to `HEAD` with a `close` that the program doesn't hear of is the last one (RFC 9112, 9.6), and so is one whose trailers have it where they count. A request with more fields than that is refused. -/
def fields_that_are_not_told : Bool :=
  let departs : Departures := { mostFields := some 1 }
  let told (own : Parser) (bytes : String) (answer : Follows := {}) : List String :=
    ((all { own with departs } (fun _ => answer) [bytes.toUTF8.toList] false).1.map fun one => short (one.told departs)).drop 1
  told client "HTTP/1.1 200 OK\r\nA: b\r\nConnection: close\r\n\r\n" { content := false } == ["200 OK 1.1 [A=b] last", "ends, last"] &&
    told client "HTTP/1.1 200 OK\r\nA: b\r\nC: d\r\n\r\n" { content := false } == ["200 OK 1.1 [A=b] last", "ends"] &&
    told client "HTTP/1.1 200 OK\r\nA: b\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nC: d\r\nE: f\r\n\r\n" == ["200 OK 1.1 [A=b]", "chunk 0", "trailers 1", "ends"] &&
    told { client with served := { countsTrailers := true } } "HTTP/1.1 200 OK\r\nA: b\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nC: d\r\nConnection: close\r\n\r\n" == ["200 OK 1.1 [A=b]", "chunk 0", "trailers 1", "ends, last"] &&
    told server "GET / HTTP/1.1\r\nA: b\r\nC: d\r\n\r\n" == ["failed tooLong"] && told server "GET / HTTP/1.1\r\nA: b\r\n\r\n" == ["GET / 1.1 [A=b]", "ends"]

#guard fields_that_are_not_told

/-- spec 069 FR7: how long the head of a response is for who takes only so much of it: its phrase, its names and its values count together, and its status has three digits, also one that begins with 0 (RFC 9112, 4). -/
def heads_that_are_too_long : Bool :=
  let told (most : Nat) (status : String) : List String :=
    ((all { client with departs := { mostHead := some most } } (fun _ => { content := false }) [s!"HTTP/1.1 {status} x\r\nA: bc\r\n\r\n".toUTF8.toList] false).1.map short).drop 1
  ["099", "200"].all fun status => told 4 status == ["failed tooLong"] && (told 5 status).length == 2

#guard heads_that_are_too_long

/-- spec 069 FR7: how many bytes are good: up to the line that is wrong, or the byte where no line is, within the bytes that came
last; and behind an error it is the same error without a good byte. -/
def places_of_errors : Bool :=
  let left (own : Parser) (pieces : List String) : Nat := (all own (fun _ => {}) (pieces.map (·.toUTF8.toList)) false).2
  left server ["GET / HTTP/1.1\r\nA : b\r\n\r\n"] == 9 && left server ["GET / HTTP/1.1\r\nA ", ": b\r\n\r\n"] == 7 &&
    left server ["\r\nG(T / HTTP/1.1\r\n"] == 16 &&
    left client ["HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\naXX"] == 2 &&
  (let failed := (server.read "G(T\r\n".toUTF8.toList).1
   let (after, told, bytes) := failed.next "GET".toUTF8.toList
   told == some (.failed .statusLine) && bytes.length = 3 && after.place matches .failed .statusLine &&
     failed.finish.2 == some (.failed .statusLine))

#guard places_of_errors

end Net.Test.Http1Messages
