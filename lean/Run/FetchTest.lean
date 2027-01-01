import Run.Interfaces
import Web.InfraRun

/-!
# Single operations of the Fetch Standard

What a page can't ask for by itself, and what our reading of the text was wrong in or the text itself is: each row is an operation of `spec-data/fetch/`, what it gets, and what it gives. The rows are those of
the standard's own tables where it has some. The suite `idl` asks the compiled program for each test by its name (`held/<name>`), so there is no `#guard`.
-/

namespace Run.FetchTest

open Ecma Ecma.Notation Ecma.Machine Run.Interfaces
open Web.InfraTest (V makeAll show_ same T F)

/-! ## Values, and how a row is run -/

/-- A string. -/
def str (s : String) : V := .s (.ofUnits (Utf16.unitsOfString s))

/-- The byte sequence that has the code of each character. -/
def bytes (s : String) : V := .bs (Utf16.unitsOfString s)

def header (name value : String) : V := .xs [bytes name, bytes value]

/-- `https://b.example/d/x`, with a fragment. -/
def url (fragment : V := .null) : V := .r n%"URL" [(n%"scheme", str "https"), (n%"username", str ""), (n%"password", str ""), (n%"host", str "b.example"), (n%"port", .null), (n%"path", .xs [str "d", str "x"]),
  (n%"query", .null), (n%"fragment", fragment), (n%"blob URL entry", .null)]

/-- An origin, which only the stand-in for its serialization looks at. -/
def origin : V := .r n%"tuple origin" [(n%"scheme", str "https"), (n%"host", str "rabbit.invalid"), (n%"port", .null), (n%"domain", .null)]

/-- A request for `url`, with what the operations here ask of one, and other values for some of it in front. -/
def request (own : List (Name × V)) : V := .r n%"request" (own ++ ([(n%"method", bytes "GET"), (n%"URL", url), (n%"URL list", .xs [url]), (n%"header list", .xs []), (n%"client", .null),
  (n%"reserved client", .null), (n%"initiator", str ""), (n%"destination", str ""), (n%"origin", origin), (n%"referrer", str "client"), (n%"referrer policy", str ""), (n%"webDriver id", str ""), (n%"mode", str "cors"),
  (n%"credentials mode", str "same-origin"), (n%"use-CORS-preflight flag", F), (n%"response tainting", str "basic"), (n%"redirect count", .n 0), (n%"redirect mode", str "follow"), (n%"service-workers mode", str "none"),
  (n%"timing allow failed flag", F), (n%"top-level navigation initiator origin", .null), (n%"body", .null)] : List (Name × V)).filter fun (name, _) => !own.any fun (other, _) => Nat.beq name other)

def response (status : Int) (headers : List V) (urls : List V := [url]) : V := .r n%"response" [(n%"type", str "default"), (n%"status", .n status), (n%"header list", .xs headers), (n%"URL list", .xs urls)]

/-- A fetch of a request that the network answers with this response (`network`). -/
def fetchParams (request response : V) : V := .r n%"fetch params" [(n%"request", request), (n%"controller", .r n%"fetch controller" [(n%"state", str "ongoing"), (n%"the response", response)])]

def standIn (id : Name) (params : List Name) (steps : List Step) (completion : Bool := false) : Alg :=
  { id, clause := n%"stand-in", params := params.map fun x => { name := x }, completion, body := .steps steps }

/-- What a test puts in the place of the network: the response that the fetch controller has. -/
def network : Alg := standIn n%"HTTPNetworkOrCacheFetch" [n%"fetchParams"] (completion := true) [.return_ 1 (.field (.field (.var n%"fetchParams") n%"controller") n%"the response")]

/-- The serialization of `origin`, where HTML has not said yet how one is serialized. -/
def serialized : Alg := standIn n%"SerializationOfAnOrigin" [n%"origin"] [.return_ 1 (.lit (.string u%"https://rabbit.invalid"))]

/-- The same program with a test's own steps in the place of some. -/
def withSteps (R : Ready) (own : List Alg) : Ready :=
  let mine := (lower { algs := .ofEntries (own.map fun a => (a.id, a)) } R.program.parser).defs
  let defs := NameMap.ofEntries (R.program.defs.toList.filter (fun (id, _) => (mine.find? id).isNone) ++ mine.toList)
  { R with program := { R.program with defs, index := .mk (.of _ (idsOf defs)) } }

/-- What an operation gives, what its arguments are afterwards, and the realm then; none when the run can't go on. A normal completion is its value. -/
def run (R : Ready) (live : Live) (steps : AlgId) (args : List V) : Option (V × List V × Live) := match makeAll args live.store with
  | (args, σ) => match call R live.agent steps args σ live.state with
    | .error _ => none
    | .ok (v, σ, state) =>
      let v := match v with
        | .completion t v _ => match Nat.beq t n%"normal" with
          | true => v
          | false => .absent
        | v => v
      some (show_ σ 8 v, args.map (show_ σ 8), { live with store := σ, state })

/-- Whether something is so in a new window, with some steps of the test's own. -/
def inAWindow (R : Ready) (own : List Alg) (holds : Ready → Live → Bool) : Bool :=
  let R := withSteps R own
  match Live.new R "Window" with
  | .ok live => holds R live
  | .error _ => false

/-- Whether each operation gives what is beside it, each in the realm as it was. -/
def agree (R : Ready) (live : Live) (rows : List (AlgId × List V × V)) : Bool :=
  rows.all fun (steps, args, value) => match run R live steps args with
    | some (given, _) => same given value
    | none => false

def failure : V := .e n%"failure"

/-! ## Headers -/

/-- spec 020 FR1, spec 002 FR7 (Fetch §2.2, the table under “collect an HTTP quoted string”; §2.2.2, the table under “get, decode, and split”; §3.4, “extract a length”, which has none): each row gives the output that the
text has, and leaves the position where the text says. -/
def quoted_strings_and_lists (R : Ready) : Bool := inAWindow R [] fun R live =>
  let strings := [("\"\\", "\"\\", "\\", 2), ("\"Hello\" World", "\"Hello\"", "Hello", 7), ("\"Hello \\\\ World\\\"\"", "\"Hello \\\\ World\\\"\"", "Hello \\ World\"", 18)]
  let lists := [([header "A" "nosniff,"], .xs [str "nosniff", str ""]), ([header "A" "nosniff", header "B" "sniff", header "A" ""], .xs [str "nosniff", str ""]), ([header "A" "", header "B" "sniff"], .xs [str ""]),
    ([header "B" "sniff"], .null), ([header "A" "text/html;\", x/x"], .xs [str "text/html;\", x/x"]), ([header "A" "text/html;\"", header "A" "x/x"], .xs [str "text/html;\", x/x"]),
    ([header "A" "x/x;test=\"hi\",y/y"], .xs [str "x/x;test=\"hi\"", str "y/y"]), ([header "A" "x/x;test=\"hi\"", header "C" "**bingo**", header "A" "y/y"], .xs [str "x/x;test=\"hi\"", str "y/y"]),
    ([header "A" "x / x,,,1"], .xs [str "x / x", str "", str "", str "1"]), ([header "A" "x / x", header "A" ",", header "A" "1"], .xs [str "x / x", str "", str "", str "1"]),
    ([header "A" "\"1,2\", 3"], .xs [str "\"1,2\"", str "3"]), ([header "A" "\"1,2\"", header "D" "4", header "A" "3"], .xs [str "\"1,2\"", str "3"])]
  let lengths := [(["42"], .n 42), (["42,42"], .n 42), (["42", "42"], .n 42), (["42", "43"], failure), ([""], .null), (["aa"], .null), (["42, "], failure), (["030"], .n 30), (["\"42\""], .null)]
  let ends (input whole value : String) (at_ : Int) : Bool := [(F, whole), (T, value)].all fun (extractValue, output) =>
    match run R live n%"CollectAnHTTPQuotedString" [str input, .r n%"Record" [(n%"string", str input), (n%"index", .n 0)], extractValue] with
    | some (given, [_, .r _ position, _], _) => same given (str output) && (position.any fun (name, i) => Nat.beq name n%"index" && same i (.n at_))
    | _ => false
  (strings.all fun (input, whole, value, at_) => ends input whole value at_) && agree R live (lists.map fun (headers, value) => (n%"GetDecodeAndSplit", [bytes "A", .xs headers], value)) &&
    agree R live (lengths.map fun (values, value) => (n%"ExtractALength", [.xs (values.map (header "Content-Length"))], value))

/-- spec 020 FR1, spec 002 FR7 (Fetch §2.2.2, “parse a single range header value”; §3.5, “legacy extract an encoding”): a value that ends early is a failure and not a stop, as all three browsers have it for a `Blob`; and the
encoding is that of the parameter `charset`. -/
def ranges_and_encodings (R : Ready) : Bool := inAWindow R [] fun R live =>
  let range (value : String) (gives : V) : AlgId × List V × V := (n%"ParseASingleRangeHeaderValue", [bytes value, T], gives)
  let type (parameters : List (V × V)) : V := .r n%"MIME type" [(n%"type", str "text"), (n%"subtype", str "html"), (n%"parameters", .m parameters)]
  let fallback : V := .e n%"UTF-8"
  agree R live [range "bytes" failure, range "bytes=" failure, range "bytes=5" failure, range "bytes=3-1" failure, range "byte=1-3" failure, range "bytes=1-3" (.xs [.n 1, .n 3]), range "bytes=1-" (.xs [.n 1, .null]),
    range "bytes=-2" (.xs [.null, .n 2]), range "bytes= 1 - 3" (.xs [.n 1, .n 3]), (n%"ParseASingleRangeHeaderValue", [bytes "bytes= 1 - 3", F], failure),
    (n%"LegacyExtractAnEncoding", [failure, fallback], fallback), (n%"LegacyExtractAnEncoding", [type [], fallback], fallback), (n%"LegacyExtractAnEncoding", [type [(str "charset", str "gbk")], fallback], .e n%"GBK"),
    (n%"LegacyExtractAnEncoding", [type [(str "charset", str "none")], fallback], fallback)]

/-- spec 020 FR1, spec 002 FR7 (Fetch §5.3, `formData()`): the name of a part is what its header says, with UTF-8, and no browser undoes the `%22` that HTML writes for a quotation mark. -/
def names_of_parts (R : Ready) : Bool := inAWindow R [] fun R live =>
  let name (value : String) (gives : V) : AlgId × List V × V := (n%"AParameterOfAPart", [bytes value, str "name"], gives)
  agree R live [name "form-data; name=\"a%22b\"" (str "a%22b"), name "form-data; name=\"a%0Ab%0Dc\"" (str "a%0Ab%0Dc"), name "form-data; name=ab" (str "ab"), name "form-data; name=\"Ã©\"" (str "é"), name "form-data" .null]

/-! ## Redirects -/

/-- spec 020 FR1, spec 002 FR1, FR7 (Fetch §2.2.6, the location URL): the address that a response names, against its own, with the fragment of the request where it has none. Bytes that are no ASCII are percent-encoded as they
are, as Chromium and Firefox do. Two values are a failure, also when they are the same, which is what the text says and no browser does. -/
def locations (R : Ready) : Bool := inAWindow R [] fun R live =>
  let gives (status : Int) (values : List V) (fragment : V) (urls : List V := [url]) : Option V := do
    let (location, _, live) ← run R live n%"LocationURL" [response status (values.map fun value => .xs [bytes "Location", value]) urls, fragment]
    match location with
    | .r _ _ => (·.1) <$> run R live n%"URLSerializer" [location]
    | v => some v
  let rows : List (Option V × V) := [(gives 200 [bytes "/a"] .null, .null), (gives 302 [] .null, .null), (gives 302 [bytes "/a"] .null, str "https://b.example/a"), (gives 302 [bytes "y"] (str "f"), str "https://b.example/d/y#f"),
    (gives 302 [bytes "y#g"] (str "f"), str "https://b.example/d/y#g"), (gives 302 [bytes ""] .null, str "https://b.example/d/x"), (gives 302 [bytes "https://"] .null, failure),
    (gives 302 [bytes "/a", bytes "/a"] .null, failure), (gives 302 [bytes "/a"] .null [], failure), (gives 302 [bytes "https://c.example/"] .null [], str "https://c.example/"),
    (gives 302 [.bs [0x2F, 0xC3, 0xA9]] .null, str "https://b.example/%C3%A9"), (gives 302 [.bs [0x2F, 0xE9]] .null, str "https://b.example/%E9")]
  rows.all fun (given, value) => (given.map (same · value)).getD false

/-! ## CORS -/

/-- spec 020 FR1 (Fetch §3.3.5, the table “CORS protocol and credentials”): its seven rows, by the CORS check of §4.10. -/
def cors_and_credentials (R : Ready) : Bool := inAWindow R [serialized] fun R live =>
  let row (mode allowed : String) (credentials : Option String) (shared : Bool) : AlgId × List V × V :=
    let headers := header "Access-Control-Allow-Origin" allowed :: (credentials.map (header "access-control-allow-credentials")).toList
    (n%"CORSCheck", [request [(n%"credentials mode", str mode), (n%"response tainting", str "cors")], response 200 headers], if shared then .e n%"success" else failure)
  agree R live [row "omit" "*" none true, row "omit" "*" (some "true") true, row "omit" "https://rabbit.invalid/" none false, row "omit" "https://rabbit.invalid" none true, row "include" "*" (some "true") false,
    row "include" "https://rabbit.invalid" (some "true") true, row "include" "https://rabbit.invalid" (some "True") false]

/-- What a preflight for a request gives, whether it goes through, and the realm afterwards. -/
def preflight (R : Ready) (live : Live) (own : List (Name × V)) (answer : List V) : Option (Bool × Live) := do
  let asked := request ((n%"response tainting", str "cors") :: own)
  let answer := response 204 (header "Access-Control-Allow-Origin" "https://rabbit.invalid" :: header "Access-Control-Allow-Credentials" "true" :: answer)
  let (.r _ fields, _, live) ← run R live n%"CORSPreflightFetch" [fetchParams asked answer] | none
  return (!fields.any fun (name, value) => Nat.beq name n%"type" && same value (str "error"), live)

/-- spec 020 FR1, spec 002 FR7 (Fetch §4.8, steps 8.4 to 8.15; §4.9): what an answer to a preflight allows. One that has none of the headers allows a safe method and no header of its own. Without credentials `*` is everything but
`Authorization`; with them it is a name. What has been allowed is in the cache of the next one. Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 do the same in eight requests without credentials (Jan 1 2027), and differ in a
ninth: all three send `Authorization` where the answer has `*`, which gets its row in `docs/disagreements.md` with a case, once a page here can fetch. -/
def preflights (R : Ready) : Bool := inAWindow R [network, serialized] fun R live =>
  let method (name mode : String) : List (Name × V) := [(n%"method", bytes name), (n%"credentials mode", str mode)]
  let asks (name mode : String) : List (Name × V) := [(n%"header list", .xs [header name "1"]), (n%"credentials mode", str mode)]
  let methods := header "Access-Control-Allow-Methods"
  let headers := header "Access-Control-Allow-Headers"
  let rows : List (List (Name × V) × List V × Bool) := [(method "GET" "omit", [], true), (method "PUT" "omit", [], false), (asks "x-a" "omit", [], false), (method "PUT" "omit", [methods "*"], true),
    (method "PUT" "include", [methods "*"], false), (method "PUT" "include", [methods "GET, PUT"], true), (method "PUT" "omit", [methods "put"], false), (method "GET" "omit", [methods "PUT"], true),
    (asks "x-a" "omit", [headers "x-z"], false), (asks "x-a" "omit", [headers "*"], true), (asks "x-a" "include", [headers "X-A"], true), (asks "x-a" "include", [headers "*"], false),
    (asks "authorization" "omit", [headers "*"], false), (asks "authorization" "omit", [headers "Authorization"], true), (method "PUT" "omit", [methods "PUT", header "Access-Control-Max-Age" "600"], true),
    (method "PUT" "omit", [methods "PUT", header "Access-Control-Max-Age" "-1"], true), (method "PUT" "omit", [methods "PUT", header "Access-Control-Max-Age" "1", header "Access-Control-Max-Age" "2"], true)]
  let isCached (live : Live) (name : String) : Option V := (·.1) <$> run R live n%"IsMethodCacheEntryMatch" [bytes name, request (method name "omit")]
  let twice : Option Bool := do
    let (_, live) ← preflight R live (method "PUT" "omit") [methods "PUT, DELETE", header "Access-Control-Max-Age" "600"]
    let (goes, live) ← preflight R live (method "PUT" "omit") [methods "PUT"]
    return goes && same (← isCached live "PUT") T && same (← isCached live "DELETE") T && same (← isCached live "PATCH") F
  (rows.all fun (own, answer, goes) => match preflight R live own answer with
    | some (given, _) => given == goes
    | none => false) && twice == some true

/-! ## A request on its way -/

/-- spec 020 FR1, spec 002 FR1, FR7 (Fetch §4.2, §4.3, §4.4, §4.11): override fetch runs the fetch that main fetch names. An address with a scheme that nobody fetches is a network error, and one with `https` gives what the network
answers, also without `Timing-Allow-Origin`. -/
def overridden_fetches (R : Ready) : Bool := inAWindow R [network, serialized] fun R live =>
  let ftp : V := .r n%"URL" [(n%"scheme", str "ftp"), (n%"path", .xs [])]
  let status (type : String) (asked : V) : Option V := do
    let (.r _ fields, _) ← run R live n%"OverrideFetch" [str type, fetchParams asked (response 201 [])] | none
    fields.lookup n%"status"
  let is (given : Option V) (value : Int) : Bool := (given.map (same · (.n value))).getD false
  is (status "scheme-fetch" (request [(n%"URL list", .xs [ftp])])) 0 && is (status "scheme-fetch" (request [])) 201 && is (status "http-fetch" (request [(n%"response tainting", str "basic")])) 201

/-- spec 020 FR1, spec 002 FR7 (Fetch §3.1, “determine the same-site mode”; §4.6, “create an authentication entry”; §4.12, the total request length): a request with cookies has any method; the entry has the name and the password of
the address without their percent-encoding; and a request counts as Chromium counts it, 12 for a referrer that nobody has said. -/
def what_requests_have (R : Ready) : Bool :=
  let says (id : Name) (b : Bool) : Alg := standIn id [] [.return_ 1 (.lit (.bool b))]
  inAWindow R [says n%"it is so" true, says n%"it is not so" false] fun R live =>
  let client (isAcross : Name) : Name × V := (n%"client", .r n%"environment settings object" [(n%"has cross-site ancestor", .f isAcross)])
  let siteOf (own : List (Name × V)) (gives : String) : AlgId × List V × V := (n%"DetermineTheSameSiteMode", [request own], str gives)
  let lengthOf (own : List (Name × V)) (gives : Int) : AlgId × List V × V := (n%"TotalRequestLength", [request ((n%"URL", url (str "fragment")) :: own)], .n gives)
  let named : V := .r n%"URL" [(n%"scheme", str "https"), (n%"username", str "a%20b"), (n%"password", str "%C3%A9"), (n%"host", str "b.example"), (n%"port", .null), (n%"path", .xs [])]
  let entry : Option Bool := do
    let (_, _, live) ← run R live n%"CreateAnAuthenticationEntry" [request [(n%"URL list", .xs [named])], str "a realm"]
    let (.xs [.r _ fields], _) ← run R live n%"TheAuthenticationEntries" [] | none
    return [(n%"username", "a b"), (n%"password", "é"), (n%"realm", "a realm")].all fun (name, value) => (fields.lookup name).any (same · (str value))
  agree R live [siteOf [(n%"method", bytes "PUT"), client n%"it is not so"] "strict-or-less", siteOf [(n%"destination", str "document"), client n%"it is not so"] "lax-or-less",
    siteOf [client n%"it is not so"] "strict-or-less", siteOf [client n%"it is so"] "unset-or-less",
    lengthOf [] 33, lengthOf [(n%"referrer", str "no-referrer")] 21, lengthOf [(n%"referrer", url)] 42, lengthOf [(n%"header list", .xs [header "x-ab" "cde"])] 40, lengthOf [(n%"body", .r n%"body" [(n%"length", .n 5)])] 38] &&
    entry == some true

/-- spec 020 FR1, spec 002 FR7 (Fetch §5.6, “abort a `fetch()` call”, step 5): what ends with an error is the stream of the response that has the body, and that is the internal one of a filtered response. -/
def aborted_with_a_filtered_response (R : Ready) : Bool :=
  let own : List Alg := [standIn n%"Reject" [n%"promise", n%"error"] [.return_ 1 (.lit (.enum n%"unused"))], standIn n%"IsReadable" [n%"stream"] [.return_ 1 (.lit (.bool true))],
    standIn n%"ErrorAReadableStream" [n%"stream", n%"error"] [.set 1 (.field (.var n%"stream") n%"stored error") (.var n%"error"), .return_ 2 (.lit (.enum n%"unused"))]]
  inAWindow R own fun R live =>
    let whole : V := .r n%"response" [(n%"type", str "default"), (n%"body", .r n%"body" [(n%"stream", .r n%"stream" [(n%"stored error", .null)])])]
    let basic : V := .r n%"response" [(n%"type", str "basic"), (n%"header list", .xs []), (n%"internal response", whole)]
    let at_ (v : V) (names : List Name) : Option V := names.foldlM (fun v name => match v with
      | .r _ fields => fields.lookup name
      | _ => none) v
    [(whole, []), (basic, [n%"internal response"])].all fun (response, place) =>
      match run R live n%"AbortAFetchCall" [.null, request [], .r n%"Response object" [(n%"response", response)], str "why"] with
      | some (_, [_, _, object, _], _) => ((at_ object ([n%"response"] ++ place ++ [n%"body", n%"stream", n%"stored error"])).map (same · (str "why"))).getD false
      | _ => false

/-- What the suite asks for, by its names. -/
def all : List (String × (Ready → Bool)) :=
  [("quoted_strings_and_lists", quoted_strings_and_lists), ("ranges_and_encodings", ranges_and_encodings), ("names_of_parts", names_of_parts), ("locations", locations), ("cors_and_credentials", cors_and_credentials),
    ("preflights", preflights), ("overridden_fetches", overridden_fetches), ("what_requests_have", what_requests_have), ("aborted_with_a_filtered_response", aborted_with_a_filtered_response)]

end Run.FetchTest
