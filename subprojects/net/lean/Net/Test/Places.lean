import Net.Gen.Examples.Rfc7838
import Net.Http.Alternatives
import Net.Http.Origins
import Net.Profile.Node
import Net.Test.Http1
import Net.Test.Http2Server

/-!
# Tests of alternative services and of the origins of a connection

The examples of RFC 7838, and for each of its rules and those of RFC 8336 an input on either side of it.
-/

namespace Net.Test.Places

open Net.Http Net.AltSvc

private def site (text : String) : Origin := ((Uri.parse text.toUTF8).origin?).get!

private def bytes (own : String) : Bytes := own.toUTF8

/-- What a field says, short: protocol, host, port, seconds, and whether it persists. -/
private def said (lines : List String) : Option (List (String × Option String × Nat × Nat × Bool)) :=
  (Offered.read? (lines.map String.toUTF8)).map fun
    | .clear => []
    | .services all => all.map fun own =>
      (String.fromUTF8! own.protocol, own.host.map String.fromUTF8!, own.port, own.maxAge, own.persists)

/-- The fields of a message that a text shows. -/
private def fieldsOf (message : String) : Fields :=
  ((message.splitOn "\r\n").drop 1).filterMap fun line => match line.splitOn ": " with
    | [name, value] => some (field name value)
    | _ => none

/-- spec 069 FR18: the values of `Alt-Svc` that RFC 7838 shows (3 and 3.1), the three names of its table, which are written as they are read, its
response that has been in a cache for 30 of its 60 seconds (3.1), and its request to a service (5). -/
def examples_of_rfc7838 : Bool :=
  Examples.Rfc7838.alternatives.map (said [·]) == [
    some [("h2", none, 8000, 86400, false)], some [("h2", some "new.example.org", 80, 86400, false)],
    some [("h2", some "alt.example.com", 8000, 86400, false), ("h2", none, 443, 86400, false)],
    some [("h2", none, 443, 3600, false)], some [("h2", none, 443, 2592000, true)]] &&
  Examples.Rfc7838.alternatives.all (fun own => (Offered.read? [own.toUTF8]).any (·.write == own.toUTF8)) &&
  (Examples.Rfc7838.names.drop 1).length = 3 && (Examples.Rfc7838.names.drop 1).all (fun row => match row.splitOn "|" with
    | [name, written, _] =>
      escapedProtocol (bytes name) == bytes written && said [written ++ "=\":1\""] == some [(name, none, 1, 86400, false)]
    | _ => false) &&
  Examples.Rfc7838.responses.map (fun own => (Known.hear [] (site "https://a.test") 200 (fieldsOf own) 1000 1000).map fun own =>
    (own.service, own.until_)) == [[({ protocol := bytes "h2", host := bytes "a.test", port := 8000 }, 1030)]] &&
  (let origin := site "https://origin.example.com"
   let way : Way := { origin, service := some { protocol := bytes "http/1.1", host := bytes "alternate.example.net", port := 443 } }
   Examples.Rfc7838.requests == ((Http1.asked "GET" "https://origin.example.com/thing" false false (way.used {})).toList))

#guard examples_of_rfc7838

/-- spec 069 FR18: what a value of `Alt-Svc` says (RFC 7838, 3 and 3.1): `clear` in these letters and also beside services, parameters that nobody
knows, one with a value that is none, quotation marks around one; and no service with a port that is none, without a colon, or with user info. -/
def values_of_alternatives : Bool :=
  said ["clear"] == some [] && said ["h2=\":1\", clear"] == some [] && said ["h2=\":1\"", "clear"] == some [] && said ["Clear"] == none &&
  said ["h2=\":1\"; foo=\"a;b,c\"; ma=5; persist=1"] == some [("h2", none, 1, 5, true)] &&
  said ["h2=\":1\"; MA=\"5\"; persist=\"1\""] == some [("h2", none, 1, 5, true)] &&
  said ["h2=\":1\"; ma=x; persist=2"] == some [("h2", none, 1, 86400, false)] &&
  said ["h2=\":1\"; ma=0"] == some [("h2", none, 1, 0, false)] && said ["h2=\":1\"; ma=99999999999"] == some [("h2", none, 1, 2 ^ 31, false)] &&
  said [",h2=\":1\" , , h3=\":2\""] == some [("h2", none, 1, 86400, false), ("h3", none, 2, 86400, false)] &&
  said ["h2=\"[::1]:5\""] == some [("h2", some "[::1]", 5, 86400, false)] && said ["h2=\"A.test:65535\""] == some [("h2", some "a.test", 65535, 86400, false)] &&
  ["", "h2=:1", "h2=\":0\"", "h2=\":65536\"", "h2=\"\"", "h2=\"a\"", "h2=\"a:\"", "h2=\"u@a:1\"", "h2=\"a b:1\"", "h2 =\":1\"", "=\":1\""].all (said [·] == none) &&
  -- One that is none takes no others with it.
  said ["h2=\":0\", h3=\":2\""] == some [("h3", none, 2, 86400, false)]

#guard values_of_alternatives

/-- The services that a client has for an origin: protocol, host, port, and the time until which each is good. -/
private def has (all : List Known) (origin : Origin) : List (String × String × Nat × Int) :=
  (all.filter (·.origin == origin)).map fun own =>
    (String.fromUTF8! own.service.protocol, String.fromUTF8! own.service.host, own.service.port, own.until_)

/-- spec 069 FR18: what a client keeps (RFC 7838, 2.2, 3.1, 6 and 9.4): a field takes the place of all that was known for that origin and of nothing
else, its seconds count from when the response was made, `clear` takes them away, a 421 says nothing, and neither does a field without a service;
another network and cleared data take some away. -/
def alternatives_that_are_kept : Bool :=
  let (a, b) := (site "https://a.test", site "https://b.test")
  let field (value : String) : Fields := [field "Alt-Svc" value]
  let one := Known.hear (Known.hear [] a 200 (field "h2=\":1\", h3=\"c.test:2\"; ma=60; persist=1") 100 100) b 404 (field "h2=\":3\"") 100 100
  has one a == [("h2", "a.test", 1, 86500), ("h3", "c.test", 2, 160)] && has one b == [("h2", "b.test", 3, 86500)] &&
  has (Known.hear one a 200 (field "h2=\":9\"") 200 200) a == [("h2", "a.test", 9, 86600)] &&
    has (Known.hear one a 200 (field "h2=\":9\"") 200 200) b == has one b &&
  has (Known.hear one a 200 (field "clear") 200 200) a == [] && has (Known.hear one a 200 (field "clear") 200 200) b == has one b &&
  Known.hear one a 421 (field "clear") 200 200 == one && Known.hear one a 200 (field "x") 200 200 == one && Known.hear one a 200 [] 200 200 == one &&
  -- How long a response was in a cache and on its way, and what its `Date` says.
  (let aged : Fields := [Net.Http.field "Age" "30", Net.Http.field "Alt-Svc" "h2=\":8000\"; ma=60"]
   has (Known.hear [] a 200 aged 100 100) a == [("h2", "a.test", 8000, 130)] && has (Known.hear [] a 200 aged 98 100) a == [("h2", "a.test", 8000, 128)] &&
     has (Known.hear [] a 200 (aged.without ["Age"] ++ [Net.Http.field "Date" "Thu, 01 Jan 1970 00:01:00 GMT"]) 100 100) a == [("h2", "a.test", 8000, 120)] &&
     has (Known.hear [] a 200 [Net.Http.field "Age" "60", Net.Http.field "Alt-Svc" "h2=\":8000\"; ma=60"] 100 100) a == []) &&
  has (Known.changeNetwork one) a == [("h3", "c.test", 2, 160)] && has (Known.changeNetwork one) b == [] &&
  has (Known.forget one (· == a)) a == [] && has (Known.forget one (· == a)) b == has one b &&
  (let gone := Known.misdirected one a { protocol := bytes "h3", host := bytes "c.test", port := 2 }
   has gone a == [("h2", "a.test", 1, 86500)] && has gone b == has one b) &&
  -- The same service of another origin stays.
  Known.misdirected one b { protocol := bytes "h3", host := bytes "c.test", port := 2 } == one

#guard alternatives_that_are_kept

/-- An origin with three services, one of them without TLS, and one that is good for a minute. -/
private def a : Origin := site "https://a.test"

private def known : List Known :=
  Known.hear [] a 200 [field "Alt-Svc" "h2=\"b.test:443\", h2c=\":80\", h3=\":8443\"; ma=60"] 100 100

/-- The ways to it: host, port and protocol. -/
private def ways (rules : Rules) (now : Int := 100) (isProxied : Bool := false) : List (String × Nat × Option String) :=
  (Known.ways rules known a now isProxied).map fun own =>
    (String.fromUTF8! own.place.1, own.place.2, own.service.map fun service => String.fromUTF8! service.protocol)

/-- spec 069 FR18: which way a request takes (RFC 7838, 2, 2.1 to 2.4): the services that are fresh, in the order of the protocols that the client
likes, and then the origin itself; none without TLS, none to a proxy, none for a client that cannot say a name. -/
def ways_to_an_origin : Bool :=
  let itself : String × Nat × Option String := ("a.test", 443, none)
  let (h2, h3) : (String × Nat × Option String) × (String × Nat × Option String) := (("b.test", 443, some "h2"), ("a.test", 8443, some "h3"))
  ways {} == [h2, h3, itself] && ways { speaks := [bytes "h3", bytes "h2"] } == [h3, h2, itself] && ways { speaks := [bytes "h2"] } == [h2, itself] &&
    ways {} 159 == [h2, h3, itself] && ways {} 160 == [h2, itself] && ways {} 100 true == [itself] && ways { usesThem := false } == [itself] &&
    ways { sendsNames := false } == [itself] && ways { staysOnHost := true } == [h3, itself] && ways { fallsBack := false } == [h2]

#guard ways_to_an_origin

/-- Whether a connection to a service of it that speaks `h2` can take its requests: with these names in the certificate, with the protocol that the
handshake has chosen, and with the pins of the origin's host or without. -/
private def isGood (names : List String) (chosen : Option String := some "h2") (meetsPins : Bool := true) : Bool :=
  let way : Way := { origin := a, service := some { protocol := bytes "h2", host := bytes "b.test", port := 443 } }
  way.isAssured (· == ·) (fun host => meetsPins && host == bytes "a.test") (some { names := names.map String.toUTF8, addresses := [] })
    (chosen.map String.toUTF8)

/-- spec 069 FR18: what goes to a service, and what it has to prove (RFC 7838, 2, 2.1, 2.3, 2.4, 5 and 9.2): the name in TLS and the one in the certificate are
the origin's, the protocol is the one that was offered, and what is pinned holds there too; `Alt-Used` says where the request went. An origin of
`http` can have one as well. -/
def connections_to_a_service : Bool :=
  let all := Known.ways {} known a 100
  let plain := site "http://a.test"
  let ofPlain := Known.hear [] plain 200 [field "Alt-Svc" "h2=\":443\""] 100 100
  all.all (·.serverName == some (bytes "a.test")) && all.flatMap (Way.used { saysUsed := false }) == [] &&
    all.flatMap (Way.used {}) == [field "Alt-Used" "b.test", field "Alt-Used" "a.test:8443"] &&
  isGood ["a.test"] && !isGood ["b.test"] && !isGood ["a.test"] (some "http/1.1") && !isGood ["a.test"] none &&
    !isGood ["a.test"] (some "h2") false &&
  (Known.ways {} ofPlain plain 100).length == 2 && (Known.ways { needsHttps := true } ofPlain plain 100).length == 1

#guard connections_to_a_service

/-- What a client does for a request to `a` at a time, short: the port of the connection that it takes, and of the one that it opens. -/
private def plan (there : List (Option Service)) (failed : List (Option Service) := []) (rules : Rules := {}) (now : Int := 100)
    (isProxied : Bool := false) : Option Nat × Option Nat :=
  let ways (all : List (Option Service)) : List Way := all.map fun service => { origin := a, service }
  let own := Known.plan rules known a now (ways there) (ways failed) isProxied
  (own.takes.map (·.place.2), own.opens.map (·.place.2))

/-- spec 069 FR18: which connection a request takes and which one is opened (RFC 7838, 2.2, 2.4, 3 and 6): the best way when it is there; an
older one goes on while the new one is opened, unless the client waits, and also when its time is over; a way that has failed is not tried
again; and a request to a proxy takes no service. -/
def connections_for_a_request : Bool :=
  let h2 : Option Service := some { protocol := bytes "h2", host := bytes "b.test", port := 443 }
  let h3 : Option Service := some { protocol := bytes "h3", host := bytes "a.test", port := 8443 }
  let old : Option Service := some { protocol := bytes "h2", host := bytes "a.test", port := 9 }
  let onPort (own : Option Service) : Option Nat := some (own.elim 443 (·.port))
  let likesH3 : Rules := { speaks := [bytes "h3", bytes "h2"] }
  plan [] == (none, onPort h2) && plan [none] [] likesH3 == (some 443, some 8443) && plan [h3, none] [] likesH3 == (some 8443, none) &&
    plan [none] [] { likesH3 with waits := true } == (none, some 8443) && plan [h3] [h3] likesH3 == (none, some 443) &&
    plan [none] [h3, h2] likesH3 == (some 443, none) && plan [] [h3, h2, none] likesH3 == (none, none) &&
    plan [] [h3] { likesH3 with fallsBack := false } == (none, none) &&
  -- One whose time is over, or that nobody has said again, goes on for what it is there for.
  plan [h3] [] likesH3 160 == (some 8443, some 443) && plan [old] [] {} 90000 == (some 9, none) && plan [] [] {} 90000 == (none, some 443) &&
  plan [h3] [] likesH3 100 true == (none, some 443) && plan [h3, none] [] likesH3 100 true == (some 443, none)

#guard connections_for_a_request

/-- spec 069 FR18: an ALTSVC frame says what the field does (RFC 7838, 4): for the origin that it names or for that of the request on its stream, in place of all
that was known, and only for an origin that the connection is authoritative for. -/
def alternatives_of_a_frame : Bool :=
  let b := site "https://b.test"
  let tell (about : Http2.About) (value : String) : List Known :=
    Known.told known (fun own => own == a || own == b) (fun id => if id = 1 then some b else if id = 3 then some (site "https://c.test") else none) about
      (bytes value) 200
  has (tell (.origin a) "h2=\":5\"; ma=10") a == [("h2", "a.test", 5, 210)] && has (tell (.origin a) "clear") a == [] &&
    has (tell (.stream 1) "h2=\":5\"") b == [("h2", "b.test", 5, 86600)] && has (tell (.stream 1) "h2=\":5\"") a == has known a &&
  [.origin (site "https://c.test"), .stream 3, .stream 5].all (fun about => tell about "h2=\":5\"" == known) && tell (.origin a) "h2" == known

#guard alternatives_of_a_frame

/-- spec 069 FR18: an origin as RFC 8336 and RFC 7838 have it in a frame (see RFC 6454, 6.2): without the port of its scheme, in small letters, and
nothing behind it. -/
def origins_as_text : Bool :=
  ["https://a.test", "http://a.test:443", "https://a.test:8443", "https://[::1]", "x://a.test:1"].all (fun own =>
    (Origin.parse? (bytes own)).any (·.ascii == bytes own)) &&
  ["https://a.test:443", "http://a.test:80", "https://A.test", "HTTPS://a.test", "https://a.test/", "https://a.test?", "https://u@a.test", "https://",
    "https://a.test:", "https://a.test:08443", "https://a.test:65536", "https://a.test:0", "https://a b", "x://a.test", "a.test", "null", ""].all fun own =>
      (Origin.parse? (bytes own)).isNone

#guard origins_as_text

/-- spec 069 FR18: for which origins a connection is (RFC 8336, 2.2 to 2.4 and 4): the first frame makes a set with the first origin in it, and others add
to it; not for a proxy nor without TLS; a 421 takes one away; and with a set only its origins count, each with a certificate for it. -/
def origins_of_a_connection : Bool :=
  let (a, b, c) := (site "https://a.test", site "https://b.test", site "https://c.test:8443")
  let initial := OriginSet.initial (some (bytes "A.test")) (bytes "192.0.2.1") 443
  let add (own : OriginSet) (all : List Origin) (isProxy : Bool := false) (isH2 : Bool := true) (rules : OriginRules := {}) : Option OriginSet :=
    OriginSet.add rules isProxy isH2 initial own all
  let all := (add (some [a, b]) [c]).get!
  let peer (names : List String) (reachable : List String := ["b.test", "c.test"]) : Peer :=
    { origin := a, identities := some { names := names.map String.toUTF8, addresses := [] }, isReachable := fun host => reachable.any (·.toUTF8 == host) }
  let isFor (own : OriginSet) (origin : Origin) (names : List String := ["a.test", "b.test", "c.test"]) (reachable : List String := ["b.test", "c.test"])
      (rules : OriginRules := {}) : Bool := own.isFor rules (· == ·) false (peer names reachable) origin
  initial == a && OriginSet.initial none (bytes "192.0.2.1") 8443 == site "https://192.0.2.1:8443" &&
  add none [] == some (some [a]) && add none [b] == some (some [a, b]) && add (some [a, b]) [b, c] == some (some [a, b, c]) && all == some [a, b, c] &&
    add none [b] true == some none && add none [b] false false == some none && add none [b] false true { usesIt := false } == some none &&
    add none [b, c] false true { most := 2 } == none && add none [b] false true { most := 2 } == some (some [a, b]) &&
  all.misdirected b == some [a, c] && OriginSet.misdirected none b == none &&
  -- Without a set another port is another server (RFC 9113, 9.1.1), and with one it can be this one.
  isFor none b && !isFor none c && isFor all c && isFor (some [a]) a && !isFor (some [a]) b && !isFor all b ["a.test"] && !isFor all b ["b.test"] [] &&
    isFor all b ["b.test"] [] { trustsIt := true } && !isFor (some [site "http://a.test"]) (site "http://a.test") &&
  OriginSet.givesWay (some [a]) [some [b, a]] && !OriginSet.givesWay (some [a, b]) [some [b, a]] && !OriginSet.givesWay (some [a, c]) [some [a, b]] &&
    !OriginSet.givesWay none [some [a]] && !OriginSet.givesWay (some [a]) [none]

#guard origins_of_a_connection

/-- spec 069 FR18: the connection that a request takes among several (RFC 8336, 2.4): one that is for its origin, and not one whose set is a part of that of
another one; of two with the same set the first. -/
def connections_for_an_origin : Bool :=
  let (b, c) := (site "https://b.test", site "https://c.test")
  let held (set : OriginSet) (made : Origin := a) (isProxy : Bool := false) : HeldConnection :=
    { set, isProxy, peer := { origin := made, identities := some { names := [bytes "a.test", bytes "b.test"], addresses := [] }, isReachable := fun _ => true } }
  let choose (all : List HeldConnection) (origin : Origin := a) : Option Nat := HeldConnection.choose {} (· == ·) all origin
  choose [] == none && choose [held (some [a]), held (some [a, b])] == some 1 && choose [held (some [a, b]), held (some [a])] == some 0 &&
    choose [held (some [a, b]), held (some [b, a])] == some 0 && choose [held none, held (some [a])] == some 0 &&
    choose [held (some [b]), held none] == some 1 && choose [held none] b == some 0 &&
    -- An origin of a set for which there is no certificate; and a connection to a proxy, which takes all requests.
    choose [held (some [a]), held (some [a, c])] c == none && choose [held none] c == none && choose [held none a true] c == some 0

#guard connections_for_an_origin

/-- A frame with a type, flags, a stream and a payload. -/
private def frame (type flags id : Nat) (payload : Bytes) : Net.Http2.Frame :=
  .unknown { type, flags, stream_identifier := id, frame_payload := payload }

/-- A text with its length in two bytes in front. -/
private def sized (own : String) : Bytes := ⟨#[UInt8.ofNat (own.utf8ByteSize / 256), UInt8.ofNat (own.utf8ByteSize % 256)]⟩ ++ bytes own

/-- What the extensions of HTTP/2 say to a client whose streams 1 is open and 3 over, and the errors that go out. -/
private def heard (frames : List Net.Http2.Frame) : List Net.Http2.Extension × List (Nat × Nat) :=
  let own := Http2.open_
  let own := (Http2.asked own "GET" "https://a.test/" []).map (·.1)
  let own := own.map fun own => Http2.behind own [Http2.head [(":status", "200")] true 3]
  match own with
  | none => ([], [(0, 0)])
  | some own =>
    let ((_, out, events), _) := own.received (fun _ => true) (Http2.bytes frames)
    (events.filterMap fun | .extension said => some said | _ => none, Http2Server.codes out)

/-- spec 069 FR18: what an ALTSVC frame and an ORIGIN frame say to a client (RFC 7838, 4; RFC 8336, 2.1 and 2.2), and which ones say nothing: on a
wrong stream, without the origin that belongs there or with one that doesn't, on a stream that is over, without a value, with a flag that is
none, and with an origin that is none, which takes no others with it. -/
def frames_of_extensions : Bool :=
  let (a, b) := (site "https://a.test", site "https://b.test")
  let value := bytes "h2=\":1\""
  let alone (type flags id : Nat) (payload : Bytes) : List Net.Http2.Extension := (heard [frame type flags id payload]).1
  let origins (all : List String) : Bytes := all.foldl (fun own one => own ++ sized one) .empty
  alone 10 0 0 (sized "https://b.test" ++ value) == [.alternatives (.origin b) value] && alone 10 0 1 (sized "" ++ value) == [.alternatives (.stream 1) value] &&
    alone 10 255 1 (sized "" ++ value) == [.alternatives (.stream 1) value] &&
    [(0, sized "" ++ value), (1, sized "https://b.test" ++ value), (0, sized "b.test" ++ value), (3, sized "" ++ value), (5, sized "" ++ value),
      (0, sized "https://b.test"), (1, sized "")].all (fun (id, payload) =>
      heard [frame 10 0 id payload] == ([], [])) &&
  alone 12 0 0 (origins ["https://a.test", "https://b.test"]) == [.origins [a, b]] && alone 12 0 0 .empty == [.origins []] &&
    alone 12 0 0 (origins ["x", "", "https://b.test", "null", "https://B.test"]) == [.origins [b]] && alone 12 240 0 (origins ["https://b.test"]) == [.origins [b]] &&
    [1, 2, 4, 8, 241].all (fun flags => heard [frame 12 flags 0 (origins ["https://b.test"])] == ([], [])) && heard [frame 12 0 1 (origins ["https://b.test"])] == ([], []) &&
    -- One whose last entry goes on behind the end.
    alone 12 0 0 (origins ["https://b.test"] ++ bytes "\x00\x09https") == [.origins [b]] &&
  -- Too short for its first field, or for the origin that this names (RFC 9113, 4.2).
  [.empty, bytes "\x00", bytes "\x00\x05http"].all (fun payload =>
    heard [frame 10 0 0 payload] == ([], [(1006, 0)]) && heard [frame 10 0 1 payload] == ([], [(1, 6)])) &&
  -- Other types say nothing.
  heard [frame 11 0 0 (origins ["https://b.test"]), frame 13 0 1 value] == ([], [])

#guard frames_of_extensions

/-- spec 069 FR18, FR22: what Node's client does otherwise with these frames, by its profile, each beside the reference: `tests/profiles/rfc7838/` and
`tests/profiles/rfc8336/` have the same as whole connections, and what Node itself does. -/
def extensions_in_node : Bool :=
  let heard (departs : Http2.Departures) (one : Net.Http2.Frame) : List Net.Http2.Extension × List (Nat × Nat) :=
    let (_, out, events) := ({ own := Http2.open_, departs } : Http2.Stack).receive (fun _ => true) (.ok one)
    (events.filterMap fun | .extension said => some said | _ => none, Http2Server.codes out)
  let both (one : Net.Http2.Frame) (text theirs : List Net.Http2.Extension × List (Nat × Nat)) (leeway : Http2.Leeway := {}) : Bool :=
    heard {} one == text && heard Node.departures2 one == theirs && heard { toLeeway := leeway } one == if leeway = {} then text else theirs
  let (b, value) := (site "https://b.test", bytes "h2=\":1\"")
  let (named, ofStream) := (sized "https://b.test", sized "")
  let nothing : List Net.Http2.Extension × List (Nat × Nat) := ([], [])
  let fails : List Net.Http2.Extension × List (Nat × Nat) := ([], [(1002, 0)])
  let isSame (one : Net.Http2.Frame) (said : List Net.Http2.Extension × List (Nat × Nat)) : Bool := both one said said
  isSame (frame 10 0 0 (named ++ value)) ([.alternatives (.origin b) value], []) && isSame (frame 10 0 1 (ofStream ++ value)) ([.alternatives (.stream 1) value], []) &&
    both (frame 10 0 0 (ofStream ++ value)) nothing fails && both (frame 10 0 1 (named ++ value)) nothing fails &&
      both (frame 10 0 3 (named ++ value)) nothing fails && isSame (frame 10 0 3 (ofStream ++ value)) nothing &&
    both (frame 10 0 0 named) nothing fails { endsForNoValue := true } && both (frame 10 0 1 ofStream) nothing fails { endsForNoValue := true } &&
      isSame (frame 10 0 3 ofStream) nothing &&
    both (frame 10 0 1 (bytes "\x00")) ([], [(1, 6)]) ([], [(1006, 0)]) { endsForSizes := true } && isSame (frame 10 0 0 (bytes "\x00")) ([], [(1006, 0)]) &&
  isSame (frame 12 0 0 named) ([.origins [b]], []) && isSame (frame 12 0 1 named) nothing && isSame (frame 11 0 0 named) nothing &&
    both (frame 12 1 0 named) nothing ([.origins [b]], []) && both (frame 12 8 0 named) nothing ([.origins [b]], []) &&
      both (frame 12 16 0 named) ([.origins [b]], []) nothing && isSame (frame 12 17 0 named) nothing &&
    both (frame 12 0 0 (named ++ bytes "\x00")) ([.origins [b]], []) nothing { dropsCutOrigins := true }

#guard extensions_in_node

/-- What a server sends, as a client of this library reads it behind a request on stream 1. -/
private def told (out : Option (List Net.Http2.Frame)) : Option (List Net.Http2.Extension) :=
  out.map fun frames => (heard frames).1

/-- spec 069 FR18: what a server says with them (RFC 7838, 3 and 4; RFC 8336, 2.1, 2.2 and B): a client hears just that; nothing goes out on a stream
that is over or that nobody has opened, for a value that is none, or in a frame that is too large; and many origins go into as few frames as they
fit in. A server hears none of them. -/
def servers_of_extensions : Bool :=
  let value := bytes "h2=\":1\""
  let (a, b) := (site "https://a.test", site "http://b.test:8080")
  let own := (Http2Server.got Http2Server.served [Http2Server.get 1 false, Http2Server.get 3]).1
  let over := ((Http2Server.respond own 3 204 true).map (·.1)).getD own
  let tell (own : Http2.Server) (about : Http2.About) (value : Bytes) : Option (List Net.Http2.Extension) := told ((own.tellAlternatives about value).map ([·]))
  let origins (own : Http2.Server) (all : List Origin) : Option (List Net.Http2.Extension) := told (own.tellOrigins all)
  let many := (List.range 2000).map fun n => site s!"https://host-{n}.test"
  tell own (.stream 1) value == some [.alternatives (.stream 1) value] && tell own (.origin b) value == some [.alternatives (.origin b) value] &&
    tell over (.stream 3) value == none && tell own (.stream 5) value == none && tell own (.origin b) (bytes "h2") == none &&
    tell own (.origin b) (bytes ("clear" ++ String.ofList (List.replicate 16384 ' '))) == none && (own.tellAlternatives (.stream 1) (bytes "clear")).isSome &&
  origins own [a, b] == some [.origins [a, b]] && origins own [] == some [.origins []] &&
    -- An entry has 20 bytes and the digits of its number: 10 · 21 + 90 · 22 + 617 · 23 is 16381, and a frame has 16384.
    ((origins own many).map fun all => all.map fun | .origins all => all.length | _ => 0) == some [717, 694, 589] &&
    ((origins own many).map fun all => all.flatMap fun | .origins all => all | _ => []) == some many &&
  (Http2Server.got own [frame 10 0 1 (sized "" ++ value), frame 10 0 0 .empty, frame 12 0 0 (sized "https://b.test")]).2 == ([], [])

#guard servers_of_extensions

end Net.Test.Places
