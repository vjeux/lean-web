import Net.Run.Http3
import Net.Run.QuicConnectionTest
import Net.Test.Http3

/-!
# What the program says of HTTP/3 over QUIC

A client of `askHttp3Client` and a server of `Net.Run.QuicConnection`, asked by lines, with their datagrams carried from one to the other. The server's frames are written here.
-/

namespace Net.Run.Http3Test

open Protocol (Json)
open Net.Run.QuicConnectionTest (begins serves text number yes last eventsIn)

private def given (name : String) (value : Bytes) : String × Json := (name, .ofHex value)

/-- Both ends, what each has said, and the time. -/
structure Both where
  client : Http3End := {}
  server : QuicEnd := {}
  ours : List Json := []
  theirs : List Json := []
  now : Nat := 1000000

/-- Ask one of them, and the datagrams that it sends then. -/
def Both.say (own : Both) (isServer : Bool) (fields : List (String × Json)) : List Json × Both :=
  let own := { own with now := own.now + 1000 }
  let r : Json := .obj (fields ++ [number "now" own.now])
  let out (answer : Json) : List Json := ((answer.field? "out").bind (·.arr?)).getD []
  if isServer then match askQuicConnection own.server r with
    | .ok (answer, server) => (out answer, { own with server, theirs := own.theirs ++ [answer] })
    | .error why => ([], { own with theirs := own.theirs ++ [.str why] })
  else match askHttp3Client own.client r with
    | .ok (answer, client) => (out answer, { own with client, ours := own.ours ++ [answer] })
    | .error why => ([], { own with ours := own.ours ++ [.str why] })

/-- Carry datagrams to one of them, and what it answers to the other one, until nobody has any. -/
def Both.carry (fuel : Nat) (toServer : Bool) (own : Both) (datagrams : List Json) : Both :=
  match fuel with
  | 0 => own
  | fuel + 1 => datagrams.foldl (init := own) fun own datagram =>
    let (out, own) := own.say toServer ([text "do" "receive", given "address" "there".toUTF8] ++ ["path", "bytes", "mark"].filterMap fun name => (datagram.field? name).map (name, ·))
    own.carry fuel (!toServer) out

def Both.ask (own : Both) (isServer : Bool) (fields : List (String × Json)) : Both :=
  let (out, own) := own.say isServer fields
  own.carry 60 (!isServer) out

/-- The events of HTTP/3, each in short. -/
def told (own : Both) : List String := (eventsIn own.ours).filterMap fun event => do
  let .str what ← event.field? "is" | none
  guard (["settings", "final", "content", "done", "reset", "leaving", "failed"].contains what)
  let more := ["stream", "status", "bytes", "code"].filterMap fun name => match event.field? name with
    | some (.num n) => some s!"{n}"
    | some (.str own) => some own
    | _ => none
  return " ".intercalate (what :: more)

/-- spec 069 FR9: HTTP/3 by lines: a client begins with the address of its origin, which has to be one of `https`; the server sees its streams and its request, and writes its settings and an answer; the client says that it goes away, and ends the connection with H3_NO_ERROR. -/
def answers_about_http3 : Bool :=
  let begun := match askQuicConnection {} (.obj serves) with | .ok (_, begun) => begun | _ => {}
  let own := ({ server := begun } : Both).ask false (text "origin" "https://a.test/" :: begins)
  let asked := own.ask false [text "do" "request", text "method" "POST", text "uri" "https://a.test/x", yes "hasContent"]
  let asked := asked.ask false [text "do" "data", number "stream" 0, text "bytes" "6869", yes "isEnd"]
  let read := asked.ask true [text "do" "read", number "id" 0, number "most" 1000]
  let content := ((last read.theirs "bytes").bind (·.hex?)).getD .empty
  let served := (read.ask true [text "do" "open", yes "isOneWay"]).ask true [text "do" "write", number "id" 3, given "bytes" (Net.Test.Http3.settings [])]
  let served := served.ask true [text "do" "write", number "id" 0, given "bytes" (Net.Test.Http3.headers [(":status", "200")] ++ Net.Test.Http3.data "yo"), yes "isEnd"]
  let ended := (served.ask false [text "do" "leave"]).ask false [text "do" "close"]
  let plain := match askHttp3Client {} (.obj (text "origin" "http://a.test/" :: begins)) with | .ok (answer, _) => answer.field? "refused" | _ => none
  last asked.ours "stream" == some (ofNat 0) && content.extract (content.size - 4) content.size == ⟨#[0, 2, 0x68, 0x69]⟩ && last read.theirs "isEnd" == some (.bool true) &&
    told served == ["settings", "final 0 200", "content 0 796f", "done 0"] && (eventsIn ended.theirs).getLast? == some (.obj [text "is" "ended", number "code" 0x100, yes "isApplications", text "reason" "", ("isOurs", .bool false)]) &&
    plain == some (.bool true)

#guard answers_about_http3

/-- spec 069 FR9: steps of a connection that whoever asks has: a stream that says nothing when somebody wants one (RFC 9114, 6.2.3), more push IDs, a push that is given up or never promised (RFC 9114, 4.6), a head that is too large (RFC 9114, 4.2.2), and a tunnel that breaks (RFC 9114, 4.4). -/
def answers_about_steps : Bool :=
  let ask (all : List (List (String × Json))) : List Json := (all.foldl (init := (([] : List Json), ([] : List (Nat × Net.Http3.Connection)))) fun (said, own) r => match askHttp3 own (.obj r) with
    | .ok (answer, own) => (said ++ [answer], own)
    | .error why => (said ++ [.str why], own)).1
  let acts (answer : Json) : List String := ((answer.field? "acts").bind (·.arr?)).getD [] |>.map (·.text)
  let begins (more : List (String × Json)) : List (String × Json) := [text "do" "start", ("greases", .bool false), number "pushes" 2] ++ more
  let opened (use : String) (stream : Int) : List (String × Json) := [text "do" "opened", text "use" use, number "stream" stream]
  let came (stream : Int) (bytes : Bytes) : List (String × Json) := [text "do" "received", number "stream" stream, given "bytes" bytes]
  let asks (method uri : String) : List (String × Json) := [text "method" method, text "uri" uri]
  let all := ask [begins [number "greaseStream" 1], opened "control" 2, opened "encoder" 6, opened "decoder" 10, came 3 (Net.Test.Http3.settings [(6, 250)]), [text "do" "allowPushes", number "more" 3],
    [text "do" "cancelPush", number "push" 1], text "do" "isTooLarge" :: asks "GET" "https://a.test/", text "do" "isTooLarge" :: asks "GET" ("https://a.test/" ++ "".pushn 'a' 100), [text "do" "request", number "stream" 0, yes "hasContent"] ++ asks "POST" "https://a.test/",
    [text "do" "broken", number "stream" 0], came 7 ⟨#[1, 0]⟩, [text "do" "dropUnpromised", number "old" 1]]
  (all.map acts).map (·.length) == [4, 0, 0, 0, 0, 1, 0, 0, 0, 1, 3, 0, 2] && (acts (all.headD .null)).contains "{\"open\":\"other\",\"bytes\":\"4040\"}" &&
  (all.map (·.text)).filter (["true", "false"].contains ·) == ["false", "true"] && (acts (all.getD 5 .null)) == ["{\"send\":2,\"bytes\":\"0d0104\",\"isEnd\":false}"]

#guard answers_about_steps

/-- spec 069 FR9: what a client tries for an address (RFC 9114, 3.1 and 3.1.1), and what goes out with the Capsule Protocol (RFC 9297, 3.4 and 3.5). -/
def answers_about_tries : Bool :=
  let place (host : String) (port : Nat) : Json := .arr [.str host, ofNat port]
  let next (all : List (String × Json)) : String := match askNextTry (.obj (text "origin" "https://a.test/" :: all)) with | .ok answer => answer.text | .error why => why
  let writes (all : List (String × Json)) : String := match writeCapsule (.obj all) with | .ok answer => answer.text | .error why => why
  next [] == "\"tcp\"" && next [yes "isKnown"] == "{\"http3\":[\"a.test\",443],\"name\":\"a.test\"}" && next [("services", .arr [place "b.test" 8443])] == "{\"http3\":[\"b.test\",8443],\"name\":\"a.test\"}" &&
  next [("services", .arr [place "b.test" 8443]), ("failed", .arr [place "b.test" 8443])] == "\"tcp\"" && next [yes "isKnown", ("failed", .arr [.null]), yes "hasTcpFailed"] == "\"none\"" &&
  writes [text "bytes" "6869"] == "{\"out\":\"00026869\",\"fields\":[[\"capsule-protocol\",\"?1\"]]}" && writes [text "bytes" "61", number "type" 511] == "{\"out\":\"41ff0161\",\"fields\":[[\"capsule-protocol\",\"?1\"]]}"

#guard answers_about_tries

end Net.Run.Http3Test
