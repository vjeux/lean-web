import Net.Run.QuicRecovery

/-!
# What the program says of QUIC's recovery

The answers of `Net.Run.QuicRecovery` to requests, one behind the other.
-/

namespace Net.Run.QuicRecoveryTest

open Protocol (Json)

private def text (name value : String) : String × Json := (name, .str value)

private def number (name : String) (value : Int) : String × Json := (name, .num value)

/-- An answer without the state. -/
private def short : Json → String
  | .obj fields => toString (Json.obj (fields.filter fun (name, _) => name ≠ "state"))
  | other => toString other

/-- What is answered to these requests, and the state at the end; `none` for a request that is none. -/
def said (all : List (List (String × Json))) : List (Option String) × String :=
  let (own, out) := all.foldl (init := (({} : QuicSender), ([] : List (Option String)))) fun (own, out) fields =>
    match askQuicRecovery own (.obj fields) with
    | .ok (answer, own) => (own, out ++ [some (short answer)])
    | _ => (own, out ++ [none])
  (out, toString (senderOf own))

private def sent (n now : Int) (more : List (String × Json) := []) : List (String × Json) :=
  [text "do" "sent", text "space" "initial", number "number" n, number "bytes" 1200, number "now" now] ++ more

private def expire (now : Int) : List (String × Json) := [text "do" "expire", number "now" now]

/-- spec 069 FR9, FR21: a client sends three Initial packets, of which the second one is not in flight, and the last one is acknowledged. The first one is lost when its time has come, the second one a little later, and then a probe has to go out. They
were marked, and the acknowledgment says nothing of marks, so the path has none. A Retry packet makes a client forget all of that, with the round trip that it was for. -/
def answers_about_recovery : Bool :=
  said [[text "do" "start"], sent 0 0, sent 1 10 [("quiet", .bool true)], sent 2 20, [text "do" "acked", text "space" "initial", ("numbers", .arr [.num 2]), number "now" 8020],
    [text "do" "ask", number "bytes" 1200, number "now" 8020], expire 8999, expire 9000, expire 9010, expire 40000, [text "do" "odd"]] ==
    ([some "{}", some "{}", some "{}", some "{}", some "{\"acked\":[2],\"lost\":[],\"late\":[]}", some "{\"maySend\":true}", some "{}", some "{\"lost\":[0]}", some "{\"lost\":[1]}", some "{\"probe\":\"initial\"}", none],
      "{\"latest\":8000,\"smoothed\":8000,\"variation\":4000,\"least\":8000,\"window\":6600,\"inFlight\":0,\"threshold\":6600,\"timer\":88000,\"probes\":1,\"marks\":\"failed\"}") &&
  said [[text "do" "start"], sent 0 0, [text "do" "restart", number "now" 50, number "rtt" 50000]] ==
    ([some "{}", some "{}", some "{}"],
      "{\"latest\":0,\"smoothed\":50000,\"variation\":25000,\"least\":0,\"window\":12000,\"inFlight\":0,\"threshold\":null,\"timer\":null,\"probes\":0,\"marks\":\"testing\"}")

/-- spec 069 FR9, FR21: a client sends two 0-RTT packets and two with 1-RTT keys; the server refuses early data, so the first two are gone. The third one is acknowledged when it had been given up, and is late. Datagrams of 1,400 bytes give another
window, and a window that is not used up doesn't grow. Nothing is on its way then, but the client can't know whether the server may send, so there is a time for a probe. -/
def answers_about_early_packets : Bool :=
  let sent (n now : Int) (isEarly : Bool) : List (String × Json) :=
    [text "do" "sent", text "space" "application", number "number" n, number "bytes" 1000, number "now" now, ("isEarly", .bool isEarly), text "codepoint" "none"]
  let acked (n now : Int) : List (String × Json) := [text "do" "acked", text "space" "application", ("numbers", .arr [.num n]), number "now" now]
  said [[text "do" "start"], sent 0 0 true, sent 1 10 true, sent 2 20 false, sent 6 30 false, [text "do" "refuse", number "now" 40], acked 6 8030, acked 2 8040, [text "do" "size", number "bytes" 1400], [text "do" "rest"],
    sent 7 9000 false, acked 7 17000] ==
  ([some "{}", some "{}", some "{}", some "{}", some "{}", some "{\"gone\":[0,1]}", some "{\"acked\":[6],\"lost\":[2],\"late\":[]}", some "{\"acked\":[],\"lost\":[],\"late\":[2]}", some "{}", some "{}", some "{}",
      some "{\"acked\":[7],\"lost\":[],\"late\":[]}"],
    "{\"latest\":8000,\"smoothed\":8000,\"variation\":3000,\"least\":8000,\"window\":13000,\"inFlight\":0,\"threshold\":null,\"timer\":37000,\"probes\":0,\"marks\":\"testing\"}")

#guard answers_about_recovery
#guard answers_about_early_packets

end Net.Run.QuicRecoveryTest
