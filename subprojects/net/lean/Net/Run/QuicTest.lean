import Net.Run.Quic

/-!
# What the program says of streams of QUIC

The answers of `Net.Run.Quic` to requests, one behind the other, as they are printed.
-/

namespace Net.Run.QuicTest

open Protocol (Json)

/-- What is answered to these requests, each behind what the ones before it have left; `none` for one that is no request. -/
def said (all : List (List (String × Json))) : List (Option String) :=
  (all.foldl (fun (own, out) fields =>
    match askQuic own (.obj fields) with
    | .ok (answer, own) => (own, out ++ [some (toString answer)])
    | _ => (own, out ++ [none])) (({} : QuicStreams), [])).2

private def text (name value : String) : String × Json := (name, .str value)

private def number (name : String) (value : Int) : String × Json := (name, .num value)

/-- Parameters that allow 9 bytes together, 3 on each bidirectional stream and 1 on any other one, and 2 streams of each kind; with the connection ID that the endpoint has, of no byte. -/
private def limits : String := "0401090501030601030701010801020901020f00"

/-- spec 069 FR9, FR21: an endpoint that may send 3 bytes on a stream sends them, says that it is kept back, sends the rest when it may, and a lost frame again. Its peer sends the second byte before the
first one, resets the stream with more bytes than it may have and then with fewer, and uses streams that it may not use: one above its limit, and one of ours that is not there. -/
def answers_about_streams : Bool :=
  let (id, most) := (number "id" 0, number "most" 20)
  let frames (bytes : String) := [text "do" "frames", text "bytes" bytes]
  let numbers (all : List Nat) := ("numbers", Json.arr (all.map ofNat))
  let state (sending : String) (both : String) (waiting : String) (size : Nat) :=
    some s!"\{\"isServers\":false,\"isOneWay\":false,\"sending\":\"{sending}\",\"receiving\":\"Recv\",\"both\":\"{both}\",\"waiting\":{waiting},\"size\":{size},\"credit\":3}"
  let frame (number : Nat) (bytes : String) := some s!"\{\"number\":{number},\"bytes\":\"{bytes}\"}"
  said [[text "do" "streams", text "theirs" limits, text "ours" limits], [text "do" "open"], [text "do" "write", id, text "bytes" "0102030405", ("isEnd", .bool true)],
    [text "do" "take", most], [text "do" "take", most], [text "do" "take", most], frames "110008", [text "do" "take", most], [text "do" "take", most],
    [text "do" "lost", numbers [0]], [text "do" "take", most], [text "do" "stream", id], [text "do" "acked", numbers [2, 3]], [text "do" "stream", id]] ==
  [some "[]", some "0", some "[]", frame 0 "0a0003010203", frame 1 "150003", some "false", some "[]", frame 2 "0f0003020405", some "false", some "[]", frame 3 "0a0003010203",
    state "Data Sent" "open" "[]" 0, some "[[\"finished\",0]]", state "Data Recvd" "halfClosedLocal" "[]" 0] &&
  said [[text "do" "streams", text "theirs" limits, text "ours" limits], [text "do" "open"], frames "0e00010107", [text "do" "stream", id], frames "0a000108", [text "do" "read", id, most],
    frames "04000905", frames "04000903", [text "do" "stream", id], frames "0a090107", frames "0a080107", frames "0a0001", [text "do" "open"], [text "do" "open"], [text "do" "odd"]] ==
  [some "[]", some "0", some "[]", state "Ready" "open" "[[1,\"07\"]]" 1, some "[[\"readable\",0]]", some "{\"bytes\":\"0807\",\"isEnd\":false}", some "{\"error\":3}", some "[[\"reset\",0,9]]",
    state' , some "{\"error\":4}", some "{\"error\":5}", some "{\"error\":7}", some "4", some "null", none]
where
  state' := some "{\"isServers\":false,\"isOneWay\":false,\"sending\":\"Ready\",\"receiving\":\"Reset Read\",\"both\":\"halfClosedRemote\",\"waiting\":[],\"size\":0,\"credit\":3}"

#guard answers_about_streams

/-- spec 069 FR9, FR21: the parameters of a client, written again, and what a connection that goes on would remember of a server's: all but its connection ID. Those of a server whose handshake had a Retry
packet, and the same without one; and a client that says what only a server may. -/
def answers_about_parameters : Bool :=
  let ids := "0001010401100f0102100103"
  let ask (bytes : String) (more : List (String × Json)) := text "do" "parameters" :: text "bytes" bytes :: more
  said [ask limits [("isClients", .bool true)], ask ids [text "original" "01", text "server" "02", text "retry" "03"], ask ids [text "original" "01", text "server" "02"],
    ask ids [("isClients", .bool true)], ask "0401" []] ==
  [some ("{\"written\":\"" ++ limits ++ "\",\"remembered\":\"" ++ (limits.dropEnd 4).toString ++ "\",\"failure\":null}"),
    some ("{\"written\":\"" ++ ids ++ "\",\"remembered\":\"040110\",\"failure\":null}"), some ("{\"written\":\"" ++ ids ++ "\",\"remembered\":\"040110\",\"failure\":8}"),
    some "{\"error\":8}", some "{\"error\":8}"]

#guard answers_about_parameters

/-- spec 069 FR9, FR21: what a PING, an ACK and a CONNECTION_CLOSE of the transport mean for their packet, and the two numbers of RFC 9000, A.2 and A.3; the whole number of one that came long behind others is another one, and one that needs more than
4 bytes has none. -/
def answers_about_packets : Bool :=
  let about (packets : String) (rules : String) := "{\"packets\":[" ++ packets ++ "]," ++ rules ++ "}"
  let short (number : Nat) (more : List (String × Json)) := text "do" "number" :: ("number", ofNat number) :: more
  said [[text "do" "rules", text "bytes" "010200000000"], [text "do" "rules", text "bytes" "1c000000"], [text "do" "rules", text "bytes" "01ff"],
    short 0xac5c02 [number "acked" 0xabe8b3, number "largest" 0xac5c01], short 200 [number "acked" 190, number "largest" 500], short (2 ^ 31) []] ==
  [some ("[" ++ about "\"Initial\",\"0-RTT\",\"Handshake\",\"1-RTT\"" "\"isEliciting\":true,\"isInFlight\":true,\"isProbing\":false,\"isControlled\":false" ++ "," ++
      about "\"Initial\",\"Handshake\",\"1-RTT\"" "\"isEliciting\":false,\"isInFlight\":false,\"isProbing\":false,\"isControlled\":false" ++ "]"),
    some ("[" ++ about "\"Initial\",\"0-RTT\",\"Handshake\",\"1-RTT\"" "\"isEliciting\":false,\"isInFlight\":false,\"isProbing\":false,\"isControlled\":false" ++ "]"),
    some "{\"error\":7}", some "{\"bytes\":\"5c02\",\"whole\":11295746}", some "{\"bytes\":\"c8\",\"whole\":456}", some "null"]

#guard answers_about_packets

end Net.Run.QuicTest
