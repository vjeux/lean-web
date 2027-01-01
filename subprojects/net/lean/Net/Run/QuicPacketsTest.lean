import Net.Gen.Examples.Rfc9001
import Net.Run.QuicPackets

/-!
# What the program says of QUIC's packets

The answers of `Net.Run.QuicPackets` to requests, one behind the other, as they are printed.
-/

namespace Net.Run.QuicPacketsTest

open Protocol (Json)

private def text (name value : String) : String × Json := (name, .str value)

private def number (name : String) (value : Int) : String × Json := (name, .num value)

private def bytes (name : String) (value : Bytes) : String × Json := (name, .ofHex value)

/-- What is answered to these requests, each behind what the ones before it have left; `none` for one that is no request. -/
def said (all : List (List (String × Json))) : List (Option String) :=
  (all.foldl (fun (own, out) fields =>
    match askQuicPackets own (.obj fields) with
    | .ok (answer, own) => (own, out ++ [some (toString answer)])
    | _ => (own, out ++ [none])) (({} : QuicPackets), [])).2

open Net.Examples.Rfc9001 in
/-- spec 069 FR9, FR21: the server's packet of RFC 9001, A.3, sealed and opened with the connection ID of its client, and the one with ChaCha20 (RFC 9001, A.5); under other keys nothing opens, and neither does a packet that is too short; and the Retry packet of A.4, with its ID and another one. -/
def answers_about_packets : Bool :=
  let id := text "id" "8394c8f03e515708"
  let server := [id, ("isServers", .bool true)]
  let chacha := [text "suite" "TLS_CHACHA20_POLY1305_SHA256", bytes "secret" short_secret]
  let json (fields : List (String × Json)) : Option String := some (toString (Json.obj fields))
  said [[text "do" "seal", bytes "header" server_initial_header, number "size" 2, number "number" 1, bytes "payload" server_initial_payload] ++ server,
    [text "do" "unseal", bytes "packet" server_initial_packet, number "offset" 18] ++ server, [text "do" "unseal", bytes "packet" server_initial_packet, number "offset" 18, id],
    [text "do" "unseal", bytes "packet" short_packet, number "offset" 1, number "largest" 654360563] ++ chacha, [text "do" "unseal", bytes "packet" short_packet, number "offset" 2] ++ chacha,
    [text "do" "retry", bytes "packet" retry_packet, id], [text "do" "retry", bytes "packet" retry_packet, text "id" "00"]] ==
  [some (toString (Json.ofHex server_initial_packet)), json [bytes "header" server_initial_header, number "number" 1, bytes "payload" server_initial_payload],
    some "{\"header\":\"ce000000010008f067a5502a4262b5004075555375\",\"number\":5591925,\"payload\":null}",
    json [bytes "header" short_header, number "number" 654360564, bytes "payload" short_payload], some "null", some "true", some "false"]

#guard answers_about_packets

/-- Two secrets of 32 bytes. -/
private def secrets : String × String := (String.join (List.replicate 32 "01"), String.join (List.replicate 32 "02"))

/-- What is said of keys: how often both directions have changed, and how many packets the ones of now have protected. -/
private def keys (writes reads written : Nat) : String :=
  s!"\"writes\":{writes},\"reads\":{reads},\"written\":{written},\"isSpent\":false,\"isNearlySpent\":false}"

/-- spec 069 FR9, FR21: an endpoint changes its keys when a packet of its was acknowledged, and not before; the peer reads that from the next packet, and an acknowledgment of that one under the old keys is an error, KEY_UPDATE_ERROR (RFC 9001, 6.1 and 6.2). -/
def answers_about_keys : Bool :=
  let suite := text "suite" "TLS_AES_128_GCM_SHA256"
  let renew (now : Int) := [text "do" "renew", ("isConfirmed", .bool true), ("isWanted", .bool true), number "now" now]
  let hear (acked : Int) := [text "do" "hear", number "phase" 0, number "acked" acked, number "now" 2]
  let write (number' : Int) := [text "do" "write", number "number" number', text "payload" "01000000"]
  said [[text "do" "phases", suite, text "write" secrets.1, text "read" secrets.2], renew 1, write 0, hear 0, renew 2, hear 0, write 1, hear 1] ==
    [some ("{" ++ keys 0 0 0), some ("{" ++ keys 0 0 0), some "\"46ca619c7c4d581629c18092d9b1b86208dfef82c763\"", some ("{" ++ keys 0 0 1), some ("{" ++ keys 1 0 0), some ("{" ++ keys 1 0 0),
      some "\"48ba1891e28fc7511e8dcb8bb18ab0897e69c47e4247\"", some "{\"error\":14}"] &&
  said [[text "do" "phases", suite, text "write" secrets.2, text "read" secrets.1], [text "do" "read", text "packet" "46ca619c7c4d581629c18092d9b1b86208dfef82c763"], [text "do" "read", text "packet" "48ba1891e28fc7511e8dcb8bb18ab0897e69c47e4247"],
      [text "do" "read", text "packet" "48ba1891e28fc7511e8dcb8bb18ab0897e69c47e4248"]] ==
    [some ("{" ++ keys 0 0 0), some ("{\"number\":0,\"payload\":\"01000000\",\"phase\":0," ++ keys 0 0 0), some ("{\"number\":1,\"payload\":\"01000000\",\"phase\":1," ++ keys 1 1 0), some "null"]

#guard answers_about_keys

/-- spec 069 FR9, FR21: two packets with a gap between them are acknowledged at once when the second one is marked, and a frame that says so is read again; one that goes below 0 is an error (RFC 9000, 13.2.1; RFC 9000, 19.3.1). -/
def answers_about_acknowledgments : Bool :=
  said [[text "do" "arrived", number "number" 0, number "delay" 25, number "now" 100], [text "do" "arrived", number "number" 0], [text "do" "arrived", number "number" 2, text "codepoint" "ce", number "now" 180], [text "do" "acknowledge", number "now" 260],
    [text "do" "ranges", text "frame" "03020a01000000000001"], [text "do" "ranges", text "frame" "0200000001"], [text "do" "forget", number "acked" 2]] ==
  [some "{\"deadline\":125,\"isOwed\":true}", some "null", some "{\"deadline\":180,\"isOwed\":true}", some "\"03020a01000000000001\"", some "{\"ranges\":[[2,2],[0,0]],\"delay\":80,\"counts\":[0,0,1]}", some "{\"error\":7}",
    some "{\"deadline\":null,\"isOwed\":false}"]

#guard answers_about_acknowledgments

/-- spec 069 FR9, FR21: our connection IDs: another one, its frame, all of them replaced, and the ones that the peer retires, which may not be the one to which its packet went; and the peer's: a new one that replaces the first, which then is the one of the path, and whose token counts until it is retired (RFC 9000, 5.1; RFC 9000, 19.16). -/
def answers_about_connection_ids : Bool :=
  let id (own : String) := text "id" own
  let token := text "token" "000102030405060708090a0b0c0d0e0f"
  said [[text "do" "ours", id "0a", number "limit" 3], [text "do" "issue", id "0b", token], [text "do" "new"], [text "do" "new"], [text "do" "lost", number "number" 1], [text "do" "replace"],
    [text "do" "issue", id "0c", text "token" "ff0102030405060708090a0b0c0d0e0f"], [text "do" "retired", number "number" 0, text "to" "0a"], [text "do" "retired", number "number" 0, text "to" "0b"],
    [text "do" "theirs", id "0d", number "limit" 2], [text "do" "known", text "frame" "18020101ee000102030405060708090a0b0c0d0e0f"], [text "do" "retire"], [text "do" "retire"], [text "do" "isReset", token], [text "do" "pick", number "path" 7],
    [text "do" "leave", number "path" 0], [text "do" "isReset", token], [text "do" "known", text "frame" "18010201ee000102030405060708090a0b0c0d0e0f"]] ==
  [some "{\"ids\":[[0,\"0a\"]],\"missing\":2}", some "{\"ids\":[[0,\"0a\"],[1,\"0b\"]],\"missing\":1}", some "\"180100010b000102030405060708090a0b0c0d0e0f\"", some "null", some "{\"ids\":[[0,\"0a\"],[1,\"0b\"]],\"missing\":1}",
    some "{\"ids\":[[0,\"0a\"],[1,\"0b\"]],\"missing\":3}", some "{\"ids\":[[0,\"0a\"],[1,\"0b\"],[2,\"0c\"]],\"missing\":2}", some "{\"error\":10}", some "{\"ids\":[[1,\"0b\"],[2,\"0c\"]],\"missing\":2}",
    some "{\"ids\":[[0,\"0d\",0]],\"retiring\":[]}", some "{\"ids\":[[2,\"ee\",0]],\"retiring\":[[0,true]]}", some "0", some "null", some "true", some "null", some "{\"ids\":[],\"retiring\":[[0,false],[2,true]]}", some "false", some "{\"error\":7}"]

#guard answers_about_connection_ids

end Net.Run.QuicPacketsTest
