import Compression.Bytes
import Net.Tls.Alerts

/-!
# Tests of what an alert asks for

Each of the 256 alerts, with the two levels and others, for each thing that can be known of the version. What is expected is read from the sentences of RFC 5246 and RFC 9846 that are named,
and in five places from what all three browsers do (`DIFFERENCES.md`, "Network protocols").
-/

namespace Net.Test.Alerts

open Compression (hex)
open Net.Tls

def alert (level what : Nat) : Bytes := ⟨#[level.toUInt8, what.toUInt8]⟩

/-- spec 069 FR10: an alert of TLS 1.2. A fatal one ends the connection whatever it says (RFC 5246, 7.2), and behind a warning it goes on (RFC 5246, 7.2.2), also behind one that should always
be fatal. `close_notify` is answered with either level (RFC 5246, 7.2.1), and with the fatal one its session is gone (RFC 5246, 7.2). Another level is an invalid enum (RFC 9846, 6). -/
def alerts_of_an_older_peer : Bool :=
  (List.range 256).all fun n =>
    heard .older (alert 1 n) == [if n = 0 then .ended true false else .warned ⟨n⟩] &&
      heard .older (alert 2 n) == [if n = 0 then .ended true true else .failed ⟨n⟩] &&
      [0, 3, 4, 255].all fun level => heard .older (alert level n) == [.refused .illegal_parameter]

#guard alerts_of_an_older_peer

/-- spec 069 FR10: an alert of TLS 1.3, whose level can be ignored (RFC 9846, 6): every one but two is an error, those that nobody knows too. `close_notify` ends one direction, and behind
`user_canceled` one goes on reading (RFC 9846, 6.1), but not where it says that it is fatal: there all browsers end the connection. -/
def alerts_of_a_newer_peer : Bool :=
  (List.range 256).all fun n => [0, 1, 2, 3, 255].all fun level =>
    heard .newer (alert level n) ==
      [if n = 0 then .ended false false else if n = 90 && level != 2 then .warned .user_canceled else .failed ⟨n⟩]

#guard alerts_of_a_newer_peer

/-- spec 069 FR10: an alert before the ServerHello, when a client "may not know what version will be employed" (RFC 5246, 6.2.1). Where an older version was offered it is as one of that, for an
error of TLS 1.3 never says that it is a warning (RFC 9846, 6), but no browser answers a `close_notify` then. Where TLS 1.3 alone was offered it is as one of that, but for a warning, behind
which all browsers go on there too. -/
def alerts_before_a_version : Bool :=
  (List.range 256).all fun n =>
    [0, 1, 2, 3, 255].all (fun level =>
      heard (.nothing true) (alert level n) == if n = 0 && (level == 1 || level == 2) then [.ended false (level == 2)] else heard .older (alert level n)) &&
      [0, 2, 3, 255].all (fun level => heard (.nothing false) (alert level n) == heard .newer (alert level n)) &&
      heard (.nothing false) (alert 1 n) == [if n = 0 then .ended false false else .warned ⟨n⟩]

#guard alerts_before_a_version

/-- spec 069 FR10: where alerts begin and end in their records. In TLS 1.2 a record can have several (RFC 5246, 6.2.1), each with what it asks for by itself, and no browser waits for the rest
of one that is cut. In TLS 1.3 a record has exactly one (RFC 9846, 5.1). Nobody may send an empty one (RFC 5246, 6.2.1; RFC 9846, 5.4). -/
def alerts_in_their_records : Bool :=
  let two := hex "0170 022a"
  heard .older two == [.warned .unrecognized_name, .failed .bad_certificate] && heard (.nothing true) two == heard .older two &&
    heard .older (hex "01") == [.refused .decode_error] && heard .older (hex "0170 02") == [.warned .unrecognized_name, .refused .decode_error] &&
    heard .older .empty == [.refused .unexpected_message] &&
  [Known.newer, .nothing false].all (fun known =>
    heard known two == [.refused .decode_error] && heard known (hex "01") == [.refused .decode_error] && heard known .empty == [.refused .unexpected_message])

#guard alerts_in_their_records

end Net.Test.Alerts
