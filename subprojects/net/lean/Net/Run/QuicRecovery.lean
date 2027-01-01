import Net.Quic.Recovery
import Net.Run.Read

/-!
# Recovery of QUIC, asked line by line

`ask` is `quic-recovery`, and `do` is one of these. Times are microseconds, `now` in each of them; spaces are `initial`, `handshake` and `application`. Each answer but that of `start` has
what the endpoint knows then, `state`.

- `start` begins a sender, `isServer` or not, with datagrams of `size` bytes; `pace: false` lets it send bursts.
- `sent` has a packet: its `space`, `number`, `bytes`, whether it is `quiet`, which means that it has only ACK frames, whether it `isEarly`, a 0-RTT packet, and its mark, `codepoint`, when the sender
  doesn't pick that.
- `acked` has an ACK frame that came in a `space`: the `numbers` that it acknowledges, its `delay`, and its `counts` of ECT(0), ECT(1) and ECN-CE. The answer has the numbers that are `acked`
  and `lost`, and those that came `late`, when they had been given up.
- `refuse` is for when the peer refuses early data, and says which packets are `gone`. `size` has the `bytes` of datagrams from now on, and `rest` says that all is out, or `isHeld` by the window or
  the pace.
- `expire` is for when the timer goes off, and says what was `lost`, or the space that needs a `probe`.
- `confirm` says that the handshake is confirmed, and `keys` that there are keys of Handshake packets; `discard` has a `space` whose keys are gone.
- `restart` is for a Retry packet, and `path` for another path with its `number`; both can have the round trip that was seen, `rtt`.
- `ask` says whether a packet of `bytes` may go out, `isProbe` or not.
-/

namespace Net.Run

open Protocol (Json)
open Net.Quic

/-- Packets carry here whether they are 0-RTT packets. -/
abbrev QuicSender := Recovery Bool

def spaces : List (String × NumberSpace) := [("initial", .initial), ("handshake", .handshake), ("application", .application)]

def codepoints : List (String × Codepoint) := [("none", .notEct), ("ect0", .ect0), ("ect1", .ect1), ("ce", .ce)]

/-- What a sender knows. -/
def senderOf (own : QuicSender) : Json :=
  .obj [("latest", ofNat own.rtt.latest_rtt), ("smoothed", ofNat own.rtt.smoothed_rtt), ("variation", ofNat own.rtt.rttvar), ("least", ofNat own.rtt.min_rtt),
    ("window", ofNat own.congestion.congestion_window), ("inFlight", ofNat own.congestion.bytes_in_flight), ("threshold", ofOption ofNat own.congestion.ssthresh),
    ("timer", ofOption ofNat own.loss_detection_timer), ("probes", ofNat own.pto_count), ("marks", named own.ecn.state)]

def numbersOf (all : List (SentPacket Bool)) : Json := .arr (all.reverse.map fun packet => ofNat packet.packet_number)

/-- The answer to a question about recovery, and what the sender knows behind it. -/
def askQuicRecovery (own : QuicSender) (r : Json) : Except String (Json × QuicSender) := do
  let shown (own : QuicSender) (more : List (String × Json) := []) : Json × QuicSender := (.obj (more ++ [("state", senderOf own)]), own)
  let now := (← nat? r "now").getD 0
  let space := oneOf spaces r "space"
  match ← r.get "do" Json.str? with
  | "start" =>
    let choices : RecoveryChoices := if ← flag r "pace" true then {} else { congestion := { pace := none } }
    return shown (Recovery.start choices (← flag r "isServer") ((← nat? r "size").getD 1200) now)
  | "sent" =>
    let quiet ← flag r "quiet"
    let codepoint ← if (← r.getD "codepoint" some .null) == .null then pure own.ecn.next else oneOf codepoints r "codepoint"
    let packet : SentPacket Bool :=
      { packet_number := ← nat r "number", ack_eliciting := !quiet, in_flight := !quiet, sent_bytes := ← nat r "bytes", time_sent := now, codepoint, path := own.path, carried := ← flag r "isEarly" }
    return shown (((own.fill now).sent (← space) packet).arm now)
  | "acked" =>
    let numbers ← r.get "numbers" fun all => (Json.arr? all).bind (·.mapM Json.nat?)
    let some largest := numbers.max? | throw "no `numbers`"
    let counts ← match ← r.getD "counts" (fun all => (Json.arr? all).bind (·.mapM Json.nat?)) [] with
      | [] => pure none
      | [ect0, ect1, ce] => pure (some { ect0, ect1, ce })
      | _ => throw "`counts` are three"
    let (found, own) := own.acknowledge (← space) largest numbers.contains ((← nat? r "delay").getD 0) counts now now
    return shown own [("acked", numbersOf found.acked), ("lost", numbersOf found.lost), ("late", numbersOf found.late)]
  | "refuse" =>
    let (gone, own) := own.refuseEarly id now
    return shown own [("gone", numbersOf gone)]
  | "size" => return shown (own.resize (← nat r "bytes"))
  | "rest" => return shown (own.rest (← flag r "isHeld"))
  | "expire" =>
    let (what, own) := own.expire now
    return shown own (match what with
      | .nothing => []
      | .lost _ packets => [("lost", numbersOf packets)]
      | .probe space => [("probe", named space)])
  | "confirm" => return shown ({ own with isConfirmed := true }.arm now)
  | "keys" => return shown ({ own with hasHandshakeKeys := true }.arm now)
  | "discard" => return shown (own.discard (← space) now)
  | "restart" => return shown (own.restart now (← nat? r "rtt"))
  | "path" => return shown (own.changePath (← nat r "number") ((← nat? r "size").getD 1200) now (← nat? r "rtt"))
  | "ask" =>
    let own := own.fill now
    return shown own [("maySend", .bool (own.canSend (← nat r "bytes") now (← flag r "isProbe")))]
  | other => throw s!"nothing to do for `{other}`"

end Net.Run
