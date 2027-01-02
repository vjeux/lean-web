import Net.Gen.Packets.Quic
import Net.Gen.Registries.Quic
import Net.Quic.Spaces

/-!
# Which frames a packet may have

The table of RFC 9000, 12.4 says of each type of frame in which packets it can be and what it means for its packet, and 12.5 why. Here each of these is a function of the frame, and a theorem says that
they are what the table says.
-/

namespace Net.Quic

/-- The types of packets that have frames. -/
inductive PacketKind where
  /-- `I`: Initial (see RFC 9000, 17.2.2). -/
  | initial
  /-- `0`: 0-RTT (see RFC 9000, 17.2.3). -/
  | zeroRtt
  /-- `H`: Handshake (see RFC 9000, 17.2.4). -/
  | handshake
  /-- `1`: 1-RTT (see RFC 9000, 17.3.1). -/
  | oneRtt
deriving DecidableEq, Repr

/-- The space of its number: "Initial space: All Initial packets (Section 17.2.2) are in this space", "Handshake space: All Handshake packets (Section 17.2.4) are in this space", and "Application data
space: All 0-RTT (Section 17.2.3) and 1-RTT (Section 17.3.1) packets are in this space" (RFC 9000, 12.3). "0-RTT and 1-RTT data exist in the same packet number space to make loss recovery algorithms easier to
implement between the two packet types" (RFC 9000, 12.3). [RFC 9000: 12.3/12; 17.2.3/8; RFC 9001: 4.1.3/14; 4.9.3/1] -/
def PacketKind.space : PacketKind → NumberSpace
  | .initial => .initial
  | .handshake => .handshake
  | .zeroRtt | .oneRtt => .application

namespace Frame

/-- Whether a frame may be in such a packet: "An endpoint MUST treat receipt of a frame in a packet type that is not permitted as a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 12.4).

* "* PADDING, PING, and CRYPTO frames MAY appear in any packet number space", and "* ACK frames MAY appear in any packet number space but can only acknowledge packets that appeared in that packet number space. However,
  as noted below, 0-RTT packets cannot contain ACK frames" (RFC 9000, 12.5).
* "* CONNECTION_CLOSE frames signaling errors at the QUIC layer (type 0x1c) MAY appear in any packet number space. CONNECTION_CLOSE frames signaling application errors (type 0x1d) MUST only appear in the application
  data packet number space" (RFC 9000, 12.5).
* "* All other frame types MUST only be sent in the application data packet number space" (RFC 9000, 12.5), a DATAGRAM frame too (see RFC 9221, 4).
* "Note that it is not possible to send the following frames in 0-RTT packets for various reasons: ACK, CRYPTO, HANDSHAKE_DONE, NEW_TOKEN, PATH_RESPONSE, and RETIRE_CONNECTION_ID. A server MAY treat receipt of these frames
  in 0-RTT packets as a connection error of type PROTOCOL_VIOLATION" (RFC 9000, 12.5).

[RFC 9000: 12.4/24; 17.2.2/2, 19, 20; 17.2.4/3, 9, 10; 19.6/2; RFC 9001: 4/8; 5.6/11; RFC 9221: 5/4; 6/2] -/
def isAllowed (frame : Frame) (kind : PacketKind) : Bool :=
  match frame, kind with
  | .padding _, _ | .ping _, _ => true
  | .ack _, .zeroRtt | .crypto _, .zeroRtt => false
  | .ack _, _ | .crypto _, _ => true
  | .connection_close frame, .initial | .connection_close frame, .handshake => frame.frame_type.isSome
  | _, .initial | _, .handshake => false
  | _, .oneRtt => true
  | .handshake_done _, .zeroRtt | .new_token _, .zeroRtt | .path_response _, .zeroRtt | .retire_connection_id _, .zeroRtt => false
  | _, .zeroRtt => true

/-- Whether a packet with it has to be acknowledged: "Ack-eliciting frames: All frames other than ACK, PADDING, and CONNECTION_CLOSE are considered ack-eliciting" (RFC 9002, 2). "Packets containing only frames with this marking are
not ack-eliciting; see Section 13.2": `N` (see RFC 9000, 12.4). [RFC 9000: 1.2/11; 19.2/5; 19.21/9] -/
def isEliciting : Frame → Bool
  | .ack _ | .padding _ | .connection_close _ => false
  | _ => true

/-- Whether a packet with it counts as on its way: "* Packets containing frames besides ACK or CONNECTION_CLOSE frames count toward congestion control limits and are considered to be in flight", and "* PADDING frames cause packets to
contribute toward bytes in flight without directly causing an acknowledgment to be sent" (RFC 9002, 3). The table marks only ACK with `C`, "Packets containing only frames with this marking do not count toward bytes in flight for congestion
control purposes; see [QUIC-RECOVERY]" (see RFC 9000, 12.4), and erratum 8240, which is verified, CONNECTION_CLOSE too. [RFC 9000: 13.2.7/1; 19.21/9] -/
def isInFlight : Frame → Bool
  | .ack _ | .connection_close _ => false
  | _ => true

/-- Whether it only probes a path: "P: Packets containing only frames with this marking can be used to probe new network paths during connection migration; see Section 9.1" (RFC 9000, 12.4). "PATH_CHALLENGE, PATH_RESPONSE,
NEW_CONNECTION_ID, and PADDING frames are "probing frames", and all other frames are "non-probing frames"" (RFC 9000, 9.1). [RFC 9000: 9.1/5] -/
def isProbing : Frame → Bool
  | .path_challenge _ | .path_response _ | .new_connection_id _ | .padding _ => true
  | _ => false

/-- Whether its bytes need credit: "F: The contents of frames with this marking are flow controlled; see Section 4" (RFC 9000, 12.4). -/
def isControlled : Frame → Bool
  | .stream _ => true
  | _ => false

/-- The type with which a frame is written, for those whose type says something more the one without. -/
def type : Frame → Nat
  | .ack frame => if frame.ecn_counts.isSome then 0x03 else 0x02
  | .connection_close frame => if frame.frame_type.isSome then 0x1c else 0x1d
  | .datagram _ => 0x30
  | frame => frame.kind.getD 0

/-- The row of the table of RFC 9000, 12.4 for this frame: the packets that it can be in, and its rules. -/
def row (frame : Frame) : Option (String × String) :=
  (frameTypes.find? fun (first, last, _) => first ≤ frame.type && frame.type ≤ last).map fun (_, _, _, _, packets, rules) => (packets, rules)

/-- Whether a column of the table has this letter. -/
def has (column : String) (letter : Char) : Bool :=
  column.toList.contains letter

/-- Whether a list of packets, as the table writes them, has this kind: `I`, `H`, `0` and `1`, each in its place, and `ih` where "Only a CONNECTION_CLOSE frame of type 0x1c can appear in Initial or Handshake packets" (see RFC 9000,
12.4). -/
def inPackets (packets : String) (type : Nat) : PacketKind → Bool
  | .initial => has packets 'I' || has packets 'i' && type == 0x1c
  | .handshake => has packets 'H' || has packets 'h' && type == 0x1c
  | .zeroRtt => has packets '0'
  | .oneRtt => has packets '1'

/-- spec 069 FR9: each rule here is the one of the table, for every frame that it has and every packet; that CONNECTION_CLOSE doesn't count toward bytes in flight says erratum 8240 (RFC 9000, 12.4). -/
theorem rules_are_the_table (frame : Frame) (kind : PacketKind) (packets rules : String) (is : frame.row = some (packets, rules)) :
    frame.isAllowed kind = inPackets packets frame.type kind ∧ frame.isEliciting = !has rules 'N' ∧ frame.isProbing = has rules 'P' ∧
      frame.isControlled = has rules 'F' ∧ (frame.isInFlight = !has rules 'C' ∨ ∃ one, frame = .connection_close one) := by
  cases frame with
  | ack frame =>
    cases counts : frame.ecn_counts <;> simp [row, type, frameTypes, counts] at is <;> obtain ⟨rfl, rfl⟩ := is <;> cases kind <;>
      simp only [isAllowed, inPackets, isEliciting, isProbing, isControlled, isInFlight, type, counts, Option.isSome_some, Option.isSome_none, ite_true, Bool.false_eq_true, ite_false] <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, .inl (by decide +kernel)⟩
  | connection_close frame =>
    cases about : frame.frame_type <;> simp [row, type, frameTypes, about] at is <;> obtain ⟨rfl, rfl⟩ := is <;> cases kind <;>
      simp only [isAllowed, inPackets, isEliciting, isProbing, isControlled, type, about, Option.isSome_some, Option.isSome_none, ite_true, Bool.false_eq_true, ite_false] <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, .inr ⟨_, rfl⟩⟩
  | datagram frame => simp [row, type, frameTypes] at is
  | _ =>
    simp [row, type, Frame.kind, frameTypes] at is; obtain ⟨rfl, rfl⟩ := is
    cases kind <;> simp only [isAllowed, inPackets, isEliciting, isProbing, isControlled, isInFlight, type, Frame.kind, Option.getD_some] <;>
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, .inl (by decide +kernel)⟩

end Frame

end Net.Quic
