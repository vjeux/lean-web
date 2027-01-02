import Net.Quic.Spaces

/-!
# Marks for congestion

A router can mark an IP packet instead of dropping it, when its sender says that it knows such marks: "ECN allows an endpoint to set an ECN-Capable Transport (ECT) codepoint in
the ECN field of an IP packet" (RFC 9000, 13.4). Some devices on the way break this, so a sender looks first whether the marks come through. This is the algorithm of RFC 9000, A.4,
and what it checks (RFC 9000, 13.4.2).
-/

namespace Net.Quic

/-- What the ECN field of an IP packet says. -/
inductive Codepoint where
  /-- The sender knows no marks. -/
  | notEct
  | ect0
  | ect1
  /-- A router has marked it: Congestion Experienced. -/
  | ce
deriving DecidableEq, Repr

/-- How many packets came with each of them, as an ACK frame says it. -/
structure EcnCount where
  ect0 : Nat := 0
  ect1 : Nat := 0
  ce : Nat := 0
deriving DecidableEq, Repr

/-- One more packet with this one: "On receiving an IP packet with an ECT(0), ECT(1), or ECN-CE codepoint, an ECN-enabled endpoint accesses the ECN field and increases the corresponding
ECT(0), ECT(1), or ECN-CE count" (RFC 9000, 13.4.1). -/
def EcnCount.add (own : EcnCount) : Codepoint → EcnCount
  | .notEct => own
  | .ect0 => { own with ect0 := own.ect0 + 1 }
  | .ect1 => { own with ect1 := own.ect1 + 1 }
  | .ce => { own with ce := own.ce + 1 }

/-- What is known of a path: "The path is assigned an ECN state that is one of "testing", "unknown", "failed", or "capable"" (RFC 9000, A.4). -/
inductive EcnState where
  | testing | unknown | failed | capable
deriving DecidableEq, Repr

/-- What an endpoint chooses about its marks. -/
structure EcnChoices where
  /-- Whether it marks what it sends. "If an endpoint does not implement ECN support or does not have access to received ECN fields, it does not report ECN counts for packets it
  receives" (RFC 9000, 13.4.1), which is for whoever reads the datagrams to say. -/
  isUsed : Bool := true
  /-- "On paths with a "testing" or "capable" state, the endpoint sends packets with an ECT marking -- ECT(0) by default" (see RFC 9000, A.4). "Implementations that use the ECT(1)
  codepoint need to perform ECN validation using the reported ECT(1) counts" (RFC 9000, 13.4.2), as is done here for both. -/
  codepoint : Codepoint := .ect0
  /-- How many packets are marked before one knows more: "If an endpoint has cause to expect that IP packets with an ECT codepoint might be dropped by a faulty network element, the
  endpoint could set an ECT codepoint for only the first ten outgoing packets on a path, or for a period of three PTOs (see Section 6.2 of [QUIC-RECOVERY])" (RFC 9000, 13.4.2). -/
  tested : Nat := 10
deriving DecidableEq, Repr

/-- What a sender knows of marks. The state is that of the path, and the counts go on from one path to the next: "ECN counts are maintained separately for each packet number space" (RFC
9000, 19.3.2), and "Each packet number space maintains separate acknowledgment state and separate ECN counts" (RFC 9000, 13.4.1). [RFC 9002: B.2/6] -/
structure Ecn where
  choices : EcnChoices := {}
  state : EcnState := .testing
  /-- How many packets were marked on this path, how many of those were acknowledged, and how many were lost. -/
  marked : Nat := 0
  acked : Nat := 0
  lost : Nat := 0
  /-- How many marks of a router came back from it. -/
  congested : Nat := 0
  /-- The counts of the last ACK frame that was right, and how many packets were sent with each codepoint. -/
  counts : PerSpace EcnCount := .same {}
  sent : PerSpace EcnCount := .same {}
deriving DecidableEq, Repr

namespace Ecn

/-- On another path everything is open again: "Each time an endpoint commences sending on a new network path, it determines whether the path supports ECN; see Section 13.4. If the path
supports ECN, the goal is to use ECN" (RFC 9000, A.4). "To start testing a path, the ECN state is set to "testing", and existing ECN counts are remembered as a baseline" (RFC 9000, A.4).
The same is for who looks again at one that has failed: "Endpoints might also periodically reassess a path that was determined to not support ECN" (RFC 9000, A.4), "Even if validation
fails, an endpoint MAY revalidate ECN for the same path at any later time in the connection" and "could continue to periodically attempt validation" (see RFC 9000, 13.4.2.2). [RFC 9000: 13.4.2/8] -/
def test (own : Ecn) : Ecn :=
  { own with state := .testing, marked := 0, acked := 0, lost := 0, congested := 0 }

/-- The codepoint for the next datagram: "* The endpoint sets an ECT(0) codepoint in the IP header of early outgoing packets sent on a new path to the peer [RFC8311]" (RFC 9000, 13.4.2), and
"otherwise, the endpoint sends unmarked packets" (see RFC 9000, A.4). [RFC 9000: 7/23] -/
def next (own : Ecn) : Codepoint :=
  if own.choices.isUsed && (own.state matches .testing | .capable) then own.choices.codepoint else .notEct

/-- Packets go out with this codepoint. "The testing period runs for a number of packets or a limited time, as determined by the endpoint" (RFC 9000, A.4), here for a number: "Section 13.4.2
suggests limiting this to ten packets or three times the PTO. After the testing period ends, the ECN state for the path becomes "unknown"" (RFC 9000, A.4). -/
def send (own : Ecn) (space : NumberSpace) (codepoint : Codepoint) : Ecn :=
  if codepoint = .notEct then own
  else
    let marked := own.marked + 1
    { own with
      marked, sent := own.sent.modify space (·.add codepoint)
      state := if own.state = .testing && own.choices.tested ≤ marked then .unknown else own.state }

/-- "If validation fails, then the endpoint MUST disable ECN. It stops setting the ECT codepoint in IP packets that it sends, assuming that either the network path or the peer does not support
ECN" (RFC 9000, 13.4.2.2). "If validation of ECN counts fails at any time, the ECN state for the affected path becomes "failed"" (RFC 9000, A.4). [RFC 9000: 13.4.2/2] -/
def fail (own : Ecn) : Ecn :=
  { own with state := .failed }

/-- Whether the counts of an ACK frame can be right. They are compared with those before, and with the codepoints of the packets that it newly acknowledges: "An endpoint that receives an ACK frame
with ECN counts therefore validates the counts before using them. It performs this validation by comparing newly received counts against those from the last successfully processed ACK frame. Any
increase in the ECN counts is validated based on the ECN markings that were applied to packets that are newly acknowledged in the ACK frame" (RFC 9000, 13.4.2.1). It is wrong

* without counts for a packet that was marked: "If an ACK frame newly acknowledges a packet that the endpoint sent with either the ECT(0) or ECT(1) codepoint set, ECN validation fails if the
  corresponding ECN counts are not present in the ACK frame" (RFC 9000, 13.4.2.1);
* with too few: "ECN validation also fails if the sum of the increase in ECT(0) and ECN-CE counts is less than the number of newly acknowledged packets that were originally sent with an ECT(0)
  marking. Similarly, ECN validation fails if the sum of the increases to ECT(1) and ECN-CE counts is less than the number of newly acknowledged packets sent with an ECT(1) marking" (RFC 9000,
  13.4.2.1);
* with too many: "ECN validation can fail if the received total count for either ECT(0) or ECT(1) exceeds the total number of packets sent with each corresponding ECT codepoint. In particular,
  validation will fail when an endpoint receives a non-zero ECN count corresponding to an ECT codepoint that it never applied" (RFC 9000, 13.4.2.1).

[RFC 9000: 13.4.2/2] -/
def isRight (own : Ecn) (space : NumberSpace) (acked : List Codepoint) (counts : Option EcnCount) : Bool :=
  let (ect0, ect1) := (acked.count .ect0, acked.count .ect1)
  match counts with
  | none => ect0 = 0 && ect1 = 0
  | some now =>
    let (before, sent) := (own.counts.get space, own.sent.get space)
    let more (own before : Nat) : Int := own - before
    ect0 ≤ more now.ect0 before.ect0 + more now.ce before.ce && ect1 ≤ more now.ect1 before.ect1 + more now.ce before.ce &&
      now.ect0 ≤ sent.ect0 && now.ect1 ≤ sent.ect1

/-- Packets with these codepoints were acknowledged by a frame with these counts, and whether that says that the network is congested. `isNewest` says that the frame has a larger largest number than
any before: "An endpoint MUST NOT fail ECN validation as a result of processing an ACK frame that does not increase the largest acknowledged packet number" (RFC 9000, 13.4.2.1), and its counts are
old.

"From the "unknown" state, successful validation of the ECN counts in an ACK frame (see Section 13.4.2.1) causes the ECN state for the path to become "capable", unless no marked packet has been
acknowledged" (RFC 9000, A.4). "An endpoint can also mark the ECN state for a path as "failed" if marked packets are all declared lost or if they are all ECN-CE marked" (RFC 9000, A.4). "Upon
successful validation, an endpoint MAY continue to set an ECT codepoint in subsequent packets it sends, with the expectation that the path is ECN capable. Network routing and path elements can change
mid-connection; an endpoint MUST disable ECN if validation later fails" (RFC 9000, 13.4.2.2). [RFC 9000: 7/24; 13.4/5; 19.3/5; RFC 9002: 7.1/1; B.2/7] -/
def hear (own : Ecn) (space : NumberSpace) (acked : List Codepoint) (counts : Option EcnCount) (isNewest : Bool) : Ecn × Bool :=
  if !isNewest || own.state = .failed then (own, false)
  else if !own.isRight space acked counts then (own.fail, false)
  else
    let marked := (acked.filter (· ≠ .notEct)).length
    let own := { own with acked := own.acked + marked }
    match counts with
    | none => (own, false)
    | some now =>
      let more := now.ce - (own.counts.get space).ce
      let own := { own with counts := own.counts.set space now, congested := own.congested + more }
      if own.state = .unknown && own.choices.tested ≤ own.marked && own.marked ≤ own.congested then (own.fail, 0 < more)
      else if own.state = .unknown && own.acked ≠ 0 then ({ own with state := .capable }, 0 < more)
      else (own, 0 < more)

/-- A marked packet was lost: "* The endpoint monitors whether all packets sent with an ECT codepoint are eventually deemed lost (Section 6 of [QUIC-RECOVERY]), indicating that ECN validation has
failed" (RFC 9000, 13.4.2). "If all packets marked with non-zero ECN codepoints are subsequently lost, it can disable marking on the assumption that the marking caused the loss" (RFC 9000,
13.4.2). -/
def lose (own : Ecn) (codepoint : Codepoint) : Ecn :=
  if codepoint = .notEct then own
  else
    let own := { own with lost := own.lost + 1 }
    if own.state = .unknown && own.acked = 0 && own.marked ≤ own.lost then own.fail else own

end Ecn

end Net.Quic
