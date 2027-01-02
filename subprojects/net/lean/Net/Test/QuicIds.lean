import Net.Quic.Acks
import Net.Quic.ConnectionIds
import Net.Test.Tls

/-!
# Tests of QUIC's acknowledgments and connection IDs

What an endpoint says of the packets that came, and when, and which IDs both ends may use.
-/

namespace Net.Test.QuicIds

open Net.Quic

open Compression (hex)

/-! ## Acknowledgments -/

/-- A set of numbers by its parts, the last one of each included. -/
def set (parts : List (Nat × Nat)) : Ranges :=
  parts.foldl (fun own (start, stop) => own.add start (stop + 1)) {}

/-- spec 069 FR9: the ranges of a frame, from what is written down: 20 and the two before it, a gap of 3 packets, 15 and 14, a gap of 1 packet, and 12 (RFC 9000, 19.3.1); read again, and refused when one would be below 0. -/
theorem ranges_of_a_frame :
    let frame (ranges : List AckRange) : AckFrame := { largest_acknowledged := 20, ack_delay := 0, first_ack_range := 2, ack_range := ranges }
    let written := AckFrame.of (set [(12, 12), (14, 15), (18, 20)]) 9 (some { ect0 := 1, ect1 := 2, ce := 3 })
    written = some { largest_acknowledged := 20, ack_delay := 9, first_ack_range := 2, ack_range := [{ gap := 1, ack_range_length := 1 }, { gap := 0, ack_range_length := 0 }]
                     ecn_counts := some { ect0_count := 1, ect1_count := 2, ecn_ce_count := 3 } } ∧
    (written.bind (·.ranges?)) = some [(18, 20), (14, 15), (12, 12)] ∧ (written.bind (·.counts)) = some { ect0 := 1, ect1 := 2, ce := 3 } ∧ (written.map (·.delay 3)) = some 72 ∧
    AckFrame.of {} 0 none = none ∧
    (frame [{ gap := 16, ack_range_length := 0 }]).ranges? = some [(18, 20), (0, 0)] ∧ (frame [{ gap := 16, ack_range_length := 1 }]).ranges? = none ∧ (frame [{ gap := 17, ack_range_length := 0 }]).ranges? = none ∧
    ({ frame [] with first_ack_range := 21 } : AckFrame).ranges? = none ∧ ({ frame [] with first_ack_range := 20 } : AckFrame).ranges? = some [(0, 20)] := by
  decide +kernel

/-- What came behind some packets: the number, whether it has to be acknowledged, and its mark; each at a time of its own, and an acknowledgment may wait for 25. -/
def behind (packets : List (Nat × Bool × Codepoint)) (own : Arrived := {}) : Arrived :=
  (packets.zipIdx.foldl (fun own ((number, isEliciting, mark), i) => own.take {} number isEliciting mark 25 (1000 + 10 * i)) own)

/-- spec 069 FR9: when an ACK frame has to be out (RFC 9000, 13.2.1 and 13.2.2): after the delay for one packet, at once for the second one, for one that is late or behind a gap, and for a marked one; and never for packets that don't have to be acknowledged. -/
theorem times_of_acknowledgments :
    let eliciting (number : Nat) : Nat × Bool × Codepoint := (number, true, .notEct)
    let quiet (number : Nat) : Nat × Bool × Codepoint := (number, false, .notEct)
    (behind [eliciting 0]).deadline = some 1025 ∧ (behind [eliciting 0, eliciting 1]).deadline = some 1010 ∧ (behind [(0, true, .ce)]).deadline = some 1000 ∧
    (behind [quiet 0, quiet 5]).deadline = none ∧ !(behind [quiet 0]).isOwed ∧ (behind [quiet 0, eliciting 1, quiet 3]).deadline = some 1035 ∧
    (behind [eliciting 2] (behind [eliciting 5]).sent).deadline = some 1000 ∧ (behind [eliciting 7] (behind [eliciting 5]).sent).deadline = some 1000 ∧ (behind [eliciting 7] (behind [eliciting 5, quiet 6]).sent).deadline = some 1025 ∧
    (behind [eliciting 0, eliciting 1]).sent.deadline = none := by
  decide +kernel

/-- What an ACK frame says with room for so many ranges, at the time 1430: the largest number, the delay, the ranges and the marks. -/
def says (own : Arrived) (ranges : Nat) : Option (Nat × Nat × Option (List (Nat × Nat)) × Option EcnCount) :=
  (own.frame? 3 true ranges 1430).map fun frame => (frame.largest_acknowledged.value, frame.ack_delay.value, frame.ranges?, frame.counts)

/-- spec 069 FR9: what the frame says (RFC 9000, 13.2.3 to 13.2.5): the largest number always, how long ago it came in units of the exponent, the marks when we can see them, and no range that the peer has heard of; with little room the smallest numbers are left out. -/
def frames_that_acknowledge : Bool :=
    let own := behind [(0, true, .ect0), (1, true, .ect0), (4, true, .ce), (7, false, .ect1)]
    
    says own 9 == some (7, 50, some [(7, 7), (4, 4), (0, 1)], some { ect0 := 2, ect1 := 1, ce := 1 }) && says own 2 == some (7, 50, some [(7, 7), (4, 4)], some { ect0 := 2, ect1 := 1, ce := 1 }) &&
    -- One that waited 400 for its keys, which the delay has in it and the deadline has not (RFC 9000, 13.2.5).
    (let late := ({} : Arrived).take {} 3 true .notEct 25 1000 600; says late 9 == some (3, 103, some [(3, 3)], none) && late.deadline == some 1025) &&
    says (own.forget 4) 9 == some (7, 50, some [(7, 7)], some { ect0 := 2, ect1 := 1, ce := 1 }) && says (own.forget 7) 0 == some (7, 50, some [(7, 7)], some { ect0 := 2, ect1 := 1, ce := 1 }) &&
    (own.frame? 3 false 9 1030).any (·.ecn_counts.isNone) && says {} 9 == none &&
    [0, 1, 2, 4, 7, 8].map own.isDuplicate == [true, true, false, true, true, false]

#guard frames_that_acknowledge

/-- spec 069 FR9: with a gap behind each number only so many ranges stay, and below them every number counts as one that came (RFC 9000, 13.2.3; RFC 9000, 12.3). -/
def numbers_with_many_gaps : Bool :=
  let own := behind ((List.range 400).map fun i => (2 * i, true, .notEct))
  own.seen.parts.length == 256 && own.pending.parts.length == 32 && own.isDuplicate 101 && !own.isDuplicate 797 && own.isDuplicate 798 && (own.frame? 0 false 32 9999).any (fun frame => frame.ack_range.length == 31)

#guard numbers_with_many_gaps

/-! ## Connection IDs -/

/-- The code of an error, and what is there without one. -/
def code {α : Type} : Except Nat α → Option Nat
  | .error code => some code
  | .ok _ => none

/-- An ID and a token that are easy to tell. -/
def id (number : Nat) (size : Nat := 8) : Bytes := ⟨Array.replicate size number.toUInt8⟩
def token (number : Nat) : Bytes := id (100 + number) 16

/-- Our IDs with as many as the peer may have. -/
def given (limit : Nat) : Option OwnIds :=
  (List.range 9).foldlM (fun own i => if own.missing = 0 then some own else own.issue (id (i + 1)) (token (i + 1))) { OwnIds.start (id 0) with limit }

/-- spec 069 FR9: how many IDs the peer gets, each once and with the next number, another one for each that it retires, and none when ours have no byte (RFC 9000, 5.1.1); what it may not retire (RFC 9000, 19.16). -/
theorem ids_that_we_give :
    let numbers (own : Option OwnIds) := own.map fun own => own.all.map (·.sequence)
    numbers (given 2) = some [0, 1] ∧ numbers (given 9) = some [0, 1, 2, 3] ∧ ((given 2).bind (·.issue (id 1) (token 9))) = none ∧ ((given 2).bind (·.issue (id 9) (token 1))) = none ∧ ((given 2).bind (·.issue (id 9 21) (token 9))) = none ∧
    (OwnIds.start .empty).missing = 0 ∧ (OwnIds.start .empty).issue (id 1) (token 1) = none ∧
    ((given 2).map fun own => (code (own.retire 2 (id 0)), code (own.retire 1 (id 1)), code ({ own with choices := { refusesRetiringItself := false } }.retire 1 (id 1)), code ((OwnIds.start .empty).retire 0 .empty))) = some (some 0x0a, some 0x0a, none, some 0x0a) ∧
    ((given 2).bind fun own => (own.retire 1 (id 0)).toOption).map (fun own => (own.missing, own.has (id 1), own.has (id 0), (own.retire 1 (id 0)).toOption.isSome)) = some (1, false, true, true) ∧
    ((given 2).map fun own => (own.replace.missing, own.replace.replace.retirePriorTo, own.replace.has (id 0))) = some (2, 2, true) := by
  decide +kernel

/-- spec 069 FR9: the frames with our IDs, a lost one again with the same number, and those that ask the peer to retire the others (RFC 9000, 13.3; RFC 9000, 19.15). -/
theorem frames_with_our_ids :
    let taken (own : OwnIds) := (own.takeNew.map fun (frame, own) => (frame.sequence_number.value, frame.retire_prior_to.value, frame.connection_id == id frame.sequence_number.value, own))
    let shown (own : Option OwnIds) := (own.bind taken).map fun (sequence, prior, isIt, _) => (sequence, prior, isIt)
    let first := (given 3).bind taken
    let second := first.bind fun (_, _, _, own) => taken own
    let behind := second.map fun (_, _, _, own) => own
    shown (given 3) = some (1, 0, true) ∧ shown (first.map (·.2.2.2)) = some (2, 0, true) ∧ shown behind = none ∧ shown (behind.map (·.lost 1)) = some (1, 0, true) ∧
    shown (behind.bind fun own => own.replace.issue (id 3) (token 3)) = some (3, 3, true) := by
  decide +kernel

/-- A NEW_CONNECTION_ID frame. -/
def new (sequence prior : Nat) (own : Nat := sequence) (secret : Nat := own) : NewConnectionIdFrame :=
  { sequence_number := .of sequence, retire_prior_to := .of prior, connection_id := id own, stateless_reset_token := token secret }

/-- What we know of the peer's IDs behind some frames, or the code of the error. -/
def heard (limit : Nat) (frames : List NewConnectionIdFrame) (choices : IdChoices := {}) : Except Nat (List (Nat × Option Nat) × List (Nat × Bool)) :=
  (frames.foldlM TheirIds.hear (.start (id 0) limit none choices)).map fun own => (own.all.map fun one => (one.sequence, one.path), own.retiring)

/-- spec 069 FR9: the peer's IDs: the same frame twice is one, too many are an error, and a `Retire Prior To` takes those before away, before the new one counts, and gives their path another one; an ID that comes too late is retired at once, and once (RFC 9000, 5.1.1, 5.1.2 and 19.15). -/
def ids_of_the_peer : Bool :=
    (heard 3 [new 1 0, new 2 0, new 1 0]).toOption == some ([(0, some 0), (1, none), (2, none)], []) && code (heard 2 [new 1 0, new 2 0]) == some 0x09 &&
    (heard 2 [new 1 0, new 2 2]).toOption == some ([(2, some 0)], [(0, true), (1, true)]) && (heard 2 [new 3 2, new 1 1, new 1 1]).toOption == some ([(3, some 0)], [(0, true), (1, true)]) &&
    (heard 2 [new 3 2, new 4 1]).toOption == some ([(3, some 0), (4, none)], [(0, true)]) &&
    code (heard 2 [new 1 2]) == some 0x07 && code (heard 3 [new 1 0, new 1 0 5]) == some 0x0a && code (heard 3 [new 1 0, new 2 0 1]) == some 0x0a && code (heard 3 [new 1 0, new 1 0 1 7]) == some 0x0a &&
    (heard 3 [new 1 0, new 1 0 5] { refusesRepeats := false }).toOption == some ([(0, some 0), (1, none)], []) &&
    code (TheirIds.hear (.start .empty 2) (new 1 0)) == some 0x0a && code (heard 2 ((List.range 8).map fun i => new (2 * i + 2) (2 * i + 2))) == some 0x09

#guard ids_of_the_peer

/-- spec 069 FR9: an ID is for one path; one that is left is retired, its frame goes out again when it was lost, and nothing is retired twice or when IDs have no byte (RFC 9000, 5.1.2; RFC 9000, 13.3). -/
def ids_of_paths : Bool :=
  match ([new 1 0, new 2 0].foldlM TheirIds.hear (.start (id 0) 3)).toOption with
  | none => false
  | some own =>
    let moved := ((own.pick 1).getD own).leave 0
    let (number, sent) := (moved.takeRetired).getD (99, moved)
    own.on 0 == some (id 0) && own.on 1 == none && ((own.pick 1).bind (·.on 1)) == some (id 1) && moved.on 0 == none && moved.on 1 == some (id 1) && number == 0 && sent.takeRetired.isNone &&
    ((sent.lost 0).takeRetired.map (·.1)) == some 0 && (sent.acked 0).retiring.isEmpty && (((sent.acked 0).lost 0).takeRetired).isNone && ((sent.acked 0).retire 0) == sent.acked 0 &&
    (((moved.pick 2).bind (·.pick 3)).isNone) && ((TheirIds.start .empty 2).pick 7).isSome && ((TheirIds.start .empty 2).retire 0).retiring.isEmpty

#guard ids_of_paths

/-- spec 069 FR9: an ID without a byte serves for every path, and so does the token of a stateless reset that belongs to it; any other ID and its token only count on their own path (RFC 9000, 5.1.1 and 10.3.1). -/
def ids_without_a_byte : Bool :=
  let (nameless, named) := (TheirIds.start .empty 2 (some (token 0)), TheirIds.start (id 0) 2 (some (token 0)))
  [0, 1].all (fun path => nameless.on path == some .empty && nameless.isReset (token 0) path && !nameless.isReset (token 1) path) &&
    named.on 0 == some (id 0) && named.on 1 == none && named.isReset (token 0) 0 && !named.isReset (token 0) 1 && !(TheirIds.start .empty 2).isReset (Crypto.zeros 16) 0

#guard ids_without_a_byte

end Net.Test.QuicIds
