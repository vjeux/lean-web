import Net.Quic.Paths
import Net.Test.Tls

/-!
# Tests of QUIC's paths

Which datagrams may go where, and what a path has to prove.
-/

namespace Net.Test.QuicPaths

open Net.Quic

open Compression (hex)

/-- Eight bytes of a challenge. -/
def data (n : UInt8) : Bytes := ⟨Array.replicate 8 n⟩

/-! ## How large -/

/-- Look for the size of a path that takes `real` bytes, with the sizes of all probes: each one that is too large is lost three times. -/
def search (real : Nat) : Nat → SizeSearch → List Nat → Nat × List Nat
  | 0, own, sizes => (own.size, sizes)
  | fuel + 1, own, sizes => match own.wanted with
    | none => (own.size, sizes)
    | some size =>
      let own := own.sent size
      search real fuel (if size ≤ real then own.acked size else own.gone size 3) (sizes ++ [size])

/-- spec 069 FR9: on a path with room for everything one probe is enough; on others the size is found to 8 bytes, and never one that the path does not take; and when nothing larger than 1,200 bytes comes, or the peer takes no more, it stays there (RFC 9000, 14.2 and 14.3). -/
theorem sizes_that_are_found :
    search 1452 50 (.start {} 65527) [] = (1452, [1452]) ∧ (search 1452 50 (.start {} 1300) []).1 = 1300 ∧ search 1452 50 (.start {} 1200) [] = (1200, []) ∧ (SizeSearch.start { mostDatagram := 1200 } 65527).wanted = none ∧
    [1200, 1207, 1228, 1280, 1400, 1451].all (fun real => let (size, sizes) := search real 50 (.start {} 65527) []; size ≤ real && real < size + 8 && sizes.length ≤ 24) := by
  decide +kernel

/-- spec 069 FR9: an ICMP message lowers the size when it quotes one of our packets, never below 1,200 bytes, and never raises it (RFC 9000, 14.2.1). -/
theorem sizes_from_icmp :
    let own : SizeSearch := { size := 1400, most := 1452 }
    own.tooLarge 1300 true = { size := 1300, most := 1300, lost := 1 } ∧ own.tooLarge 1300 false = own ∧ own.tooLarge 1100 true = own ∧ own.tooLarge 1500 true = own ∧ (own.sent 1430).tooLarge 1420 true = { size := 1400, most := 1420, lost := 1 } := by
  decide +kernel

/-! ## The limit before a proof -/

/-- spec 069 FR9: to a place that nobody has looked at go at most three times as many bytes as came from there, and a datagram is made larger only where it has room (RFC 9000, 8 and 8.2). -/
theorem limit_of_a_new_path :
    let own : Path := { id := 1 }
    own.hasRoom 1 = false ∧ (own.came 100).room = some 300 ∧ ((own.came 100).went 250).hasRoom 50 = true ∧ ((own.came 100).went 250).hasRoom 51 = false ∧ (own.came 399).expandsTo = 0 ∧ (own.came 400).expandsTo = 1200 ∧ (own.free 5).room = none := by
  decide +kernel

/-- A connection with two paths, of which the second one is new. -/
def two (isServer : Bool) (choices : PathChoices := {}) : Paths :=
  ((Paths.start choices isServer 1).update 0 (·.free 0)).add 1 false 1

/-- spec 069 FR9: the peer comes from another place: packets go there, both places have to prove themselves, and the answer may come on any path; a small datagram has to be followed by a large one (RFC 9000, 8.2.3, 9.3 and 9.3.3). -/
def proof_of_a_path : Bool :=
  let moved := (two true).follow 1 50000 1000
  let asked := (moved.update 1 (·.challenge (data 1) 300 1000)).update 0 (·.challenge (data 2) 1200 1000)
  match asked.respond (data 1) 50000 2000, asked.respond (data 2) 50000 2000, asked.respond (data 3) 50000 2000, { asked with choices := { refusesWrongResponses := true } }.respond (data 3) 50000 2000 with
  | .ok (one, small), .ok (zero, _), .ok (none, same), .error code =>
    one == some (1, 1000) && zero == some (0, 1000) && same == asked && code == 0x0a && moved.active == 1 && moved.before == some 0 && moved.now.challengeAt == some 1000 && (moved.path? 0).any (·.challengeAt == some 1000) &&
    small.now.room.isNone && !small.now.isWide && small.now.challengeAt == some 2000 &&
    (match (small.update 1 (·.challenge (data 4) 1200 2000)).respond (data 4) 50000 3000 with | .ok (some (1, 1000), wide) => wide.now.isWide && wide.now.challengeAt.isNone && wide.now.challenges.isEmpty && wide.now.validation == .proved 3000 | _ => false)
  | _, _, _, _ => false

#guard proof_of_a_path

/-- spec 069 FR9: without an answer the challenge goes out again after 1, 2 and 4 times the time of a probe, and after three times the longer of the two times the proof has failed: packets go back to the place before; and when there is none that is known, the connection is over (RFC 9000, 8.2.4, 9.3.2 and 9.4). A place from which too few bytes came waits for more. -/
def proof_that_fails : Bool :=
  let moved := (two true).follow 1 50000 0
  let again := moved.update 1 fun path => ((path.challenge (data 1) 1200 0).challenge (data 2) 1200 999000)
  let (isThere, back) := again.expire 2997000
  let (isThere', lost) := { again with before := none }.expire 2997000
  (RoundTrips.start).probe == 999000 && (moved.update 1 (·.challenge (data 1) 1200 0)).now.challengeAt == some 999000 && again.now.challengeAt == some 2997000 && moved.deadline == some 0 &&
    (moved.update 0 fun path => { path with challengeAt := none }).deadline == some 2997000 && ((moved.update 0 fun path => { path with challengeAt := none }).update 1 (·.came 22)).deadline == some 0 &&
    (again.expire 2996999).2 == again && isThere && back.active == 0 && (back.path? 1).any (·.validation == .failed) && !isThere' && lost.active == 1 &&
    -- A longer round trip on the path that is used makes the time longer.
    (((two true).follow 1 2000000 0).path? 1).any (·.validation == .waiting 6000000) &&
    -- And so does the answer to a first small challenge, for the second one.
    (match (moved.update 1 (·.challenge (data 1) 300 0)).respond (data 1) 50000 800000 with | .ok (some (1, 800000), next) => next.now.validation == .waiting (800000 + 3 * 2400000) && next.now.challengeAt == some 800000 | _ => false)

#guard proof_that_fails

/-- spec 069 FR9: when a challenge goes out again, which is never sooner than a probe would (RFC 9000, 9.4). Where a round trip takes 1.5 seconds on the path that is used, it is the time of a probe there; where it takes 20 ms, it is that of an Initial packet, for nobody knows the new path (RFC 9000, 8.2.1); and behind a first answer, the longer one of that and of what this answer says. So it is on the new path and on the one before, and each later one waits twice as long. -/
def challenges_that_go_out_again : Bool :=
  let probe (trip : Nat) : Nat := ({ smoothed_rtt := trip, rttvar := 0 } : RoundTrips).probe
  let times (own : Paths) (id start : Nat) : List (Option Nat) :=
    let first := own.update id (·.challenge (data 1) 1200 start)
    let second := first.update id (·.challenge (data 2) 1200 start)
    [first, second].map fun own => ((own.path? id).bind (·.challengeAt)).map (· - start)
  let answered (trip took : Nat) : List (Option Nat) := match (((two true).follow 1 (probe trip) 0).update 1 (·.challenge (data 1) 300 0)).respond (data 1) (probe trip) took with
    | .ok (_, next) => times next 1 took
    | .error _ => []
  probe 1500000 = 1501000 && probe 20000 = 21000 &&
    [0, 1].all (fun id => times ((two true).follow 1 (probe 1500000) 0) id 0 == [some 1501000, some 3002000] && times ((two true).follow 1 (probe 20000) 0) id 0 == [some 999000, some 1998000]) &&
    answered 20000 1500000 == [some 4500000, some 9000000] && answered 1500000 20000 == [some 1501000, some 3002000] && answered 20000 20000 == [some 999000, some 1998000]

#guard challenges_that_go_out_again

/-- spec 069 FR9: packets that come from a third place: the first one is still where packets go back to, and both others go on with their proofs, but that of a place which was only probed ends; and a place that was proved a short time ago needs no proof when somebody wants that (RFC 9000, 9.3). -/
def paths_that_change_again : Bool :=
  let third := ((two true).follow 1 50000 0).add 2 false 1 |>.follow 2 50000 10
  let probed := ((two true).add 3 false 1).update 3 (·.prove 50000 0) |>.follow 1 50000 10
  let trusted := { two true { trustedFor := 1000 } with active := 0 }.update 1 (·.free 500) |>.follow 1 50000 900
  (third.path? 1).any (·.validation == .waiting 2997000) && (third.path? 0).any (·.validation == .waiting 2997000) && (probed.path? 3).any (fun path => path.validation == .unknown && path.challengeAt.isNone) && third.before == some 0 && third.active == 2 && third.now.room == some 0 && trusted.now.room.isNone && trusted.now.challengeAt.isNone &&
    ((two true).update 1 (·.free 500) |>.follow 1 50000 900).now.challengeAt == some 900 && (two true).follow 0 1 1 == two true

#guard paths_that_change_again

/-- spec 069 FR9: a client that asks at once for the address of its server and for the one that the server prefers goes to the preferred one when that has answered, and to the other one only once it is known that the first hasn't; the other proof ends then (RFC 9000, 9.6.3). -/
def two_goals_at_once : Bool :=
  let goal (isPreferred : Bool) (path : Path) : Path := { path with isGoal := true, isPreferred }.prove 50000 0
  let both := (((Paths.start {} false 1).add 1 true 1).add 2 true 1 |>.update 1 (goal false)).update 2 (goal true)
  let plain := both.update 1 (·.free 10)
  let given (path : Path) : Path := { path with validation := .failed }
  both.goal? == none && plain.goal? == none && (plain.update 2 (·.free 20)).goal? == some 2 && (both.update 2 (·.free 20)).goal? == some 2 && (plain.update 2 given).goal? == some 1 &&
    (let there := (both.update 2 (·.free 20)).reach 2; there.active == 2 && there.goal? == none && (there.path? 1).any (fun path => !path.isGoal && path.validation == .unknown && path.challengeAt.isNone))

#guard two_goals_at_once

/-- spec 069 FR9: each challenge is answered once, on its path, and nobody makes us keep more than eight answers (RFC 9000, 8.2.2). -/
def answers_to_challenges : Bool :=
  let own := (List.range 10).foldl (fun own n => own.ask (data n.toUInt8)) ({ id := 0 } : Path)
  own.responses.length == 8 && (own.takeResponse).any (fun (first, own) => first == data 0 && own.responses.length == 7) && ({ id := 0 } : Path).takeResponse.isNone

#guard answers_to_challenges

/-! ## The spin bit -/

/-- spec 069 FR9: a server gives back the bit of the newest packet, and a client its opposite; older packets change nothing; and a path without it has random bits, which is one in 16 of them by chance (RFC 9000, 17.4). -/
theorem spin_bits :
    let own : Path := { id := 0, spins := true }
    (own.turn true 5 true).spinBit = true ∧ (own.turn false 5 true).spinBit = false ∧ (own.turn false 5 false).spinBit = true ∧ ((own.turn true 5 true).turn true 4 false).spinBit = true ∧
    ((own.turn true 5 true).turn true 6 false).spinBit = false ∧ ({ own with spins := false }.turn true 5 true).spinBit = false ∧ { own with spins := false, still := true }.spinBit = true ∧ (own.turn true 5 true).rename.spinBit = false ∧
    ((List.range 256).filter fun n => (Paths.start {} false n.toUInt8).now.still).length = 128 ∧
    ((List.range 256).filter fun n => !(Paths.start {} false n.toUInt8).now.spins).length = 16 ∧ (Paths.start { spins := false } false 1).now.spins = false := by
  decide +kernel

end Net.Test.QuicPaths
