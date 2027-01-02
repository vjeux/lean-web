import Codecs.Opus.Decode

/-!
# Tests of the decoder of Opus

Short packets, with what gcc 14.4.1 makes of the program of RFC 6716 with the changes of RFC 8251 (`-O2 -ffp-contract=off`, on Jan 2 2027). The examples of both texts have more than a thousand
others, and the suite `codecs/examples` runs them.
-/

namespace Codecs.Opus.DecodeTest

/-- 20 ms of CELT in the full band, 20 ms of SILK in a wide one, and 10 ms in a narrow band and 5 ms in two channels of CELT. -/
def celt : ByteArray := ⟨#[0xf8, 0xff, 0x00, 0xaa, 0x55, 0xaa, 0x55, 0xaa, 0x55]⟩
def silk : ByteArray := ⟨#[0x08, 0xaa, 0x55, 0xaa, 0x55, 0xaa]⟩
def both : ByteArray := ⟨#[0xe4, 0xff, 0x12, 0xaa, 0x55]⟩

/-- How a packet ended, the state of the range decoder, and of the first channel how many samples there are, the first eight, the one in the middle and the last. -/
def shown (d : Decoded (State × Option Samples) Error) : End Error × Option UInt32 × Nat × List Int :=
  let samples : Array Int := match d.output.2 with
    | some { data := .whole _ channels, .. } => channels.getD 0 #[]
    | _ => #[]
  (d.ended, finalRange d.output.1, samples.size, (samples.extract 0 8).toList ++ [samples.getD (samples.size / 2) 0, samples.getD (samples.size - 1) 0])

/-- Decode packets one after the other; one without bytes is lost, and had 20 ms. -/
def run (rate channels : Nat) (packets : List ByteArray) : List (End Error × Option UInt32 × Nat × List Int) := match start rate channels with
  | .error why => [(.error why, none, 0, [])]
  | .ok s => go s packets
where
  go (s : State) : List ByteArray → List (End Error × Option UInt32 × Nat × List Int)
    | [] => []
    | packet :: rest =>
      let d := if packet.size = 0 then concealWhole (rate / 50) s else decodeWhole packet s
      shown d :: go d.output.1 rest

/-- spec 068 FR11: both parts of the codec give what the program in C gives, and so does what stands in the place of a packet that is lost. -/
def packets_decode : Bool :=
  run 48000 1 [celt, .empty] == [
    (.done, some 0x17b68c00, 960, [0, -1, -5, -12, -25, -45, -73, -109, -3132, 3625]),
    (.done, some 0, 960, [4503, 5236, 5797, 6170, 6353, 6348, 6168, 5828, 3036, -197])] &&
  run 48000 1 [silk, silk] == [
    (.done, some 0x0c76c0e0, 960, [0, 0, 0, 0, 0, 0, 0, 0, 1363, 29686]),
    (.done, some 0x0c76c0e0, 960, [27852, 25785, 23503, 20889, 17648, 12981, 6426, -1988, 20705, 28604])] &&
  run 48000 2 [both] == [(.done, some 0x12aa8500, 120, [0, 0, 0, 0, 1, 1, 2, 2, -3, -436])]
#guard packets_decode

/-- spec 068 FR11: a packet is divided by its first byte and by what stands behind it. One that says its own length can have something behind it. -/
def packets_are_divided : Bool :=
  let of (packet : List UInt8) (isDelimited : Bool := false) := (framesOf ⟨packet.toArray⟩ isDelimited).toOption.map fun own =>
    (own.mode, own.bandwidth, own.samples, own.channels, own.used, own.frames.map (·.toList))
  of [0x08, 1, 2] == some (.silk, 0, 960, 1, 3, [[1, 2]]) && of [0xfd, 1, 2] == some (.celt, 4, 960, 2, 3, [[1], [2]]) &&
  of [0x62, 1, 2, 3] == some (.hybrid, 3, 480, 1, 4, [[2], [3]]) && of [0x03, 0x42, 1, 5, 6, 9] == some (.silk, 0, 480, 1, 5, [[5], [6]]) &&
  of [0x08, 1, 2, 3] true == some (.silk, 0, 960, 1, 3, [[2]]) && of [0xfd, 1, 1, 2, 7] true == some (.celt, 4, 960, 2, 4, [[1], [2]]) && of [0x01, 1, 2, 3] == none
#guard packets_are_divided

/-- spec 068 FR11: two streams in a packet are three channels here, the first two of them together, and a channel that none of them has is silent (RFC 7845 §5.1.1). -/
def channels_are_mapped : Bool :=
  -- The first stream says its own length, the second one is the packet of above.
  let packet : ByteArray := ⟨#[0xe4, 4, 0xff, 0x12, 0xaa, 0x55]⟩ ++ both
  let all := (start 48000 4 (some { streams := 2, coupled := 1, «mapping» := ⟨#[2, 0, 255, 1]⟩ })).toOption.bind fun s => (decodeWhole packet s).output.2
  let alone := (start 48000 2).toOption.bind fun s => (decodeWhole both s).output.2
  let mono := (start 48000 1).toOption.bind fun s => (decodeWhole both s).output.2
  match all, alone, mono with
  | some { data := .whole _ all, .. }, some { data := .whole _ alone, .. }, some { data := .whole _ mono, .. } =>
    all.size == 4 && all[0]? == mono[0]? && all[1]? == alone[0]? && all[2]? == some (Array.replicate 120 0) && all[3]? == alone[1]? && alone[0]? != alone[1]?
  | _, _, _ => false
#guard channels_are_mapped

/-- spec 068 FR11: a packet of SILK can have what the one before it had, and that stands in its place when it is lost (RFC 6716 §4.2.5). -/
def lost_packets_come_back : Bool := match start 48000 1 with
  | .error _ => false
  | .ok s =>
    -- The flag of §4.2.3 is the second bit of the first byte behind the one that says what the packet is.
    let own : ByteArray := ⟨#[0x08, 0xea, 0x55, 0xaa, 0x55, 0xaa, 0x12, 0x34]⟩
    let (lost, back) := (shown (concealWhole 960 s), shown (decodeWhole own s true (some 960)))
    lost.1 == .done && back.1 == .done && back.2.2.1 == 960 && lost.2.2.2.all (· == 0) && back.2.2.2.any (· != 0)
#guard lost_packets_come_back

/-- spec 068 FR16: what is no packet has an end with a name, and the state goes on behind it. Padding can make a packet of any size, so there is a limit. -/
def errors_have_names : Bool :=
  (run 48000 1 [⟨#[0x03, 0x00]⟩, celt]).map (·.1) == [.error (.refused (-4)), .done] &&
  (start 44100 1 matches .error (.refused (-1))) && (start 48000 3 matches .error (.refused (-1))) &&
  (start 48000 2 (some { streams := 1, coupled := 1, «mapping» := ⟨#[0]⟩ }) matches .error (.refused (-1))) &&
  (framesOf .empty matches .error (.refused (-4))) &&
  match start 48000 1 (limits := { packet := 8 }) with
  | .ok s => (decode celt s).ended == .limit "packet" && (decode silk s).ended == .done
  | .error _ => false
#guard errors_have_names

end Codecs.Opus.DecodeTest
