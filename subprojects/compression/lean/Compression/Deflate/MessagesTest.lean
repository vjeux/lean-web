import Compression.Deflate.Send
import Compression.Gen.Deflate.MessageExamples
import Compression.Test

/-!
# Tests of the messages of WebSocket

The payloads are the examples of RFC 7692 §7.2.3, or written bit for bit.
-/

namespace Compression.Deflate.MessagesTest

/-- What some messages after each other decode to, and how each one ends. -/
def read (payloads : List ByteArray) (agreement : Agreement := {}) : List (ByteArray × End Error) :=
  (messages {} .standard agreement .empty payloads).map fun d => (d.output, d.ended)

/-- spec 062 FR12: each message of RFC 7692 §7.2.3 is "Hello", but for the last, which is empty: in one block; in the last block
of a stream, after which the next one follows at the next byte; in a block without compression; and in two blocks. -/
theorem messages_of_the_standard :
    let hello := "Hello".toUTF8
    read [⟨#[0xF2, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00]⟩, ⟨#[0xF3, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00, 0x00]⟩,
      ⟨#[0x00, 0x05, 0x00, 0xFA, 0xFF, 0x48, 0x65, 0x6C, 0x6C, 0x6F, 0x00]⟩,
      ⟨#[0xF2, 0x48, 0x05, 0x00, 0x00, 0x00, 0xFF, 0xFF, 0xCA, 0xC9, 0xC9, 0x07, 0x00]⟩, ⟨#[0x00]⟩] =
      [(hello, .done), (hello, .done), (hello, .done), (hello, .done), (.empty, .done)] := by
  decide +kernel

/-- spec 062 FR12: the frames that §7.2.3 draws. The first byte has FIN, RSV1 and the opcode of a text, the second one how many bytes follow, which
are the payload: 11 in the example of §7.2.3.3 (erratum 8099). The payload of a message in two frames is that of both. -/
theorem frames_of_the_standard :
    let payload (frame : ByteArray) : Option ByteArray :=
      if frame.size = 2 + frame[1]!.toNat then some (frame.extract 2 frame.size) else none
    let decoded (payload : Option ByteArray) := payload.map fun p => ((message p).output, (message p).ended)
    let hello := some ("Hello".toUTF8, End.done)
    decoded (payload Gen.Deflate.MessageExamples.helloFrame) = hello ∧ decoded (payload Gen.Deflate.MessageExamples.storedFrame) = hello ∧
    decoded (do return (← payload Gen.Deflate.MessageExamples.firstFragment) ++ (← payload Gen.Deflate.MessageExamples.secondFragment)) =
      hello := by
  decide +kernel

/-- spec 062 FR12: the second "Hello" of RFC 7692 §7.2.3.2 is a copy of the first one, which is there when the window is taken
over and is not there otherwise. -/
theorem messages_take_over_the_window :
    let hello := "Hello".toUTF8
    let messages : List ByteArray := [⟨#[0xF2, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00]⟩, Gen.Deflate.MessageExamples.again]
    read messages = [(hello, .done), (hello, .done)] ∧
    read messages { noTakeover := true } = [(hello, .done), ("H".toUTF8, .error .distanceTooFar)] := by
  decide +kernel

/-- 300 bytes in a block without compression, and then three of them again, from a distance of 257 or of 256. -/
def far (isFarther : Bool) : List ByteArray :=
  let bytes : ByteArray := ⟨(Array.range 300).map (·.toUInt8)⟩
  let distance := if isFarther then [(1, 5), (0, 7)] else [(30, 5), (63, 6)]
  -- The codes come with their first bit as the lowest one: 257 for a length of 3, a distance, and 256 for the end.
  [⟨#[0x00, 0x2C, 0x01, 0xD3, 0xFE]⟩ ++ bytes ++ ⟨#[0x00]⟩, Test.stream ([(2, 3), (64, 7)] ++ distance ++ [(0, 7), (0, 3)])]

/-- spec 062 FR12: a window of 2^8 bytes reaches 256 bytes back and no farther, into the message before and into this one. -/
def messages_keep_to_the_window : Bool :=
  let window (isFarther : Bool) (bits : Nat) := (read (far isFarther) { windowBits := bits }).map fun (o, e) => (o.size, e)
  window false 8 == [(300, .done), (3, .done)] && window true 8 == [(300, .done), (0, .error .distanceTooFar)] &&
  window true 9 == [(300, .done), (3, .done)] &&
  Agreement.next { windowBits := 8 } .empty (message (far true)[0]!).output == ⟨(Array.range 256).map fun i => (i + 44).toUInt8⟩

#guard messages_keep_to_the_window

/-- spec 062 FR12: a payload that ends inside of a block is no message, nor is one whose blocks end before it with bits that
begin no other one. -/
theorem messages_end_with_their_blocks :
    (message ⟨#[0xF2, 0x48, 0xCD]⟩).ended = .needsInput ∧ (message .empty).ended ≠ .done ∧
    (message ⟨#[0xF2, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x18]⟩).ended = .error .reservedBlockType := by
  decide +kernel

/-- spec 062 FR12: "Even when only part of the payload is available" (§7.2.1): a message in fragments is that of all of them in their order, with the four octets behind the last one only, and after the window of the one before it. It is a whole one when its last
block ends where it does, and `used` has the four octets with it. -/
theorem messages_in_fragments :
    let hello := "Hello".toUTF8
    let read (fragments : List ByteArray) (window : ByteArray := .empty) := let d := message.ofFragments fragments (window := window); (d.output, d.used, d.ended)
    read [⟨#[0xF2, 0x48, 0xCD]⟩, ⟨#[0xC9, 0xC9, 0x07, 0x00]⟩] = (hello, 11, .done) ∧ read [⟨#[0xF2, 0x48]⟩, .empty, ⟨#[0xCD, 0xC9, 0xC9]⟩, ⟨#[0x07]⟩, ⟨#[0x00]⟩] = (hello, 11, .done) ∧
    read [⟨#[0xF2, 0x00]⟩, ⟨#[0x11, 0x00, 0x00]⟩] hello = (hello, 9, .done) ∧ read [⟨#[0x00]⟩] = (.empty, 5, .done) ∧
    -- The stored block goes over the end, and the bits behind a block begin another one.
    read [⟨#[0x00, 0x09, 0x00]⟩, ⟨#[0xF6, 0xFF, 0x48]⟩] = (⟨#[0x48, 0, 0, 0xFF, 0xFF]⟩, 10, .needsInput) ∧ (read [⟨#[0x00, 0x00, 0x00, 0xFF, 0xFF]⟩]).2.2 = .needsInput ∧ (read []).2.2 = .needsInput := by
  decide +kernel

/-- spec 062 FR12, FR7: a message in fragments that is none ends as the whole payload does: with the error, and with the bytes that are used before it, here six letters of nine bits and one bit of the eighth byte; or with a limit. -/
theorem errors_in_fragments :
    let letter : Nat × Nat := (0x1FF, 9)
    -- The code of 286 behind them: "Literal/length values 286-287 will never actually occur in the compressed data" (RFC 1951 §3.2.6).
    let payload := Test.stream ([(2, 3)] ++ List.replicate 6 letter ++ [(0x63, 8)])
    let fragments := [payload.extract 0 3, payload.extract 3 7, payload.extract 7 payload.size]
    let of (fragments : List ByteArray) (limits : Limits) := let d := message.ofFragments fragments limits; (d.output.size, d.used, d.ended)
    of fragments {} = (6, 8, .error .literalCode) ∧ of fragments { output := some 2 } = (2, 4, .limit .output) ∧
    message payload = message.ofFragments fragments ∧ message payload { output := some 2 } = message.ofFragments fragments { output := some 2 } := by
  decide +kernel

/-- spec 062 FR12: the window after a message has its last bytes and, where it is shorter, those of the one before: "the LZ77 sliding window used to process the last compressed message" (§7.2.2). -/
theorem windows_have_the_last_bytes :
    let bytes (from_ count : Nat) : ByteArray := ⟨(Array.range count).map fun i => (from_ + i).toUInt8⟩
    let next := Agreement.next { windowBits := 3 }
    next (bytes 0 8) (bytes 8 3) = bytes 3 8 ∧ next (bytes 0 2) (bytes 2 3) = bytes 0 5 ∧ next (bytes 0 8) (bytes 8 9) = bytes 9 8 ∧ next (bytes 0 5) (bytes 5 3) = bytes 0 8 ∧
    Agreement.next { windowBits := 3, noTakeover := true } (bytes 0 8) (bytes 8 3) = .empty := by
  decide +kernel

/-! ## Decoders that are wrong (spec 005 FR13) -/

/-- What a decoder of a message in fragments has to say: what it says of all of them as one (`fragments_are_one`). -/
def JoinsFragments (decode : List ByteArray → Limits → Rules → Agreement → ByteArray → Decoded Error) : Prop :=
  ∀ fragments limits rules agreement window, decode fragments limits rules agreement window =
    message (fragments.foldl (· ++ ·) .empty) limits rules agreement window

/-- A decoder that reads one message, made of the fragments. -/
def reading (whole : List ByteArray → ByteArray) (fragments : List ByteArray) (limits : Limits) (rules : Rules) (agreement : Agreement)
    (window : ByteArray) : Decoded Error := message (whole fragments) limits rules agreement window

/-- "Hello" in two fragments, cut inside of a letter. -/
def cut : List ByteArray := [⟨#[0xF2, 0x48, 0xCD]⟩, ⟨#[0xC9, 0xC9, 0x07, 0x00]⟩]

/-- spec 005 FR13, spec 062 FR12: decoders that put the four octets behind every fragment, that begin again with each, and that take the first for
the message. -/
theorem wrong_fragments_are_refused :
    JoinsFragments (fun fragments limits rules agreement window => message.ofFragments fragments limits rules agreement window) ∧
    ¬ JoinsFragments (reading fun fragments => fragments.foldl (fun all piece => all ++ piece ++ tail) .empty) ∧
    ¬ JoinsFragments (reading fun fragments => fragments.getLastD .empty) ∧
    ¬ JoinsFragments (reading fun fragments => fragments.headD .empty) := by
  refine ⟨fragments_are_one, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    exact absurd (h cut {} .standard {} .empty) (by decide +kernel)

/-- What a compressor of messages has to give: whoever reads them one by one gets what was meant (`compress_is_read`). -/
def IsRead (compress : Agreement → ByteArray → ByteArray) : Prop :=
  ∀ (rules : Rules) (a : Agreement) (inputs : List ByteArray) (window : ByteArray),
    (messages {} rules a window (inputs.map (compress a))).map (fun d => (d.output, d.ended)) = inputs.map (·, .done)

/-- spec 005 FR13, spec 062 FR4, FR12: compressors whose payload begins with the last block of a stream, whose payload is one byte short, and that send
the bytes as they are. A message without bytes shows each of them: `02 00` is what stands for it. -/
theorem wrong_compressors_are_refused :
    IsRead (fun a input => a.compress input) ∧
    ¬ IsRead (fun a input => ⟨(a.compress input).data.modify 0 (· ||| 1)⟩) ∧
    ¬ IsRead (fun a input => (a.compress input).extract 0 ((a.compress input).size - 1)) ∧
    ¬ IsRead (fun _ input => input) := by
  refine ⟨fun rules a inputs window => compress_is_read rules a _ inputs window, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    exact absurd (h .standard {} [.empty] .empty) (by decide +kernel)

/-- Messages with another window for the next one. -/
def keeping (next : Agreement → (window output : ByteArray) → ByteArray) (limits : Limits) (rules : Rules)
    (agreement : Agreement) : (window : ByteArray) → (payloads : List ByteArray) → List (Decoded Error)
  | _, [] => []
  | window, payload :: payloads =>
    let d := message payload limits rules agreement window
    d :: keeping next limits rules agreement (next agreement window d.output) payloads

/-- The second "Hello" from the one before, as in RFC 7692 §7.2.3.2. -/
def again : List ByteArray := [⟨#[0xF2, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00]⟩, ⟨#[0xF2, 0x00, 0x11, 0x00, 0x00]⟩]

/-- spec 005 FR13, spec 062 FR12: decoders that keep nothing, that keep only the last message, and that keep what they should
drop. -/
theorem wrong_messages_are_refused :
    TakesOver (keeping Agreement.next) ∧ ¬ TakesOver (keeping fun _ _ _ => .empty) ∧
    ¬ TakesOver (keeping fun _ _ output => output) ∧
    ¬ TakesOver (keeping fun agreement window output => last agreement.window (window ++ output)) := by
  have same : keeping Agreement.next = messages := by
    funext limits rules agreement window payloads
    induction payloads generalizing window with
    | nil => rfl
    | cons payload payloads ih => exact congrArg _ (ih _)
  refine ⟨same ▸ messages_take_over, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h {} .standard {} again .empty) (by decide +kernel)
  · -- An empty message between the two.
    exact absurd (h {} .standard {} [again[0]!, ⟨#[0x00]⟩, again[1]!] .empty) (by decide +kernel)
  · exact absurd (h {} .standard { noTakeover := true } again .empty) (by decide +kernel)

end Compression.Deflate.MessagesTest
