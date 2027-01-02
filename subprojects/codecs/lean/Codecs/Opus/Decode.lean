import Codecs.C.Gen.Opus.Index
import Codecs.Decoded
import Codecs.Samples

/-!
# Opus, decoded

RFC 6716 defines Opus by the program of its Appendix A: "this RFC uses the reference implementation as the sole symbolic representation of the codec" (RFC 6716 §1). `codecs-c` makes functions
of Lean of that program, with the changes of RFC 8251 (spec 068 FR11, DEC-7). Here they get their memory and one packet after the other, and the samples that they leave there are given as
`Samples`.

The program computes with a `float` here, as its own `Makefile` has it. What is by hand is the memory, the limit on the size of a packet, and which function is called.
-/

namespace Codecs.Opus

open C C.Opus

/-- Why there are no samples. -/
inductive Error where
  /-- The program says that something is wrong, by its number: -1 for an argument, -2 for too little room, -4 for a packet that is none. -/
  | refused (code : Int32)
  /-- The program does not go on. -/
  | stopped (why : C.Stop)
deriving Repr, DecidableEq, Inhabited

structure Limits where
  /-- The most bytes that a packet may have. Padding can make one of any size (RFC 6716 §3.2.5). -/
  packet : Nat := 2 ^ 20
deriving Repr, Inhabited

/-- Which samples of the streams in a packet go to which channel (RFC 7845 §5.1.1): the first `coupled` of the streams have two channels and the others one. A number of `mapping` is one of these
channels, 255 is silence, and there is one for each channel that comes out. -/
structure Layout where
  streams : UInt8
  coupled : UInt8
  mapping : ByteArray
deriving Inhabited

/-- What a decoder keeps from one packet to the next: the memory of the program, and what is where in it. -/
structure State where
  memory : ByteArray
  /-- An `OpusDecoder`, or an `OpusMSDecoder` for a packet with several streams. -/
  decoder : UInt32
  /-- Whether it is for several streams. -/
  isMany : Bool
  rate : Nat
  channels : Nat
  /-- Room for the samples of 120 ms, and for a packet of so many bytes. -/
  output : UInt32
  input : UInt32 := 0
  room : Nat := 0
  limits : Limits := {}
deriving Inhabited

/-- Bytes in new memory, and a zero behind them, so that none at all have an address too. -/
def bring (bytes : ByteArray) : M UInt32 := do
  let to ← alloc (bytes.size + 1).toUInt32
  for h : i in [0:bytes.size] do put8 (to + i.toUInt32) (bytes[i]'h.upper).toUInt32
  return to

/-- Where the functions have their own variables: behind those that are there from the beginning. -/
def stack : UInt32 := first + ((statics.size + 15) / 16 * 16).toUInt32

/-- The memory before anything is done: what stays, and room for the variables of functions. -/
def fresh : ByteArray := statics ++ zeros (place (stack + most) - statics.size)

/-- The most samples of a channel that a packet can have: those of 120 ms (RFC 6716 §3.2.5). -/
def longest (rate : Nat) : Nat := rate * 120 / 1000

/-- A decoder that gives `rate` samples a second for each channel: 8,000, 12,000, 16,000, 24,000 or 48,000 of them. Without a layout it is for packets with one stream, and for one or two channels. -/
def start (rate channels : Nat) (layout : Option Layout := none) (limits : Limits := {}) : Except Error State :=
  let own : M (Int32 × UInt32 × UInt32) := do
    let (code, decoder) ← match layout with
      | none =>
        let decoder ← alloc (← opus_decoder_get_size stack (.ofNat channels)).toUInt32
        pure (← opus_decoder_init stack decoder (.ofNat rate) (.ofNat channels), decoder)
      | some own =>
        let (streams, coupled) := (own.streams.toUInt32.toInt32, own.coupled.toUInt32.toInt32)
        let size ← opus_multistream_decoder_get_size stack streams coupled
        -- A mapping has 255 channels at most, and the record of the program has room for as many.
        if size ≤ 0 || own.mapping.size ≠ channels || 255 < channels then pure (-1, 0) else
          let decoder ← alloc size.toUInt32
          pure (← opus_multistream_decoder_init stack decoder (.ofNat rate) (.ofNat channels) streams coupled (← bring own.mapping), decoder)
    return (code, decoder, ← alloc (longest rate * channels * 4).toUInt32)
  match own fresh with
  | .ok (code, decoder, output) memory =>
    if code = 0 then .ok { memory, decoder, isMany := layout.isSome, rate, channels, output, limits } else .error (.refused code)
  | .error why _ => .error (.stopped why)

/-- Room for so many bytes of a packet, twice as many when there is not enough. -/
def State.with (s : State) (size : Nat) : Option State :=
  if size ≤ s.room then some s else
    match alloc (2 * size).toUInt32 s.memory with
    | .ok input memory => if 2 * size < 2 ^ 31 && input != 0 then some { s with memory, input, room := 2 * size } else none
    | .error .. => none

/-- The samples of a channel, which stand between those of the others: each has `size` bytes. -/
def channel {α : Type} (load : UInt32 → M α) (size : UInt32) (output : UInt32) (channels count own : Nat) : M (Array α) := do
  let mut samples := Array.emptyWithCapacity count
  let mut at_ := output + size * own.toUInt32
  for _ in [0:count] do
    samples := samples.push (← load at_)
    at_ := at_ + size * channels.toUInt32
  return samples

/-- Have the program decode, with the samples that come out of it: a packet of so many bytes at an address, or nothing at 0 for one that is lost. It gives how many samples a channel has, or the
number of what is wrong. By `isWhole` the samples are rounded to 16 bits, by the program itself. -/
def output (s : State) (data size : UInt32) (samples : Nat) (isRedundant isWhole : Bool) : M (Except Int32 Data) := do
  let decode := match s.isMany, isWhole with
    | true, true => opus_multistream_decode
    | true, false => opus_multistream_decode_float
    | false, true => opus_decode
    | false, false => opus_decode_float
  let count ← decode stack s.decoder data size.toInt32 s.output (.ofNat samples) (truth isRedundant)
  if count < 0 then return .error count
  let of {α : Type} (load : UInt32 → M α) (size : UInt32) : M (Array (Array α)) := do
    let mut all := #[]
    for own in [0:s.channels] do all := all.push (← channel load size s.output s.channels count.toUInt32.toNat own)
    return all
  if isWhole then return .ok (.whole 16 (← of (fun at_ => return (← s16 at_).toInt) 2)) else return .ok (.real (← of f32 4))

/-- What came of it, with the memory as it is afterwards. -/
def given (s : State) (used : Nat) (own : M (Except Int32 Data)) : Decoded (State × Option Samples) Error :=
  let memory := s.memory
  let s := { s with memory := .empty }
  match own memory with
  | .ok (.ok data) memory => { output := ({ s with memory }, some { rate := s.rate, data }), used, ended := .done }
  | .ok (.error code) memory => { output := ({ s with memory }, none), used := 0, ended := .error (.refused code) }
  | .error why memory => { output := ({ s with memory }, none), used := 0, ended := .error (.stopped why) }

/-- Decode a packet to real numbers or to whole ones. -/
def decodeAs (isWhole : Bool) (packet : ByteArray) (s : State) (isRedundant : Bool) (samples : Option Nat) : Decoded (State × Option Samples) Error :=
  if s.limits.packet < packet.size then { output := (s, none), used := 0, ended := .limit "packet" } else
    match s.with packet.size with
    | none => { output := (s, none), used := 0, ended := .limit "memory" }
    | some s =>
      let memory := s.memory
      let s := { s with memory := .empty }
      let s := { s with memory := packet.copySlice 0 memory (place s.input) packet.size }
      given s packet.size (output s s.input packet.size.toUInt32 (min (samples.getD (longest s.rate)) (longest s.rate)) isRedundant isWhole)

/-- Decode a packet. The state that it gives goes on with the next one, also after an error.

With `isRedundant` it gives what the packet has of the one before it, which is lost: so many samples (`samples`) as that one had (RFC 6716 §2.1.7). -/
def decode (packet : ByteArray) (s : State) (isRedundant : Bool := false) (samples : Option Nat := none) : Decoded (State × Option Samples) Error :=
  decodeAs false packet s isRedundant samples

/-- The same with samples of 16 bits. -/
def decodeWhole (packet : ByteArray) (s : State) (isRedundant : Bool := false) (samples : Option Nat := none) : Decoded (State × Option Samples) Error :=
  decodeAs true packet s isRedundant samples

/-- What stands in the place of a packet that is lost: so many samples. -/
def conceal (samples : Nat) (s : State) : Decoded (State × Option Samples) Error :=
  given s 0 (output s 0 0 (min samples (longest s.rate)) false false)

/-- The same with samples of 16 bits. -/
def concealWhole (samples : Nat) (s : State) : Decoded (State × Option Samples) Error :=
  given s 0 (output s 0 0 (min samples (longest s.rate)) false true)

/-! ## The frames of a packet -/

/-- Which of the two parts of the codec a frame has (RFC 6716 §3.1). -/
inductive Mode where
  | silk | hybrid | celt
deriving Repr, DecidableEq, Inhabited

/-- How a packet is divided (RFC 6716 §3). -/
structure Frames where
  mode : Mode
  /-- 0 to 4 for a narrow, a medium, a wide, a super-wide and the full band. -/
  bandwidth : Nat
  /-- How many samples of a channel each frame has, with 48,000 a second. -/
  samples : Nat
  channels : Nat
  /-- The bytes up to the first one behind the last frame. Those of the padding are not among them. -/
  used : Nat
  frames : List ByteArray
deriving Inhabited

/-- Divide a packet into its frames. By `isDelimited` it says itself how long it is (RFC 6716, Appendix B), and something can stand behind it. -/
def framesOf (packet : ByteArray) (isDelimited : Bool := false) : Except Error Frames :=
  let own : M (Except Int32 Frames) := do
    if packet.size = 0 then return .error (-4)
    let data ← bring packet
    -- For 48 frames an address and a size, and then how many bytes were used.
    let places ← alloc (48 * 4 + 48 * 2 + 4)
    let sizes := places + 48 * 4
    let count ← opus_packet_parse_impl data (.ofNat packet.size) (truth isDelimited) 0 places sizes (sizes + 48 * 2)
    if count < 0 then return .error count
    let mut frames := []
    for i in [0:count.toUInt32.toNat] do
      let at_ := place (← u32 (places + 4 * i.toUInt32)) - place data
      frames := packet.extract at_ (at_ + (← s16 (sizes + 2 * i.toUInt32)).toUInt32.toNat) :: frames
    let mode ← opus_packet_get_mode data
    return .ok {
      mode := if mode = 1000 then .silk else if mode = 1001 then .hybrid else .celt
      bandwidth := ((← opus_packet_get_bandwidth data) - 1101).toUInt32.toNat
      samples := (← opus_packet_get_samples_per_frame data 48000).toUInt32.toNat
      channels := (← opus_packet_get_nb_channels data).toUInt32.toNat
      used := (← u32 (sizes + 48 * 2)).toNat, frames := frames.reverse }
  match own fresh with
  | .ok (.ok own) _ => .ok own
  | .ok (.error code) _ => .error (.refused code)
  | .error why _ => .error (.stopped why)

/-- The state of the range decoder behind the last packet, by which two decoders are compared (RFC 6716 §6). -/
def finalRange (s : State) : Option UInt32 :=
  let own : M UInt32 := do
    let to ← alloc 8
    put32 to (to + 4)
    let ctl := if s.isMany then opus_multistream_decoder_ctl else opus_decoder_ctl
    -- `OPUS_GET_FINAL_RANGE_REQUEST`
    discard <| ctl stack s.decoder 4031 to
    u32 (to + 4)
  match own s.memory with
  | .ok range _ => some range
  | .error .. => none

end Codecs.Opus
