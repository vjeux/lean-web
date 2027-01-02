import Codecs.Opus.Decode
import Protocol.Batch

/-!
# Opus, asked

The answers to the examples of RFC 6716. They are those of `opus.c` in `codecs-tests`, which asks the same of the program in C.

* `{"opus": "decode", "rate": 48000, "channels": 2, "depth": 32, "layout": "2,1,0,1,2", "packets": ["<hexadecimal digits>", "-960", "+960:<digits>"]}` decodes packets one after the other: one that is
  there, one that is lost and had so many samples, and what a packet has of the one before it, which is lost. The answer has how many samples of each channel every one gives, or the number of what is
  wrong with it, the state of the range decoder behind each, and FNV-1a, with 64 bits, of the bytes of all samples.
* `{"opus": "frames", "packet": "<digits>", "delimited": false}` says how a packet is divided, and what its first byte says.
* `{"opus": "read", "bytes": "<digits>", "symbols": ["icdf:8,210,0"]}` and `{"opus": "write", "size": 4, "symbols": ["icdf:1,8,210,0"]}` read and write symbols.
* `{"opus": "ilog", "of": [255, 256]}`: how many bits these numbers have.
-/

namespace Codecs.Run.Opus

open Protocol Codecs.Opus C C.Opus

def digits (count n : Nat) : String :=
  let all := Nat.toDigits 16 n
  String.ofList (List.replicate (count - all.length) '0' ++ all)

/-- FNV-1a with 64 bits, which goes on from a number. -/
def fnv (bytes : ByteArray) (sum : UInt64) : UInt64 := bytes.foldl (fun sum byte => (sum ^^^ byte.toUInt64) * 1099511628211) sum

/-- Numbers with commas between them. -/
def numbers (text : String) : Except String (List Nat) := (text.splitOn ",").mapM fun own =>
  match own.toNat? with
  | some n => pure n
  | none => throw s!"`{own}` is no number"

/-- What is decoded: a packet, samples in the place of one that is lost, or what a packet has of the one before it. -/
inductive Given where
  | packet (bytes : ByteArray)
  | lost (samples : Nat)
  | before (samples : Nat) (bytes : ByteArray)

def given (text : String) : Except String Given := do
  let count (own : String) := (numbers own).map (·.headD 0)
  let bytesOf (own : String) : Except String ByteArray := (Json.str own).hex?.elim (throw s!"`{own}` has no bytes") pure
  if text.startsWith "-" then return .lost (← count (text.drop 1).toString)
  if text.startsWith "+" then
    let [samples, bytes] := (text.drop 1).toString.splitOn ":" | throw s!"`{text}` is no packet"
    return .before (← count samples) (← bytesOf bytes)
  return .packet (← bytesOf text)

/-- What the three functions of the program give, by `isWhole` with samples of 16 bits. -/
def step (isWhole : Bool) (s : State) (own : Given) : Decoded (State × Option Samples) Error :=
  if isWhole then match own with
    | .packet bytes => decodeWhole bytes s
    | .lost samples => concealWhole samples s
    | .before samples bytes => decodeWhole bytes s true (some samples)
  else match own with
    | .packet bytes => Codecs.Opus.decode bytes s
    | .lost samples => conceal samples s
    | .before samples bytes => Codecs.Opus.decode bytes s true (some samples)

def refused : Error → String
  | .refused code => s!"refused.{code}"
  | .stopped why => s!"stopped.{(repr why).pretty}"

def decode (request : Json) : Except String Json := do
  let rate ← request.getD "rate" Json.nat? 48000
  let channels ← request.getD "channels" Json.nat? 1
  let isWhole := (← request.getD "depth" Json.nat? 32) = 16
  let layout ← match request.field? "layout" with
    | none => pure none
    | some own => match ← numbers (own.str?.getD "") with
      | streams :: coupled :: «mapping» => pure (some { streams := streams.toUInt8, coupled := coupled.toUInt8, «mapping» := ⟨(«mapping».map Nat.toUInt8).toArray⟩ : Layout })
      | _ => throw "no layout"
  let packets ← (← request.get "packets" Json.arr?).mapM fun own => given (own.str?.getD "")
  match start rate channels layout with
  | .error why => return .obj [("error", .str (refused why))]
  | .ok s =>
    let mut s := s
    let mut samples : Array Json := #[]
    let mut ranges : Array Json := #[]
    let mut sum : UInt64 := 14695981039346656037
    for packet in packets do
      let own := step isWhole s packet
      s := own.output.1
      match own.ended, own.output.2 with
      | .done, some out =>
        samples := samples.push (Json.num (out.data.length?.getD 0))
        sum := fnv (out.data.bytes?.getD .empty) sum
      | .error (.refused code), _ => samples := samples.push (.num code.toInt)
      | .error why, _ => return .obj [("error", .str (refused why))]
      | _, _ => return .obj [("error", .str "limit")]
      ranges := ranges.push (Json.str (digits 8 ((finalRange s).getD 0).toNat))
    return .obj [("samples", .arr samples.toList), ("ranges", .arr ranges.toList), ("sum", .str (digits 16 sum.toNat))]

def hexOf (bytes : ByteArray) : String := bytes.foldl (init := "") fun out b => (out.push (Nat.digitChar (b.toNat / 16))).push (Nat.digitChar (b.toNat % 16))

def frames (request : Json) : Except String Json := do
  let packet ← request.get "packet" Json.hex?
  let isDelimited ← request.getD "delimited" Json.bool? false
  return match framesOf packet isDelimited with
  | .error why => .obj [("error", .str (refused why))]
  | .ok own => .obj [
    ("mode", .str (match own.mode with | .silk => "silk" | .hybrid => "hybrid" | .celt => "celt")), ("bandwidth", .num own.bandwidth), ("samples", .num own.samples),
    ("channels", .num own.channels), ("used", .num own.used), ("frames", .arr (own.frames.map fun own => .str (hexOf own)))]

/-- A symbol in the words of a request: what kind it is, and its numbers. -/
def symbol (own : Json) : Except String (String × List Nat) := do
  match (own.str?.getD "").splitOn ":" with
  | [kind, rest] => return (kind, ← numbers rest)
  | _ => throw "no symbol"

/-- A table that the coder reads, in new memory. -/
def table (own : List Nat) : M UInt32 := do
  let to ← alloc own.length.toUInt32
  for h : i in [0:own.length] do put8 (to + i.toUInt32) own[i].toUInt32
  return to

/-- Which of these parts a number is in: `0, 10, 20` are two. -/
def partOf (at_ : Nat) (begins : List Nat) : Nat := (begins.drop 1).countP (· ≤ at_)

def readOne (dec : UInt32) : String × List Nat → M (Option Nat)
  | ("icdf", bits :: own) => do return some (← ec_dec_icdf dec (← table own) bits.toUInt32).toInt.toNat
  | ("logp", [bits]) => do return some (← ec_dec_bit_logp dec bits.toUInt32).toInt.toNat
  | ("uint", [most]) => do return some (← ec_dec_uint dec most.toUInt32).toNat
  | ("bits", [count]) => do return some (← ec_dec_bits dec count.toUInt32).toNat
  | ("symbol", own) => do
    let total := own.getLastD 1
    let at_ := partOf (← ec_decode dec total.toUInt32).toNat own
    ec_dec_update dec (own.getD at_ 0).toUInt32 (own.getD (at_ + 1) 0).toUInt32 total.toUInt32
    return some at_
  | ("bin", bits :: own) => do
    let at_ := partOf (← ec_decode_bin dec bits.toUInt32).toNat own
    ec_dec_update dec (own.getD at_ 0).toUInt32 (own.getD (at_ + 1) 0).toUInt32 (1 <<< bits.toUInt32)
    return some at_
  | _ => return none

def writeOne (enc : UInt32) : String × List Nat → M Bool
  | ("icdf", value :: bits :: own) => do ec_enc_icdf enc (.ofNat value) (← table own) bits.toUInt32; return true
  | ("logp", [value, bits]) => do ec_enc_bit_logp enc (.ofNat value) bits.toUInt32; return true
  | ("uint", [value, most]) => do ec_enc_uint enc value.toUInt32 most.toUInt32; return true
  | ("bits", [value, count]) => do ec_enc_bits enc value.toUInt32 count.toUInt32; return true
  | ("symbol", [low, high, total]) => do ec_encode enc low.toUInt32 high.toUInt32 total.toUInt32; return true
  | ("bin", [low, high, bits]) => do ec_encode_bin enc low.toUInt32 high.toUInt32 bits.toUInt32; return true
  | ("patch", [value, count]) => do ec_enc_patch_initial_bits enc value.toUInt32 count.toUInt32; return true
  | ("shrink", [size]) => do ec_enc_shrink enc size.toUInt32; return true
  | _ => return false

/-- How much of a range coder is used, in whole bits and in eighths, and what its range is. -/
def usedOf (own : UInt32) : M (List (String × Json)) := do
  return [("tell", .num (← ec_tell own).toInt), ("eighths", .num (← ec_tell_frac own).toNat), ("range", .str (digits 8 (← u32 (own + ec_ctx.rng)).toNat))]

def stateOf (own : UInt32) : M (List (String × Json)) := do return (← usedOf own) ++ [("wrong", .num (← ec_get_error own).toInt)]

/-- What a function gives in new memory. -/
def given? {α : Type} (own : M α) : Except String α := match own fresh with
  | .ok value _ => .ok value
  | .error why _ => .error (repr why).pretty

def read (request : Json) : Except String Json := do
  let bytes ← request.get "bytes" Json.hex?
  let symbols ← (← request.get "symbols" Json.arr?).mapM symbol
  given? do
    let dec ← alloc ec_ctx.size
    ec_dec_init dec (← bring bytes) bytes.size.toUInt32
    let mut values := #[]
    for own in symbols do values := values.push (Json.num ((← readOne dec own).getD 0))
    return .obj (("values", .arr values.toList) :: (← stateOf dec))

def write (request : Json) : Except String Json := do
  let size ← request.getD "size" Json.nat? 1275
  let symbols ← (← request.get "symbols" Json.arr?).mapM symbol
  given? do
    let data ← alloc (size + 1).toUInt32
    let enc ← alloc ec_ctx.size
    ec_enc_init enc data size.toUInt32
    let mut size := size
    for own in symbols do
      discard <| writeOne enc own
      if own.1 = "shrink" then size := own.2.headD size
    let before ← usedOf enc
    ec_enc_done enc
    let mut out := ByteArray.empty
    for i in [0:size] do out := out.push (← u8 (data + i.toUInt32)).toUInt32.toUInt8
    return .obj (("before", .obj before) :: ("bytes", .str (hexOf out)) :: (← stateOf enc))

end Opus

def ofOpus (what : String) (request : Protocol.Json) : Except String Protocol.Json := match what with
  | "decode" => Opus.decode request
  | "frames" => Opus.frames request
  | "read" => Opus.read request
  | "write" => Opus.write request
  | "ilog" => do
    let all ← (← request.get "of" Protocol.Json.arr?).mapM fun own => own.nat?.elim (throw "no number") pure
    return .obj [("ilog", .arr (← Opus.given? (all.mapM fun own => do return .num (← C.Opus.ec_ilog own.toUInt32).toInt)))]
  | other => throw s!"`{other}` is nothing that Opus is asked"

end Codecs.Run
