import JpegXl.Modular
import JpegXl.Transform

/-!
# Dequantization matrices (ISO/IEC 18181-1, I.2.4 and I.2.5)

What a coefficient is multiplied by depends on its place in the block. For most transforms a few bands say it, by how far the place is from the first one.
-/

namespace JpegXl

/-- The matrices of three channels for one kind of transform, in rows as long as its longer side. -/
abbrev Matrices := Array FloatArray

/-- The sizes of the 17 matrices, long and short (Table I.4). -/
def matrixSizes : Array (Nat × Nat) := (Array.range 17).map fun i => ((Kind.all.find? (·.matrix = i)).map fun k => (k.long, k.short)).getD (8, 8)

/-- `Interpolate` -/
def interpolated (place most : Float) (bands : Array Float) : Float :=
  if bands.size ≤ 1 then bands.getD 0 0 else
  let at_ := place * Float.ofNat (bands.size - 1) / most
  let i := at_.floor.toUInt64.toNat
  let a := bands.getD i 0
  a * Real.pow (bands.getD (i + 1) 0 / a) (at_ - Float.ofNat i)

/-- `Mult` -/
def factorOf (v : Float) : Float := if 0 < v then 1 + v else 1 / (1 - v)

/-- Bands from the first one and by how each differs from the one before. -/
def bandsOf (params : Array Float) : Array Float :=
  (params.extract 1 params.size).foldl (init := #[params.getD 0 0]) fun all v => all.push (all.back?.getD 0 * factorOf v)

/-- `GetDCTQuantWeights`, in rows of `long` numbers; none if a band isn't more than 0. -/
def weightsOf (long short : Nat) (params : Array Float) : Option FloatArray := do
  let bands := bandsOf params
  if bands.any fun b => !(0 < b) then none
  let part (n size : Nat) : Float := Float.ofNat n / Float.ofNat (size - 1)
  let weight (x y : Nat) : Float := interpolated ((part x long * part x long + part y short * part y short).sqrt) (Float.sqrt 2 + 1e-6) bands
  return short.fold (init := .emptyWithCapacity (long * short)) fun y _ all => long.fold (init := all) fun x _ all => all.push (weight x y)

/-- How the matrices of one kind are said. -/
structure Encoding where
  mode : Nat
  params : Array (Array Float) := #[]
  dct : Array (Array Float) := #[]
  small : Array (Array Float) := #[]
  /-- For the numbers that stand there one by one: by what they are divided, and they. -/
  denominator : Float := 1
  raw : Array Channel := #[]
deriving Inhabited

/-- The names of Table I.5, in the order of their numbers. -/
def modes : List String := ["Library", "Hornuss", "DCT2", "DCT4", "DCT4x8", "AFV", "DCT", "RAW"]

/-- The encoding of a kind where nobody says another (Table I.6). -/
def Encoding.default_ (index : Nat) : Encoding :=
  let own := Gen.defaultWeights.getD index default
  -- The second matrix of AFV is that of DCT4×4.
  { mode := modes.findIdx (· = own.mode), params := own.params, dct := own.dct, small := if own.mode = "AFV" then (Gen.defaultWeights.getD 3 default).dct else #[] }

/-- The weights of one channel (I.2.4), but for the numbers that stand there one by one. -/
def Encoding.weights (own : Encoding) (long short channel : Nat) : Option FloatArray := do
  let p (i : Nat) : Float := (own.params.getD channel #[]).getD i 0
  let dct := own.dct.getD channel #[]
  match own.mode with
  | 1 => return eight fun x y => match x, y with
    | 0, 0 => 1
    | 1, 1 => p 2
    | 0, 1 | 1, 0 => p 1
    | _, _ => p 0
  | 2 => return eight fun x y =>
    if max x y < 2 then match x, y with | 0, 0 => 1 | 1, 1 => p 1 | _, _ => p 0
    else if max x y < 4 then (if min x y < 2 then p 2 else p 3)
    else if min x y < 4 then p 4 else p 5
  | 3 =>
    let four ← weightsOf 4 4 dct
    return eight fun x y =>
      let w := four.at_ (y / 2 * 4 + x / 2)
      match x, y with | 0, 1 | 1, 0 => w / p 0 | 1, 1 => w / p 1 | _, _ => w
  | 4 =>
    let half ← weightsOf 8 4 dct
    return eight fun x y =>
      let w := half.at_ (y / 2 * 8 + x)
      if x = 0 && y = 1 then w / p 0 else w
  | 5 =>
    let half ← weightsOf 8 4 dct
    let four ← weightsOf 4 4 (own.small.getD channel #[])
    let bands := bandsOf #[p 5, p 6, p 7, p 8]
    if bands.any fun b => !(0 ≤ b) then none
    let lo := Gen.frequencies.getD 2 0
    let hi := Gen.frequencies.getD 15 0
    return eight fun x y =>
      if y % 2 = 1 then if x = 0 && y = 1 then p 0 else half.at_ (y / 2 * 8 + x)
      else if x % 2 = 1 then if x = 1 && y = 0 then p 1 else four.at_ (y / 2 * 4 + x / 2)
      else match x, y with
        | 0, 0 => 1
        | 0, 2 => p 2
        | 2, 0 => p 3
        | 2, 2 => p 4
        -- The text has rows and columns the other way round here; its own suite has a file that tells them apart.
        | _, _ => interpolated (Gen.frequencies.getD (y / 2 * 4 + x / 2) 0 - lo) (hi - lo + 1e-6) bands
  | 6 => weightsOf long short dct
  | _ => none

/-- The matrices of an encoding, all of whose numbers are more than 0. -/
def Encoding.matrices (own : Encoding) (long short : Nat) : Option Matrices := do
  let all ← (Array.range 3).mapM fun c =>
    if own.mode = 7 then
      let one := own.raw.getD c default
      some (one.samples.foldl (init := .emptyWithCapacity one.samples.size) fun all n => all.push (Float.ofInt n * own.denominator))
    else do
      let weights ← own.weights long short c
      return weights.foldl (init := .emptyWithCapacity weights.size) fun all w => all.push (1 / w)
  if all.all fun one => one.size = long * short && one.foldl (init := true) (fun ok v => ok && 0 < v && v < 1e30) then some all else none

/-- `ReadDctParams` -/
def readBands : M (Array (Array Float)) := do
  let count := (← u 4) + 1
  many 3 do
    let all ← many count f16
    return all.modify 0 (· * 64)

-- From https://github.com/libjxl/jxl-rs/blob/v0.8.0/jxl/src/frame/quant_weights.rs#L160-L178
-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/quant_weights.cc#L442-L455
/-- Reads how the matrices of a kind are said (I.2.4). `stream` is the index of the image that says each number, and `depth` how many bits the samples of the whole image have. -/
def Encoding.read (depth index stream : Nat) (global? : Option Contexts) : M Encoding := do
  let mode ← u 3
  must "I.2.4" (mode = 0 || 6 ≤ mode || [0, 1, 2, 3, 9, 10].contains index)
  let rows (count : Nat) : M (Array (Array Float)) := many 3 (many count f16)
  let more (all : Array (Array Float)) (count : Nat) : Array (Array Float) := all.map fun row => (List.range count).foldl (init := row) fun row i => row.modify i (· * 64)
  match mode with
  | 0 => return .default_ index
  | 1 => return { mode, params := more (← rows 3) 3 }
  | 2 => return { mode, params := more (← rows 6) 6 }
  | 3 => do
    let all ← rows 2
    return { mode, params := if (← MonadReader.read).isBrowser then all else more all 2, dct := ← readBands }
  | 4 => return { mode, params := ← rows 1, dct := ← readBands }
  | 5 => return { mode, params := more (← rows 9) 6, dct := ← readBands, small := ← readBands }
  | 6 => return { mode, dct := ← readBands }
  | _ =>
    let denominator ← f16
    let (long, short) := matrixSizes.getD index (8, 8)
    return { mode, denominator, raw := ← readModular depth (.replicate 3 { width := long, height := short }) stream global? }

/-- How a frame says its own matrices, if it does. -/
def readEncodings (depth first : Nat) (global? : Option Contexts) : M (Option (Array Encoding)) := do
  if ← bool then return none
  let mut all := #[]
  for i in [0:17] do all := all.push (← Encoding.read depth i (first + i) global?)
  return some all

end JpegXl
