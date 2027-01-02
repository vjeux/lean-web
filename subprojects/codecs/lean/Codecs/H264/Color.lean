import Raster.Luma
import Raster.CodePoints

/-!
# What the samples of H.264 mean (§E.2.1)

A sequence says by three numbers how light became samples: its primaries, the function between light and numbers, and the matrix that makes luma and chroma of red, green and blue. This is that text
from its first formula to its last one (E-1 to E-77), in its order and for all of its matrices, with one depth for luma and another for chroma, as H.264 has them.

The text makes samples of light. `samples?` does so, and `color?` goes the other way, which the text writes out for the matrices 8, 16 and 17 alone (E-44 to E-47, E-52 to E-55); for the others it
is the formulas solved for what they were given. Roots, powers and logarithms are real numbers: each is between two bounds here, and nothing is rounded but by the text's own `Round`.

The tables of primaries and functions are those of ITU-T H.273, which has the same numbers: `Raster.Primaries.ofCode?` and `Raster.Curve.ofCode?`.
-/

namespace Codecs.H264.Color

open Raster
open Raster.Real (Interval)

/-- What a sequence says of its colors: the depths of its samples, whether these use all of their values, and the numbers of Tables E-3, E-4 and E-5. -/
structure Meaning where
  lumaDepth : Nat
  chromaDepth : Nat
  isFull : Bool
  primaries : Nat
  transfer : Nat
  matrix : Nat
deriving Repr, DecidableEq, Inhabited

/-- Three numbers between their bounds: red, green and blue, or what is made of them. -/
abbrev Three := Interval × Interval × Interval

/-- How many digits behind the point are worked out. -/
def digits : Nat := 64

def exact (q : Rat) : Interval := Real.ofRat (digits + 32) q

/-- `( a * x + b * y + c * z ) ÷ below`. -/
def sum (a b c below : Rat) (v : Three) : Interval :=
  ((((exact (a / below)).mul v.1).add ((exact (b / below)).mul v.2.1)).add ((exact (c / below)).mul v.2.2)).round (digits + 32)

def each (f : Interval → Option Interval) (v : Three) : Option Three := do return (← f v.1, ← f v.2.1, ← f v.2.2)

/-- Three rows that are multiplied with three numbers. -/
abbrev Rows := (Rat × Rat × Rat) × (Rat × Rat × Rat) × (Rat × Rat × Rat)

def Rows.apply (m : Rows) (below : Rat) (v : Three) : Three :=
  let row (r : Rat × Rat × Rat) : Interval := sum r.1 r.2.1 r.2.2 below v
  (row m.1, row m.2.1, row m.2.2)

/-- The other way; none for rows that have none. -/
def Rows.solve (m : Rows) (below : Rat) (v : Three) : Option Three := do return Rows.apply (← (Matrix3.mk m).inverse?).rows (1 / below) v

/-- `Round( x )`: to the nearest whole number, a half away from zero (§5.7). None when the bounds do not say which one it is. -/
def round? (x : Interval) : Option Int :=
  let (a, b) := (roundAway x.low.toRat, roundAway x.high.toRat)
  if a = b then some a else none

/-- `Clip3( 0, ( 1 << depth ) − 1, x )`, which are `Clip1Y` and `Clip1C` for the two depths. -/
def clip (depth : Nat) (x : Int) : Int := max 0 (min ((2 ^ depth : Nat) - 1) x)

/-- `Clip1( Round( x ) )`. Pure blue in all values of 8 bits is 255.5, of which the bounds do not say the side, but both sides are 255 then. -/
def sample? (depth : Nat) (x : Interval) : Option Int :=
  let (a, b) := (clip depth (roundAway x.low.toRat), clip depth (roundAway x.high.toRat))
  if a = b then some a else none

/-! ## From light to signals (E-1 to E-12) -/

/-- Whether Table E-4 has a number for so much light: for most functions from none up to full light, for 12 from a quarter below none to a third above full, and for 11, and 13 but with the matrix 0,
for all of it. Those of a display, 4, 5, 16 and 17, have one for all light that there is. Full light is in all of them, for it is what white has (unit 57), although two rows, 8 and 13, say `1 > Lc`. -/
def Meaning.hasNumber (m : Meaning) (light : Rat) : Bool := match m.transfer with
  | 11 => true
  | 12 => -1 / 4 ≤ light && light < 133 / 100
  | 13 => m.matrix != 0 || 0 ≤ light && light ≤ 1
  | 4 | 5 | 16 | 17 => 0 ≤ light
  | _ => 0 ≤ light && light ≤ 1

/-- Whether the signals of red, green and blue are from 0 to 1, whatever light the function has a number for: but for 11 and 12, and for 13 with a matrix that is not 0, they are. For those of the
matrices 14 and 15 the text has no range. [H.264: E.2.1/65, 66] -/
def Meaning.isWithin (m : Meaning) (signal : Interval) : Bool :=
  m.transfer = 11 || m.transfer = 12 || m.transfer = 13 && m.matrix != 0 || m.matrix = 14 || m.matrix = 15 || 0 ≤ signal.high && signal.low ≤ 1

/-- `( x )′`, the function of Table E-4. Which one the number 13 has goes by the matrix, too. [H.264: 5.7/23/1, 2] -/
def Meaning.curve? (m : Meaning) : Option Coded := (Curve.ofCode? m.transfer m.matrix).map (.of · digits)

/-- `( x )′` for a number between two bounds: the functions grow. Full light is exactly 1 but in two of them: that of 17 is meant for less light, and the constants of 18 make a number near to it.
[H.264: E.2.1/59, 61 to 63] -/
def prime (curve : Coded) (x : Interval) : Option Interval :=
  if x.isPoint && x.low = 1 && curve.curve != .hybrid && !(curve.curve matches .power _ 1 | .power _ _) then some (.point 1)
  else do return ⟨(← curve.number x.low.toRat).low, (← curve.number x.high.toRat).high⟩

/-- The light that has this number. -/
def unprime (curve : Coded) (v : Interval) : Option Interval := do return ⟨(← curve.light v.low.toRat).low, (← curve.light v.high.toRat).high⟩

/-- `EL`, `EM` and `ES` from red, green and blue, in parts of 4096: for the matrix 14 (E-4 to E-6), and for 15 (E-7 to E-9). [H.264: E.2.1/69 to 76] -/
def cones (matrix : Nat) : Rows :=
  if matrix = 14 then ((1688, 2146, 262), (683, 2951, 462), (99, 309, 3688))
  else ((1747, 2169, 180), (673, 3029, 394), (50, 207, 3839))

/-- The signals of some light: `E′R`, `E′G` and `E′B` (E-1 to E-3), or with the matrices 14 and 15 `E′L`, `E′M` and `E′S` (E-10 to E-12). [H.264: E.2.1/67, 78 to 80] -/
def signals? (m : Meaning) (curve : Coded) (light : Three) : Option Three :=
  each (prime curve) (if m.matrix = 14 || m.matrix = 15 then (cones m.matrix).apply 4096 light else light)

/-- The light of some signals. -/
def light? (m : Meaning) (curve : Coded) (signals : Three) : Option Three := do
  let light ← each (unprime curve) signals
  if m.matrix = 14 || m.matrix = 15 then (cones m.matrix).solve 4096 light else some light

/-! ## How much of red and blue is in luma (E-29 to E-34, Table E-5) -/

/-- `KR` and `KB`: those of Table E-5, and for the matrices 12 and 13 those of the primaries. [H.264: E.2.1/118 to 128; E.2.1/202/1 to 8] -/
def Meaning.weights? (m : Meaning) : Option (Rat × Rat) := match m.matrix with
  | 1 => some (2126 / 10000, 722 / 10000)
  | 4 => some (30 / 100, 11 / 100)
  | 5 | 6 => some (299 / 1000, 114 / 1000)
  | 7 => some (212 / 1000, 87 / 1000)
  | 9 | 10 => some (2627 / 10000, 593 / 10000)
  | 12 | 13 => do
    let p ← Primaries.ofCode? m.primaries
    let z (c : Chromaticity) : Rat := 1 - (c.x + c.y)
    let (r, g, b, w) := (p.red, p.green, p.blue, p.white)
    let below := w.y * (r.x * (g.y * z b - b.y * z g) + g.x * (b.y * z r - r.y * z b) + b.x * (r.y * z g - g.y * z r))
    if below = 0 then none else
      return (r.y * (w.x * (g.y * z b - b.y * z g) + w.y * (b.x * z g - g.x * z b) + z w * (g.x * b.y - b.x * g.y)) / below,
              b.y * (w.x * (r.y * z g - g.y * z r) + w.y * (g.x * z r - r.x * z g) + z w * (r.x * g.y - g.x * r.y)) / below)
  | _ => none

/-! ## Luma and chroma of signals (E-35 to E-37, E-56 to E-77) -/

/-- The bounds of a constant that is made of one number of light (E-62 to E-65). -/
def ofWeight (curve : Coded) (k : Rat) : Option Interval := curve.number k

/-- `NB`, `PB`, `NR` and `PR` (E-62 to E-65). [H.264: E.2.1/176 to 180] -/
def constants? (curve : Coded) (kr kb : Rat) : Option (Interval × Interval × Interval × Interval) := do
  let one := Interval.point 1
  return (← ofWeight curve (1 - kb), one.sub (← ofWeight curve kb), ← ofWeight curve (1 - kr), one.sub (← ofWeight curve kr))

/-- A difference over twice the constant for its sign (E-58 to E-61). Where the bounds do not say its sign it is next to 0, and between what comes of both. [H.264: E.2.1/172 to 175] -/
def part (difference below above : Interval) : Interval :=
  let of (constant : Interval) : Interval := difference.div (digits + 32) ((Interval.point 2).mul constant)
  match difference.less (.point 0) with
  | some true => of below
  | some false => of above
  | none => (of below).hull (of above)

/-- `E′Y`, `E′PB` and `E′PR` from `E′L`, `E′M` and `E′S`, in parts of 4096: E-69 to E-71, E-72 to E-74 where the function is 18, and E-75 to E-77 for the matrix 15. [H.264: E.2.1/186 to 194,
197 to 200] -/
def opponents (m : Meaning) : Rows :=
  if m.matrix = 15 then ((1638, 1638, 820), (18248, -19870, 1622), (3300, 1463, -4763))
  else if m.transfer = 18 then ((2048, 2048, 0), (3625, -7465, 3840), (9500, -9212, -288))
  else ((2048, 2048, 0), (6610, -13613, 7003), (17933, -17390, -543))

/-- `E′Y`, `E′PB` and `E′PR`, for the matrices that have them. [H.264: E.2.1/131 to 133, 166 to 168, 181 to 184] -/
def lumaChroma? (m : Meaning) (curve : Coded) (light signals : Three) : Option Three :=
  let (r, g, b) := signals
  match m.matrix with
  -- E-56 to E-61: luma is made of the light itself.
  | 10 | 13 => do
    let (kr, kb) ← m.weights?
    let y ← prime curve (sum kr (1 - kr - kb) kb 1 light)
    let (nb, pb, nr, pr) ← constants? curve kr kb
    return (y, part (b.sub y) nb pb, part (r.sub y) nr pr)
  -- E-66 to E-68
  | 11 => some (g, ((exact (986566 / 1000000)).mul b |>.sub g).mul (exact (1 / 2)), (r.sub ((exact (991902 / 1000000)).mul g)).mul (exact (1 / 2)))
  | 14 | 15 => some ((opponents m).apply 4096 signals)
  -- E-35 to E-37
  | _ => m.weights?.map fun (kr, kb) =>
    let y := sum kr (1 - kr - kb) kb 1 signals
    (y, (b.sub y).mul (exact (1 / 2 / (1 - kb))), (r.sub y).mul (exact (1 / 2 / (1 - kr))))

/-- The signals of some luma and chroma. -/
def unlumaChroma? (m : Meaning) (curve : Coded) (own : Three) : Option Three :=
  let (y, pb, pr) := own
  match m.matrix with
  | 10 | 13 => do
    let (kr, kb) ← m.weights?
    let (nb, pb', nr, pr') ← constants? curve kr kb
    let back (p below above : Interval) : Interval := y.add (((Interval.point 2).mul (if p.high < 0 then below else above)).mul p)
    let (r, b) := (back pr nr pr', back pb nb pb')
    -- Green is what is left of the light of luma.
    let (ly, lr, lb) := (← unprime curve y, ← unprime curve r, ← unprime curve b)
    let lg := ((ly.sub ((exact kr).mul lr)).sub ((exact kb).mul lb)).mul (exact (1 / (1 - kr - kb)))
    return (r, ← prime curve lg, b)
  | 11 => some ((pr.mul (.point 2)).add ((exact (991902 / 1000000)).mul y), y, ((pb.mul (.point 2)).add y).mul (exact (1000000 / 986566)))
  | 14 | 15 => (opponents m).solve 4096 own
  | _ => m.weights?.map fun (kr, kb) =>
    let b := y.add (pb.mul (exact (2 * (1 - kb))))
    let r := y.add (pr.mul (exact (2 * (1 - kr))))
    (r, ((y.sub ((exact kr).mul r)).sub ((exact kb).mul b)).mul (exact (1 / (1 - kr - kb))), b)

/-! ## As samples (E-13 to E-28, E-38 to E-55) -/

/-- `bitDepthRGB` (E-13 to E-15), for the matrices that are made of whole numbers. [H.264: E.2.1/84, 86, 88] -/
def Meaning.colorDepth (m : Meaning) : Nat := if m.matrix = 16 then m.lumaDepth - 2 else if m.matrix = 17 then m.lumaDepth - 1 else m.lumaDepth

/-- Whether the matrix 8 is the one that comes back exactly, with one bit more for chroma: then its formulas are those of 16 and 17 (E-48 to E-51), and otherwise E-41 to E-43. -/
def Meaning.isReversible (m : Meaning) : Bool := m.matrix = 16 || m.matrix = 17 || m.matrix = 8 && m.chromaDepth != m.lumaDepth

/-- `R`, `G` or `B`: a signal as a number of the color's depth, without being rounded (E-16, E-20 to E-22, E-26 to E-28). [H.264: E.2.1/90, 98 to 100, 109 to 111] -/
def scaled (m : Meaning) (signal : Interval) : Interval :=
  let most : Rat := (2 ^ m.colorDepth : Nat) - 1
  let own := if m.isFull then (exact most).mul signal else (exact ((2 : Rat) ^ ((m.colorDepth : Int) - 8))).mul (((exact 219).mul signal).add (exact 16))
  let inside (x : Dyadic) : Dyadic := if x < 0 then 0 else if x.toRat > most then (Real.ofRat 0 most).low else x
  ⟨inside own.low, inside own.high⟩

/-- The samples of luma and chroma for some light: `Y`, `Cb` and `Cr`. None for a matrix that says nothing, for light that the function has no number for or one above 1 where there is none, and where
the bounds do not say on which side of a half a number is. [H.264: E.2.1/56 to 58, 94 to 96, 105 to 107, 140 to 142, 144 to 146, 156 to 159] -/
def Meaning.samples? (m : Meaning) (light : Rat × Rat × Rat) : Option (Int × Int × Int) := do
  let curve ← m.curve?
  if !(m.hasNumber light.1 && m.hasNumber light.2.1 && m.hasNumber light.2.2) then none else
  let light : Three := (exact light.1, exact light.2.1, exact light.2.2)
  let signals ← signals? m curve light
  if !(m.isWithin signals.1 && m.isWithin signals.2.1 && m.isWithin signals.2.2) then none else
  let half : Int := (2 ^ (m.chromaDepth - 1) : Nat)
  let (r, g, b) := (scaled m signals.1, scaled m signals.2.1, scaled m signals.2.2)
  if m.matrix = 0 then
    -- E-38 to E-40
    return (← round? g, ← round? b, ← round? r)
  else if m.isReversible then
    let (r, g, b) := (← round? r, ← round? g, ← round? b)
    -- E-48 to E-51
    let cr := r - b + half
    let t := b + (cr - half) / 2
    let cb := g - t + half
    return (t + (cb - half) / 2, cb, cr)
  else if m.matrix = 8 then
    -- E-41 to E-43. What they give for chroma can be one too large, as the text's own note 6 says.
    let quarter := (r.add b).mul (exact (1 / 4))
    return (← round? ((g.mul (exact (1 / 2))).add quarter), (← round? ((g.mul (exact (1 / 2))).sub quarter)) + half, (← round? ((r.sub b).mul (exact (1 / 2)))) + half)
  else
    let (y, pb, pr) ← lumaChroma? m curve light signals
    -- E-23 to E-25, and E-17 to E-19
    let of (depth : Nat) (full limited : Rat × Rat) (x : Interval) : Option Int :=
      let (times, more) := if m.isFull then full else limited
      sample? depth ((x.mul (exact times)).add (exact more))
    let luma := (2 : Rat) ^ ((m.lumaDepth : Int) - 8)
    let chroma := (2 : Rat) ^ ((m.chromaDepth : Int) - 8)
    let most : Rat := (2 ^ m.chromaDepth : Nat) - 1
    return (← of m.lumaDepth ((2 ^ m.lumaDepth : Nat) - 1, 0) (luma * 219, luma * 16) y,
            ← of m.chromaDepth (most, half) (chroma * 224, chroma * 128) pb, ← of m.chromaDepth (most, half) (chroma * 224, chroma * 128) pr)

/-- The light that three samples stand for. The functions have no light for some numbers that samples can have, such as those below black: there it is none. [H.264: E.2.1/151 to 154, 162 to
165] -/
def Meaning.color? (m : Meaning) (y cb cr : Int) : Option Three := do
  let curve ← m.curve?
  let half : Int := (2 ^ (m.chromaDepth - 1) : Nat)
  let signal (depth : Nat) (n : Int) : Interval :=
    exact (if m.isFull then (n : Rat) / ((2 ^ depth : Nat) - 1) else ((n : Rat) / (2 : Rat) ^ ((depth : Int) - 8) - 16) / 219)
  let signals ← if m.matrix = 0 then some (signal m.colorDepth cr, signal m.colorDepth y, signal m.colorDepth cb)
    else if m.isReversible then
      -- E-52 to E-55
      let t := y - (cb - half) / 2
      let g := clip m.colorDepth (t + (cb - half))
      let b := clip m.colorDepth (t - (cr - half) / 2)
      let r := clip m.colorDepth (b + (cr - half))
      some (signal m.colorDepth r, signal m.colorDepth g, signal m.colorDepth b)
    else if m.matrix = 8 then
      -- E-44 to E-47
      let t := y - (cb - half)
      let (g, b, r) := (clip m.lumaDepth (y + (cb - half)), clip m.lumaDepth (t - (cr - half)), clip m.lumaDepth (t + (cr - half)))
      some (signal m.colorDepth r, signal m.colorDepth g, signal m.colorDepth b)
    else
      let chroma (n : Int) : Interval := exact (if m.isFull then ((n : Rat) - half) / ((2 ^ m.chromaDepth : Nat) - 1) else ((n : Rat) / (2 : Rat) ^ ((m.chromaDepth : Int) - 8) - 128) / 224)
      unlumaChroma? m curve (signal m.lumaDepth y, chroma cb, chroma cr)
  light? m curve signals

/-- spec 068 FR9: the matrices that are made of whole numbers give the samples of a color back from its luma and chroma (E-48 to E-55), for every color. -/
theorem reversible_comes_back (r g b half : Int) :
    let cr := r - b + half
    let t := b + (cr - half) / 2
    let cb := g - t + half
    let y := t + (cb - half) / 2
    let t' := y - (cb - half) / 2
    let b' := t' - (cr - half) / 2
    (t' + (cb - half), b', b' + (cr - half)) = (g, b, r) := by
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end Codecs.H264.Color
