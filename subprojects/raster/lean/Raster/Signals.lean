import Raster.CodePoints

/-!
# From light to samples, and back (ITU-T H.273, 8.3; ITU-T H.264, §E.2.1)

A picture says by three numbers how light became samples: its primaries, the function between light and numbers, and the matrix that makes luma and chroma of red, green and blue. This is the text on the matrices
from its first formula to its last one, equations 11 to 87, in its order and for all of its matrices, with one depth for luma and another for chroma. H.264 has the same formulas for its sequences, E-1 to E-77. The numbers in
the comments are those of H.273.

The text makes samples of light. `samples?` does so, and `color?` goes the other way, which the text writes out for the matrices 8, 16 and 17 alone (54 to 57, 62 to 65); for the others it
is the formulas solved for what they were given. Roots, powers and logarithms are real numbers: each is between two bounds here, and nothing is rounded but by the text's own `Round`.

`Raster.Luma` has the matrices that need no function between light and numbers, for whoever has red, green and blue as numbers already: fractions are enough there, and nothing has bounds.
-/

namespace Raster.Signals

open Raster.Real (Interval)

/-- What a picture says of its colors: the depths of its samples, whether these use all of their values, and the numbers of Tables 2, 3 and 4. [H.273: 8.3/2, 8; H.264: E.2.1/44] -/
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

/-- `Round( x )`: to the nearest whole number, a half away from zero (equation 8). None when the bounds do not say which one it is. -/
def round? (x : Interval) : Option Int :=
  let (a, b) := (roundAway x.low.toRat, roundAway x.high.toRat)
  if a = b then some a else none

/-- `Clip3( 0, ( 1 << depth ) − 1, x )`, which are `Clip1Y` and `Clip1C` for the two depths. -/
def clip (depth : Nat) (x : Int) : Int := max 0 (min ((2 ^ depth : Nat) - 1) x)

/-- `Clip1( Round( x ) )`. Pure blue in all values of 8 bits is 255.5, of which the bounds do not say the side, but both sides are 255 then. -/
def sample? (depth : Nat) (x : Interval) : Option Int :=
  let (a, b) := (clip depth (roundAway x.low.toRat), clip depth (roundAway x.high.toRat))
  if a = b then some a else none

/-! ## From light to signals (equations 11 to 22) -/

/-- Whether Table 3 has a number for so much light: for most functions from none up to full light, for 12 from a quarter below none to a third above full, and for 11, and 13 but with the matrix 0,
for all of it. Those of a display, 4, 5, 16 and 17, have one for all light that there is. Full light is in all of them, for it is what white has, although two rows, 8 and 13, say `1 > Lc`. -/
def Meaning.hasNumber (m : Meaning) (light : Rat) : Bool := match m.transfer with
  | 11 => true
  | 12 => -1 / 4 ≤ light && light < 133 / 100
  | 13 => m.matrix != 0 || 0 ≤ light && light ≤ 1
  | 4 | 5 | 16 | 17 => 0 ≤ light
  | _ => 0 ≤ light && light ≤ 1

/-- Whether the signals of red, green and blue are from 0 to 1, whatever light the function has a number for: but for 11 and 12, and for 13 with a matrix that is not 0, they are. For those of the
matrices 14 and 15 the text has no range. [H.273: 8.3/19, 20; H.264: E.2.1/65, 66] -/
def Meaning.isWithin (m : Meaning) (signal : Interval) : Bool :=
  m.transfer = 11 || m.transfer = 12 || m.transfer = 13 && m.matrix != 0 || m.matrix = 14 || m.matrix = 15 || 0 ≤ signal.high && signal.low ≤ 1

/-- `( x )′`, the function of Table 3. Which one the number 13 has goes by the matrix, too. [H.264: 5.7/23/1, 2] -/
def Meaning.curve? (m : Meaning) : Option Coded := (Curve.ofCode? m.transfer m.matrix).map (.of · digits)

/-- `( x )′` for a number between two bounds: the functions grow. Full light is exactly 1 but in two of them: that of 17 is meant for less light, and the constants of 18 make a number near to it.
[H.264: E.2.1/59, 61 to 63] -/
def prime (curve : Coded) (x : Interval) : Option Interval :=
  if x.isPoint && x.low = 1 && curve.curve != .hybrid && !(curve.curve matches .power _ 1 | .power _ _) then some (.point 1)
  else do return ⟨(← curve.number x.low.toRat).low, (← curve.number x.high.toRat).high⟩

/-- The light that has this number. -/
def unprime (curve : Coded) (v : Interval) : Option Interval := do return ⟨(← curve.light v.low.toRat).low, (← curve.light v.high.toRat).high⟩

/-- `EL`, `EM` and `ES` from red, green and blue, in parts of 4096: for the matrix 14 (equations 14 to 16), and for 15 (17 to 19). [H.273: 8.3/23 to 30; H.264: E.2.1/69 to 76] -/
def cones (matrix : Nat) : Rows :=
  if matrix = 14 then ((1688, 2146, 262), (683, 2951, 462), (99, 309, 3688))
  else ((1747, 2169, 180), (673, 3029, 394), (50, 207, 3839))

/-- The signals of some light: `E′R`, `E′G` and `E′B` (equations 11 to 13), or with the matrices 14 and 15 `E′L`, `E′M` and `E′S` (20 to 22). [H.273: 8.3/21, 31 to 34; H.264: E.2.1/67, 78 to 80] -/
def signals? (m : Meaning) (curve : Coded) (light : Three) : Option Three :=
  each (prime curve) (if m.matrix = 14 || m.matrix = 15 then (cones m.matrix).apply 4096 light else light)

/-- The light of some signals. -/
def light? (m : Meaning) (curve : Coded) (signals : Three) : Option Three := do
  let light ← each (unprime curve) signals
  if m.matrix = 14 || m.matrix = 15 then (cones m.matrix).solve 4096 light else some light

/-- How much of red and of blue is in luma. -/
def Meaning.weights? (m : Meaning) : Option (Rat × Rat) := Luma.weights? m.matrix (Primaries.ofCode? m.primaries)

/-! ## Luma and chroma of signals (equations 45 to 47 and 66 to 87) -/

/-- The bounds of a constant that is made of one number of light (equations 72 to 75). -/
def ofWeight (curve : Coded) (k : Rat) : Option Interval := curve.number k

/-- `NB`, `PB`, `NR` and `PR` (equations 72 to 75). [H.273: 8.3/128 to 132; H.264: E.2.1/176 to 180] -/
def constants? (curve : Coded) (kr kb : Rat) : Option (Interval × Interval × Interval × Interval) := do
  let one := Interval.point 1
  return (← ofWeight curve (1 - kb), one.sub (← ofWeight curve kb), ← ofWeight curve (1 - kr), one.sub (← ofWeight curve kr))

/-- A difference over twice the constant for its sign (equations 68 to 71). Where the bounds do not say its sign it is next to 0, and between what comes of both. [H.273: 8.3/124 to 127; H.264: E.2.1/172 to 175] -/
def part (difference below above : Interval) : Interval :=
  let of (constant : Interval) : Interval := difference.div (digits + 32) ((Interval.point 2).mul constant)
  match difference.less (.point 0) with
  | some true => of below
  | some false => of above
  | none => (of below).hull (of above)

/-- `E′Y`, `E′PB` and `E′PR` from `E′L`, `E′M` and `E′S`, in parts of 4096: equations 79 to 81, 82 to 84 where the function is 18, and 85 to 87 for the matrix 15. [H.273: 8.3/138 to 146, 149 to 152; H.264: E.2.1/186 to 194,
197 to 200] -/
def opponents (m : Meaning) : Rows :=
  if m.matrix = 15 then ((1638, 1638, 820), (18248, -19870, 1622), (3300, 1463, -4763))
  else if m.transfer = 18 then ((2048, 2048, 0), (3625, -7465, 3840), (9500, -9212, -288))
  else ((2048, 2048, 0), (6610, -13613, 7003), (17933, -17390, -543))

/-- `E′Y`, `E′PB` and `E′PR`, for the matrices that have them. [H.264: E.2.1/131 to 133, 166 to 168, 181 to 184] -/
def lumaChroma? (m : Meaning) (curve : Coded) (light signals : Three) : Option Three :=
  let (r, g, b) := signals
  match m.matrix with
  -- Equations 66 to 71: luma is made of the light itself.
  -- [H.273: 8.3/119 to 121]
  | 10 | 13 => do
    let (kr, kb) ← m.weights?
    let y ← prime curve (sum kr (1 - kr - kb) kb 1 light)
    let (nb, pb, nr, pr) ← constants? curve kr kb
    return (y, part (b.sub y) nb pb, part (r.sub y) nr pr)
  -- Equations 76 to 78.
  -- [H.273: 8.3/133 to 136]
  | 11 => some (g, ((exact (986566 / 1000000)).mul b |>.sub g).mul (exact (1 / 2)), (r.sub ((exact (991902 / 1000000)).mul g)).mul (exact (1 / 2)))
  | 14 | 15 => some ((opponents m).apply 4096 signals)
  -- Equations 45 to 47.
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

/-! ## As samples (equations 23 to 38 and 48 to 65) -/

/-- `BitDepthRGB`, for the matrices that are made of whole numbers. -/
def Meaning.colorDepth (m : Meaning) : Nat := Luma.colorBits m.matrix m.lumaDepth

/-- Whether the matrix 8 is the one that comes back exactly, with one bit more for chroma: then its formulas are those of 16 and 17 (equations 58 to 61), and otherwise 51 to 53. [H.273: 8.3/96, 108] -/
def Meaning.isReversible (m : Meaning) : Bool := m.matrix = 16 || m.matrix = 17 || m.matrix = 8 && m.chromaDepth != m.lumaDepth

/-- `R`, `G` or `B`: a signal as a number of the color's depth, without being rounded (equations 26 to 29 and 33 to 35). [H.264: E.2.1/90, 98 to 100, 109 to 111] -/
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
    -- Equations 48 to 50.
    return (← round? g, ← round? b, ← round? r)
  else if m.isReversible then
    let (r, g, b) := (← round? r, ← round? g, ← round? b)
    -- Equations 58 to 61.
    let cr := r - b + half
    let t := b + (cr - half) / 2
    let cb := g - t + half
    return (t + (cb - half) / 2, cb, cr)
  else if m.matrix = 8 then
    -- Equations 51 to 53. What they give for chroma can be one too large, as the text's own third note says, and the sixth one of H.264.
    let quarter := (r.add b).mul (exact (1 / 4))
    return (← round? ((g.mul (exact (1 / 2))).add quarter), (← round? ((g.mul (exact (1 / 2))).sub quarter)) + half, (← round? ((r.sub b).mul (exact (1 / 2)))) + half)
  else
    let (y, pb, pr) ← lumaChroma? m curve light signals
    -- Equations 36 to 38, and 30 to 32.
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
      -- Equations 62 to 65.
      let t := y - (cb - half) / 2
      let g := clip m.colorDepth (t + (cb - half))
      let b := clip m.colorDepth (t - (cr - half) / 2)
      let r := clip m.colorDepth (b + (cr - half))
      some (signal m.colorDepth r, signal m.colorDepth g, signal m.colorDepth b)
    else if m.matrix = 8 then
      -- Equations 54 to 57.
      let t := y - (cb - half)
      let (g, b, r) := (clip m.lumaDepth (y + (cb - half)), clip m.lumaDepth (t - (cr - half)), clip m.lumaDepth (t + (cr - half)))
      some (signal m.colorDepth r, signal m.colorDepth g, signal m.colorDepth b)
    else
      let chroma (n : Int) : Interval := exact (if m.isFull then ((n : Rat) - half) / ((2 ^ m.chromaDepth : Nat) - 1) else ((n : Rat) / (2 : Rat) ^ ((m.chromaDepth : Int) - 8) - 128) / 224)
      unlumaChroma? m curve (signal m.lumaDepth y, chroma cb, chroma cr)
  light? m curve signals

/-- spec 065 FR5, spec 068 FR9: the matrices that are made of whole numbers give the samples of a color back from its luma and chroma (equations 58 to 65), for every color. -/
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

end Raster.Signals
