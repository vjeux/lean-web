/- Ported from libjpeg-turbo 3.2.2, and under its licenses, which are in `spec-data/libjpeg-turbo/3.2.2/LICENSE.md` with what is changed. This software is based in part on the work of the Independent JPEG Group. -/
import Images.Jpeg.Libjpeg.Reader

/-!
# How libjpeg-turbo reads the data of a scan

Where a marker comes too early the bits behind it are zeros. The unit in which that happens is decoded to its end, and the ones after it stay as they are up to the next restart marker. Bits that are no code stand for 0,
a run beyond the last coefficient puts its number on the last one, and a coefficient keeps the lowest 16 bits of a number.

All of this works on one block, the one at which `Reader.numbers` stands. `one` is what the lowest bit of a scan counts, `2^Al`. No number here comes near the 64 bits that it has: a DC coefficient is a sum of fewer than `2^30`
differences of 16 bits.
-/

namespace Images.Jpeg.Libjpeg

open Images.Gen.Jpeg

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jutils.c#L59-L70
/-- The place of coefficient `k` of the zig-zag sequence in its block. Those behind the last one have its place. -/
@[inline] def place (k : Nat) : Nat := if h : k < 64 then places[k] else 63
where
  places : Vector Nat 64 := .ofFn fun k => placeOf k.val

/-- Set coefficient `k` of the zig-zag sequence. It keeps the lowest 16 bits. -/
@[inline] def put (k : Nat) (v : Int64) : R Unit := modify fun r => { r with numbers := r.numbers.set (place k) v.toUInt64.toUInt16 }
@[inline] def coefficient (k : Nat) : R Int64 := do return ((← get).numbers.get (place k)).toInt16.toInt64

/-! ## Huffman codes -/

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L142-L261
/-- The tables to decode with. None for codes that cannot be, one whose bits are all 1 among them, and none when a number is above `highest`. -/
def codesOf (table : Huffman) (highest : Nat := 255) : Option Codes := Id.run do
  let mut own : Codes := { short := .replicate 256 0, most := (Array.replicate 17 (-1)).push 0xFFFFF, offset := .replicate 18 0, symbols := table.HUFFVAL }
  let mut code : Nat := 0
  let mut p : Nat := 0
  for l in [1:17] do
    let count := table.BITS.getD (l - 1) 0
    own := { own with offset := own.offset.set! l ((p : Int) - code) }
    for _ in [0:count] do
      if l ≤ 8 then
        for i in [0:2 ^ (8 - l)] do own := { own with short := own.short.setIfInBounds (code * 2 ^ (8 - l) + i) (l * 256 + table.HUFFVAL.getD p 0) }
      code := code + 1
      p := p + 1
    if 0 < count then own := { own with most := own.most.set! l (code - 1) }
    if 2 ^ l ≤ code then return none
    code := code * 2
  return if table.HUFFVAL.any (highest < ·) then none else some own

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L322-L331
/-- The place of the first byte that is not `FF`. -/
def Reader.behindFill (r : Reader) (i : Nat) : Nat := go (r.data.size + 3 - min i r.data.size) i
where
  go : Nat → Nat → Nat
    | 0, i => i
    | more + 1, i => if r.at_ i = 0xFF then go more (i + 1) else i

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L301-L354
/-- Read data until there are at least 57 bits, or a marker stands there. -/
def gather : Nat → Reader → Reader
  | 0, r => r
  | more + 1, r =>
    if 57 ≤ r.left || r.unread ≠ 0 then r
    else
      let c := r.at_ r.next
      if c ≠ 0xFF then gather more { r with next := r.next + 1, bits := r.bits <<< 8 ||| c.toUInt64, left := r.left + 8 }
      else
        let i := r.behindFill (r.next + 1)
        if r.at_ i = 0 then gather more { r with next := i + 1, bits := r.bits <<< 8 ||| 0xFF, left := r.left + 8 } else { r with next := i + 1, unread := r.at_ i }

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L391-L409
/-- So many bytes as the faster decoder reads them. In front of a marker it goes on with zeros. -/
def gatherFast : Nat → Reader → Reader
  | 0, r => r
  | more + 1, r =>
    let c := r.at_ r.next
    let own := r.at_ (r.next + 1)
    let left := r.left + 8
    if c ≠ 0xFF then gatherFast more { r with next := r.next + 1, bits := r.bits <<< 8 ||| c.toUInt64, left }
    else if own = 0 then gatherFast more { r with next := r.next + 2, bits := r.bits <<< 8 ||| 0xFF, left }
    else gatherFast more { r with bits := r.bits <<< 8, left, unread := own }

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L414-L417
/-- What the faster decoder does in front of each code and each number: it has at least 17 bits then. -/
@[inline] def fillFast : R Unit := do
  let r ← get
  if r.isFast && r.left ≤ 16 then modify (gatherFast 6)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.h#L160-L166
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L361-L374
/-- There are at least `n` bits then, up to 57. Those behind a marker are zeros. -/
@[inline] def need (n : Nat) : R Unit := do
  if (← get).left < n then
    modify (more n)
    orWait
where
  more (n : Nat) (r : Reader) : Reader :=
    let r := gather 8 r
    if r.left < n then { r with isShort := true, isDamaged := true, bits := r.bits <<< (57 - r.left).toUInt64, left := 57 } else r

/-- The next bits as a number. -/
@[inline] def take (n : Nat) : R UInt64 := do
  need n
  modifyGet fun r => ((r.bits >>> (r.left - n).toUInt64) &&& ((1 <<< n.toUInt64) - 1), { r with left := r.left - n })

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.h#L200-L244
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L435-L471
/-- What the next code stands for. When no code has these bits, 17 of them are passed over and stand for 0. -/
def symbol (t : Codes) : R Nat := do
  fillFast
  if (← get).left < 8 then
    modify (gather 8)
    orWait
  let r ← get
  let hasEight := 8 ≤ r.left
  let found := if hasEight then t.short[((r.bits >>> (r.left - 8).toUInt64) &&& 255).toNat]! else 0
  if found ≠ 0 then
    modify fun r => { r with left := r.left - found / 256 }
    return found % 256
  let first := if hasEight then 9 else 1
  longer (18 - first) first (← take first).toNat
where
  longer : Nat → Nat → Int → R Nat
    | 0, _, _ => return 0
    | more + 1, l, code => do
      if t.most[l]! < code then longer more (l + 1) (2 * code + (← take 1).toNat)
      else if 16 < l then
        modify fun r => { r with isDamaged := r.isDamaged || !r.isFast }
        return 0
      else return t.symbols.getD (code + t.offset[l]!).toNat 0

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L483-L484
/-- The next number of a category: `s` bits, of which the smaller half stands for the numbers below 0. -/
@[inline] def number (s : Nat) : R Int64 := do
  if s = 0 then return 0
  fillFast
  let x ← take s
  let half : UInt64 := 1 <<< (s - 1).toUInt64
  return if x < half then x.toInt64 - (2 * half).toInt64 + 1 else x.toInt64

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L572-L592
/-- The DC coefficient of a component's next block. -/
@[inline] def dcNumber (c : Nat) (t : Codes) : R Int64 := do
  let v := (← number (← symbol t)) + (← get).last[c]!.toInt64
  modify fun r => { r with last := r.last.set! c v.toInt }
  return v

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdhuff.c#L603-L624
/-- The AC coefficients of a block, from `k` on. -/
def sequentialBand (t : Codes) : Nat → Nat → R Unit
  | 0, _ => return
  | more + 1, k => do
    if 64 ≤ k then return
    let RS ← symbol t
    let (run, s) := (RS / 16, RS % 16)
    if s ≠ 0 then
      put (k + run) (← number s)
      sequentialBand t more (k + run + 1)
    else if run = 15 then sequentialBand t more (k + 16)

/-- How many blocks a code for so many ends, with the bits behind it. -/
@[inline] def endRun (run : Nat) : R Nat := do
  if run = 0 then return 1
  return ((1 <<< run.toUInt64) + (← take run)).toNat

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdphuff.c#L396-L428
/-- The first scan of a band. -/
def firstBand (Se : Nat) (one : Int64) (t : Codes) : Nat → Nat → R Unit
  | 0, _ => return
  | more + 1, k => do
    if Se < k then return
    let RS ← symbol t
    let (run, s) := (RS / 16, RS % 16)
    if s ≠ 0 then
      put (k + run) ((← number s) * one)
      firstBand Se one t more (k + run + 1)
    else if run = 15 then firstBand Se one t more (k + 16)
    else
      let run ← endRun run
      modify fun r => { r with run := run - 1 }

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdphuff.c#L580-L587
/-- One more bit for a coefficient that is not 0, if the next bit says so and it doesn't have it already. -/
@[inline] def refine (k : Nat) (one value : Int64) : R Unit := do
  if (← take 1) = 1 then if value &&& one = 0 then put k (if 0 ≤ value then value + one else value - one)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdphuff.c#L576-L593
/-- Go over the coefficients from `k` on, each of which gets its bit unless it is 0, up to the one that is 0 behind `zeros` others. It answers where that is. -/
def passOver (Se : Nat) (one : Int64) : Nat → Nat → Nat → R Nat
  | 0, k, _ => return k
  | more + 1, k, zeros => do
    if Se < k then return k
    let value ← coefficient k
    if value ≠ 0 then
      refine k one value
      passOver Se one more (k + 1) zeros
    else if zeros = 0 then return k
    else passOver Se one more (k + 1) (zeros - 1)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdphuff.c#L547-L626
/-- A later scan of a band. -/
def laterBand (Se : Nat) (one : Int64) (t : Codes) : Nat → Nat → R Unit
  | 0, _ => return
  | more + 1, k => do
    if 0 < (← get).run then
      -- Nothing new up to the end of the band, but the old ones get their bits.
      discard <| passOver Se one 64 k 64
      modify fun r => { r with run := r.run - 1 }
    else if k ≤ Se then
      let RS ← symbol t
      let (run, s) := (RS / 16, RS % 16)
      if s ≠ 0 then
        if s ≠ 1 then modify fun r => { r with isDamaged := true }
        let value := if (← take 1) = 1 then one else -one
        let k ← passOver Se one 64 k run
        put k value
        modify fun r => { r with fresh := k :: r.fresh }
        laterBand Se one t more (k + 1)
      else if run = 15 then
        let k ← passOver Se one 64 k 15
        laterBand Se one t more (k + 1)
      else
        let run ← endRun run
        modify fun r => { r with run }
        laterBand Se one t more k

/-! ## The arithmetic coder -/

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jaricom.c#L35-L157
/-- For each state Qe, the next one after the more probable symbol and after the other one, and whether that changes the more probable symbol: `Qe * 2¹⁶ + next * 2⁸ + changes * 2⁷ + next`. The last one stays. -/
def estimates : Array UInt32 :=
  (states.map fun s => (s.qe * 65536 + s.nextMps * 256 + s.switchMps * 128 + s.nextLps).toUInt32).push (0x5A1D * 65536 + 113 * 256 + 113)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdarith.c#L123-L155
/-- Read as many bits as it takes to have the interval above a half again. -/
def widen : Nat → Reader → Reader
  | 0, r => r
  | more + 1, r =>
    if 0x8000 ≤ r.A then r
    else
      let CT := r.CT - 1
      if 0 ≤ CT then widen more { r with CT, A := 2 * r.A }
      else
        let (r, data) : Reader × Nat :=
          if r.unread ≠ 0 then (r, 0)
          else
            let c := r.at_ r.next
            if c ≠ 0xFF then ({ r with next := r.next + 1 }, c)
            else
              let i := r.behindFill (r.next + 1)
              if r.at_ i = 0 then ({ r with next := i + 1 }, 0xFF) else ({ r with next := i + 1, unread := r.at_ i }, 0)
        let C := r.C * 256 + data.toUInt64
        let CT := CT + 8
        if 0 ≤ CT then widen more { r with C, CT, A := 2 * r.A }
        else if CT = -1 then widen more { r with C, CT := 0, A := 0x10000 }
        else widen more { r with C, CT := CT + 1, A := 2 * r.A }

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdarith.c#L160-L190
/-- The next decision with the context at a place. -/
def decide (at_ : Nat) : R Bool := modifyGet fun r =>
  let r := if 0x8000 ≤ r.A then r else widen 40 r
  let own : UInt8 := r.states[at_]!
  let isOne : Bool := 128 ≤ own
  let row := estimates[(own &&& 127).toNat]!
  let Qe := (row >>> 16).toUInt64
  let least := r.A - Qe
  let bound := least <<< r.CT.toUInt64
  let highest : UInt8 := own &&& 128
  let mps : UInt8 := highest ^^^ (row >>> 8).toUInt8
  let lps : UInt8 := highest ^^^ row.toUInt8
  if bound ≤ r.C then
    if least < Qe then (isOne, { r with C := r.C - bound, A := Qe, states := Compression.setByte r.states at_ mps })
    else (!isOne, { r with C := r.C - bound, A := Qe, states := Compression.setByte r.states at_ lps })
  else if least < 0x8000 then
    if least < Qe then (!isOne, { r with A := least, states := Compression.setByte r.states at_ lps })
    else (isOne, { r with A := least, states := Compression.setByte r.states at_ mps })
  else (isOne, { r with A := least })

/-- Where the contexts of a table are, and the one that stays. -/
def dcAt (table : Nat) : Nat := 64 * table
def acAt (table : Nat) : Nat := 1024 + 256 * table
def fixed : Nat := 5120

/-- The data make no sense any more: nothing up to the next restart marker. -/
def giveUp : R Bool := do
  modify fun r => { r with CT := -1 }
  return false

/-- How large a number is, as a power of 2: twice as much for each decision, whose contexts stand one behind the other. None when it's too large. -/
def growing : Nat → Nat → Nat → R (Option (Nat × Nat))
  | 0, _, _ => return none
  | more + 1, m, at_ => do
    if ← decide at_ then if 2 * m = 0x8000 then return none else growing more (2 * m) (at_ + 1)
    else return some (m, at_)

/-- The bits below the highest one. -/
def lower (at_ : Nat) : Nat → Nat → Nat → R Nat
  | 0, _, v => return v
  | more + 1, m, v => do
    let m := m / 2
    if m = 0 then return v
    lower at_ more m (if ← decide at_ then v + m else v)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdarith.c#L276-L313
/-- The next DC difference of a component. The answer is whether the data go on. -/
def dcDecision (c table : Nat) : R Bool := do
  let at_ := dcAt table + (← get).contexts[c]!
  if !(← decide at_) then
    modify fun r => { r with contexts := r.contexts.set! c 0 }
    return true
  let isNegative ← decide (at_ + 1)
  let at_ := at_ + if isNegative then 3 else 2
  let found ← if ← decide at_ then growing 16 1 (dcAt table + 20) else pure (some (0, at_))
  let some (m, at_) := found | giveUp
  let own := (← get).conditions[table]!
  let context := if m < 2 ^ own.L / 2 then 0 else (if 2 ^ own.U / 2 < m then 12 else 4) + if isNegative then 4 else 0
  let v := (← lower (at_ + 14) 16 m m) + 1
  modify fun r => { r with contexts := r.contexts.set! c context, last := r.last.modify c fun last => (last + if isNegative then -(v : Int) else v) % 65536 }
  return true

/-- How large a coefficient is: two decisions with one context, and for a larger one those of `more`. -/
def coefficientSize (at_ more : Nat) : R (Option (Nat × Nat)) := do
  if !(← decide at_) then return some (0, at_)
  if !(← decide at_) then return some (1, at_)
  growing 16 2 more

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdarith.c#L353-L392
/-- The coefficients of a block from `k` to `Se`. -/
def bandDecisions (Se table : Nat) (one : Int64) : Nat → Nat → R Bool
  | 0, _ => return true
  | more + 1, k => do
    if Se < k then return true
    if ← decide (acAt table + 3 * (k - 1)) then return true
    let some k ← zeros 64 k | giveUp
    let isNegative ← decide fixed
    let more_ := if k ≤ (← get).conditions[table]!.Kx then 189 else 217
    let some (m, at_) ← coefficientSize (acAt table + 3 * (k - 1) + 2) (acAt table + more_) | giveUp
    let v := ((← lower (at_ + 14) 16 m m) + 1).toInt64 * one
    put k (if isNegative then -v else v)
    bandDecisions Se table one more (k + 1)
where
  /-- Where the next number is that is not 0, or none when the band ends before it. -/
  zeros : Nat → Nat → R (Option Nat)
    | 0, _ => return none
    | more + 1, k => do
      if ← decide (acAt table + 3 * (k - 1) + 1) then return some k
      if Se ≤ k then return none
      zeros more (k + 1)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdarith.c#L465-L495
/-- A later scan of a band. `last` is where its last number is that is not 0 yet. -/
def laterDecisions (Se table last : Nat) (one : Int64) : Nat → Nat → R Bool
  | 0, _ => return true
  | more + 1, k => do
    if Se < k then return true
    if last < k then if ← decide (acAt table + 3 * (k - 1)) then return true
    let some k ← next 64 k | giveUp
    laterDecisions Se table last one more (k + 1)
where
  next : Nat → Nat → R (Option Nat)
    | 0, _ => return none
    | more + 1, k => do
      let at_ := acAt table + 3 * (k - 1)
      let value ← coefficient k
      if value ≠ 0 then
        if ← decide (at_ + 2) then put k (if value < 0 then value - one else value + one)
        return some k
      if ← decide (at_ + 1) then
        put k (if ← decide fixed then -one else one)
        return some k
      if Se ≤ k then return none
      next more (k + 1)

end Images.Jpeg.Libjpeg
