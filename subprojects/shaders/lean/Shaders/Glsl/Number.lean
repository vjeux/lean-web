import Shaders.Glsl.Type
import Shaders.Wgsl.Pack
import Shaders.Wgsl.Reorder

/-!
# Numbers

What operators and conversions make of scalars (GLSL ES 3.00 §4.1.3, §4.5.1, §4.5.2, §5.4.1, §5.9 and §5.11), each result with bounds of all that the text allows. A result that the text calls undefined has
no bounds, and a number is taken all the same. The units are those of GLSL ES 3.00.
-/

namespace Shaders.Glsl

open Raster.Real
open Shaders.Wgsl (Accuracy)

/-! ## Floating point numbers -/

/-- How a result is rounded in a precision. Of `highp` the numbers are those of binary32 [4.5.1/1, 33, 42; 12.3/5; 12.4/4]. Of `mediump` a number has 10 digits behind its first one at least [4.5.1/45, 47], and as many
as `highp` at most [4.5.1/34, 55, 56; 12.3/12]: rounded up or down to 10 digits are bounds of all of these. [4.1.4/5; 4.5.1/44] -/
def Precision.format : Precision → Format
  | .highp => binary32
  | _ => ⟨8, 10⟩

/-- Bounds of what some exact results can be in a precision. `highp` has infinities beyond its greatest number [4.5.1/2, 3], and flushes what is less than its least normal number to 0 if it likes
[4.5.1/5]. `mediump` goes up to 2^14 and down to 2^-14 at least [4.5.1/46], and `lowp` up to 2, with an error of 2^-8 [4.5.1/49 to 52]; beyond that there are no bounds. [4.5.1/59] -/
def Precision.holds (p : Precision) (i : Interval) : Option Interval := match p with
  | .highp => Wgsl.roundedRange binary32 i
  | .mediump => if i.abs.high ≥ twoTo 14 then none else
      let r : Interval := ⟨p.format.down i.low, p.format.up i.high⟩
      some (if 0 < r.low ∧ r.low < twoTo (-14) then ⟨0, r.high⟩ else if r.high < 0 ∧ -twoTo (-14) < r.high then ⟨r.low, 0⟩ else r)
  | .lowp => if i.abs.high ≥ 2 then none else some (i.widen (twoTo (-8)))

/-- The table of §4.5.1: how far the result of an operation with highp numbers can be from the exact one [4.5.1/11, 12; 12.35/6]. What it does not have, and what is no equation of these, has no defined precision
[4.5.1/29, 30]. -/
def accuracyOf : String → Option Accuracy
  -- [4.5.1/14; 12.4/20], with the rounding mode that nobody knows [4.5.1/6, 26]
  | "+" | "-" | "*" => some .rounded
  -- [4.5.1/16]
  | "/" => some (.ulp (5 / 2))
  -- [4.5.1/20]
  | "exp" | "exp2" => some (.ulpOf 3 2)
  -- [4.5.1/24]
  | "inverseSqrt" => some (.ulp 2)
  | _ => none

/-- An infinity that the text asks for, and no finite number [4.5.1/2 to 4; 4.1.4/24; 12.4/9]: none is between its bounds. `isSigned`: whether its sign is asked for too. -/
def infinite (isNegative isSigned : Bool) : Approx := .float (.infinity isNegative) (some (if isSigned then ⟨1, -1⟩ else ⟨2, -2⟩)) none

/-- Of such an infinity whether it is negative, and whether its sign is sure. -/
def infinityOf : Approx → Option (Bool × Bool)
  | .float (.infinity isNegative) (some i) _ => if i.high < i.low then some (isNegative, i.low = 1) else none
  | _ => none

/-- Bounds of a product also where it is worked out by adding one factor again and again [5.11/5]: if the other one is a whole number, each of so many sums can be rounded. Where all of them are
numbers of the type, they are exact. -/
def repeated (p : Precision) (i j product : Interval) : Option Interval :=
  let digits := p.format.fractionBits
  let count (n x : Interval) : Dyadic :=
    if !n.isPoint ∨ (floor n.low : Dyadic) ≠ n.low ∨ abs n.low ≤ 3 then 0
    else match x.isPoint, x.low with
      | true, .zero => 0
      | true, .ofOdd m _ _ => if (floor n.low).natAbs * m.natAbs ≤ 2 ^ (digits + 1) then 0 else abs n.low
      | false, _ => abs n.low
  let n := greatest (count i j) (count j i)
  if n = 0 then some product
  else if p = .lowp then some (product.widen (n * twoTo (-8)))
  else if n * twoTo (-digits) ≥ 1 then none
  else some (product.widen (n * twoTo (-digits) * product.abs.high))

/-- The value and the bounds of a number; an infinity has none. -/
def numberOf : Approx → Extended × Option Interval
  | .float x i _ => (x, i.bind fun i => if i.high < i.low then none else some i)
  | _ => (.nan none, none)

/-- A zero that an operation has made: it can be a negative one, for the two can be interchanged [4.5.1/3; 12.4/10]. Any other zero is positive. -/
def zeroMade (x : Approx) : Approx := match x with
  | .float (.finite v) i none => if v = 0 then .float (.finite v) i (some (Wgsl.Operations.leaf true (.point 0))) else x
  | x => x

/-- Whether a number is 0, and not a negative zero. -/
def isPositiveZero : Approx → Bool
  | .float (.finite v) (some i) made => v = 0 && i.isPoint && made.isNone
  | _ => false

/-- Any number, of which this one is taken. [4.6.4/1] -/
def open_ (x : Extended) : Approx := .float x none none

/-- A number of which nobody says how exact it is [4.5.1/29, 30]: any one of the type, of which this one is taken. It has been given all the same, and so is no undefined value [4.6.4/5]. -/
def vague (x : Extended) : Approx := match x with
  | .finite _ => .float x (some ⟨-binary32.greatest, binary32.greatest⟩) none
  | _ => open_ x

/-- An operation of highp numbers by its name in the library. The result that is taken is the one nearest to the exact one. [4.1.4/6; 4.5.1/8] -/
def highpOperation (name : String) (all : List Approx) : Approx :=
  let values := all.map (numberOf · |>.1)
  match Wgsl.operation binary32 name with
  | none => open_ (.nan none)
  | some o =>
    let x := (o.exact values).nearest binary32
    let isKnown (a : Approx) : Bool := (infinityOf a).any (·.2) || (numberOf a).2.any (·.isPoint)
    if all.any fun a => (infinityOf a).isSome then
      -- With an infinity it is as IEEE 754 says [4.5.1/3], and a NaN need not be made [4.5.1/9, 10; 12.4/13].
      if !all.all isKnown then open_ x
      else match x with
        | .finite v => .float (.finite v) (some (.point v)) none
        | .infinity isNegative => infinite isNegative true
        | x => open_ x
    else
    let ranges := (all.map (numberOf · |>.2)).mapM id
    let exact := (ranges.map (·.map (Wgsl.flushed binary32))).bind o.bounds
    let exact := match name, ranges, exact with
      | "*", some [i, j], some e => repeated .highp i j e
      | _, _, e => e
    let of (a : Accuracy) : Option Interval := (a.allows binary32 (fun _ => none) exact (fun _ => .any)).range
    let range := match name, ranges with
      -- Between 0.5 and 2 the error of a logarithm is less than 2^-21, and outside 3 units in the last place [4.5.1/21, 22].
      | "log", some [i] | "log2", some [i] =>
        let inside : Interval := ⟨greatest i.low (twoTo (-1)), least i.high 2⟩
        if inside.high < inside.low then of (.ulp 3)
        else if twoTo (-1) ≤ i.low ∧ i.high ≤ 2 then of (.absolute (1 / 2 ^ 21))
        else do return (← of (.ulp 3)).hull (← of (.absolute (1 / 2 ^ 21)))
      -- The quotient's bounds are for divisors between 2^-126 and 2^126 [4.5.1/16].
      | "/", some [i, b] =>
        if b.abs.low < twoTo (-126) ∨ twoTo 126 < b.abs.high then none
        else do
          -- It can also be a product with the reciprocal [5.11/6].
          let inverse ← ((Accuracy.ulp (5 / 2)).allows binary32 (fun _ => none) ((Wgsl.operation binary32 "/").bind (·.bounds [.point 1, b])) (fun _ => .any)).range
          return (← of (.ulp (5 / 2))).hull (← Wgsl.roundedRange binary32 (i.mul inverse))
      | "exp", some [i] | "exp2", some [i] => ((Accuracy.ulpOf 3 2).allows binary32 (fun _ => some i) exact (fun _ => .any)).range
      -- Results that are numbers of the type again: no rounding is needed for them.
      | _, _ => if name ∈ ["neg", "abs", "max", "min", "clamp", "sign", "floor", "ceil", "trunc", "step"] then exact else (accuracyOf name).bind of
    match name, all, ranges with
    -- What is not 0 divided by 0 is an infinity. It is positive where the sign of zeros is not kept, so for a positive zero nothing else comes of a positive number [4.5.1/4].
    | "/", [_, b], some [i, j] =>
      if j = .point 0 ∧ !Raster.Real.Interval.has i 0 then infinite (i.high < 0) (0 < i.low ∧ isPositiveZero b)
      -- What IEEE 754 makes 0 is 0 [4.5.1/3].
      else if i = .point 0 ∧ !Raster.Real.Interval.has j 0 then zeroMade (.ofFloat 0)
      else zeroMade (Wgsl.Approx.madeBy binary32 name all (.float x (match x with | .finite _ => range | _ => none) none))
    | _, _, _ => zeroMade (Wgsl.Approx.madeBy binary32 name all (.float x (match x with | .finite _ => range | _ => none) none))

/-- An operation in a precision: a result of `highp`, which each implementation may have for the others too [4.5.3/15; 4.5.1/55, 56; 12.5/27], and with the bounds of less precision. [4.5.1/17, 18;
5.11/1 to 4, 7; 12.36/5] -/
def operation (p : Precision) (name : String) (all : List Approx) : Approx := match p, highpOperation name all with
  | .highp, x => x
  | p, .float x _ made =>
    let exact := ((all.map (numberOf · |>.2)).mapM id).bind fun ranges => do
      let e ← (← Wgsl.operation binary32 name).bounds ranges
      match name, ranges with
      | "*", [i, j] => repeated p i j e
      -- A quotient can be a product with the reciprocal there too [5.11/6].
      | "/", [i, j] => return e.hull (i.mul (← p.holds (← (← Wgsl.operation binary32 "/").bounds [.point 1, j])))
      | _, _ => some e
    let range := (exact.bind p.holds).bind fun i => (accuracyOf name).elim (some i) fun _ => some i
    match p with
    -- Three factors in another order can have a greater error than these.
    | .lowp => .float x (if name = "*" ∧ made.any (·.roundings > 1) then none else range) none
    | _ => Wgsl.Approx.madeBy p.format name all (.float x range none)
  | _, x => x

/-- A number of the text, rounded. -/
def constantOf (i : Interval) : Approx := .float (Wgsl.roundNearest binary32 i.middle) (Wgsl.roundedRange binary32 i) none

def ofNat (n : Nat) : Approx := .ofFloat (n : Dyadic)

/-- A comparison of numbers, which is right [4.5.1/15]. What is no number is not like any other. -/
def compareNumbers (name : String) (a b : Approx) : Approx :=
  let ((x, i), (y, j)) := (numberOf a, numberOf b)
  let isEquality : Bool := name = "==" || name = "!="
  .bool (Wgsl.compareBy name (x.compare y)) (match i, j, infinityOf a, infinityOf b with
    | some i, some j, _, _ => Wgsl.isDecided name i.low i.high j.low j.high
    -- An infinity is beyond all numbers.
    | some _, _, _, some (_, isSigned) | _, some _, some (_, isSigned), _ => isSigned || isEquality
    | _, _, some (_, isSigned), some (_, isSigned') => isSigned && isSigned'
    | _, _, _, _ => false)

/-! ## Integers -/

/-- The least and the greatest integer that each implementation has in a precision [4.5.1/36 to 39, 43, 46, 50; 12.3/6]. [4.5.1/57, 58; 12.4/16] -/
def Precision.integers (p : Precision) (b : Basic) : Int × Int := match p, b with
  | .highp, .uint => (0, 2 ^ 32 - 1)
  | .highp, _ => (-2 ^ 31, 2 ^ 31 - 1)
  | .mediump, .uint => (0, 2 ^ 16 - 1)
  | .mediump, _ => (-2 ^ 15, 2 ^ 15 - 1)
  | .lowp, .uint => (0, 2 ^ 9 - 1)
  | .lowp, _ => (-2 ^ 8, 2 ^ 8 - 1)

/-- An integer that was worked out, where the low bits are kept [4.1.3/6; 12.5/16]. How many there are, nobody knows but of `highp` [4.1.3/3 to 5], so that what does not fit into a lower precision can be
anything. [4.1.3/35; 4.5.1/35] -/
def integer (b : Basic) (p : Precision) (n low high : Int) : Approx :=
  let s := b.scalar
  let (least, greatest) := p.integers b
  if least ≤ low ∧ high ≤ greatest then .int n low high
  else if low = high ∧ p = .highp then .ofInt (Wgsl.wrap s n)
  else .int (Wgsl.wrap s n) s.range.1 s.range.2

/-- Any integer, of which this one is taken. -/
def openInteger (b : Basic) (n : Int) : Approx := .int (Wgsl.wrap b.scalar n) b.scalar.range.1 b.scalar.range.2

/-- The operators of two integers of a type [5.9/14, 35, 78, 89]. -/
def integerOperator (b : Basic) (p : Precision) (name : String) (x y : Int × Int × Int) : Approx :=
  let ((a, a₁, a₂), (c, c₁, c₂)) := (x, y)
  let isSure := a₁ = a₂ ∧ c₁ = c₂
  let ends (f : Int → Int → Int) : Approx :=
    let all := [f a₁ c₁, f a₁ c₂, f a₂ c₁, f a₂ c₂]
    integer b p (f a c) (all.foldl min (f a c)) (all.foldl max (f a c))
  let (m, n) := (Wgsl.toBits b.scalar a, Wgsl.toBits b.scalar c)
  let bits (k : Nat) : Approx := if isSure then integer b p (Wgsl.ofBits b.scalar k) (Wgsl.ofBits b.scalar k) (Wgsl.ofBits b.scalar k) else openInteger b (Wgsl.ofBits b.scalar k)
  match name with
  | "+" => ends (· + ·)
  | "-" => ends (· - ·)
  | "*" => ends (· * ·)
  | "/" =>
    -- Anything for a division by zero [5.9/33].
    if c = 0 ∨ !isSure then openInteger b (if c = 0 then 0 else a.tdiv c)
    -- The least number divided by -1 is itself or the greatest one [4.1.3/8].
    else if c = -1 ∧ a = b.scalar.range.1 then .int a a b.scalar.range.2
    -- Which way a quotient is rounded is open where an operand is negative [12.33/10].
    else integer b p (a.tdiv c) (min (a.fdiv c) (-((-a).fdiv c))) (max (a.fdiv c) (-((-a).fdiv c))) |> fun q => if 0 ≤ a ∧ 0 < c then .ofInt (a.tdiv c) else q
  -- It is undefined for a divisor of 0 and for negative operands [5.9/40, 42; 12.33/9], and not negative for others [5.9/41].
  | "%" => if c = 0 ∨ a < 0 ∨ c < 0 ∨ !isSure then openInteger b (if c = 0 then 0 else a.tmod c) else .ofInt (a.tmod c)
  -- The bits move, and zeros come in [5.9/85]; to the right the sign comes in for a signed one and zeros for an unsigned one [5.9/86 to 88]. So far as there are bits [5.9/84].
  | "<<" => if c < 0 ∨ 32 ≤ c ∨ !isSure then openInteger b 0 else integer b p (Wgsl.wrap b.scalar (a * 2 ^ c.toNat)) (Wgsl.wrap b.scalar (a * 2 ^ c.toNat)) (Wgsl.wrap b.scalar (a * 2 ^ c.toNat))
  | ">>" => if c < 0 ∨ 32 ≤ c ∨ !isSure then openInteger b 0 else .ofInt (a >>> c.toNat)
  -- [5.9/94 to 96]
  | "&" => bits (m &&& n)
  | "^" => bits (m ^^^ n)
  | "|" => bits (m ||| n)
  | _ => openInteger b 0

/-! ## Operators of scalars -/

private def triple : Approx → Int × Int × Int
  | .int n low high => (n, low, high)
  | _ => (0, 0, 0)

private def truth : Approx → Bool × Bool
  | .bool b isSure => (b, isSure)
  | _ => (false, false)

/-- An operator of two scalars of one type, `<` and its like too; a shift has an operand of any integer type behind it. -/
def binaryScalar (b : Basic) (p : Precision) (name : String) (x y : Approx) : Approx := match b with
  | .float => if name ∈ ["==", "!=", "<", ">", "<=", ">="] then compareNumbers name x y else operation p name [x, y]
  | .bool =>
    let ((a, isSure), (c, isSure')) := (truth x, truth y)
    -- [5.9/59 to 62]
    Wgsl.boolOperator (if name = "^^" then "!=" else name) a isSure c isSure'
  | b =>
    let (a, c) := (triple x, triple y)
    if name ∈ ["==", "!=", "<", ">", "<=", ">="] then .bool (Wgsl.compareBy name (some (compare a.1 c.1))) (Wgsl.isDecided name a.2.1 a.2.2 c.2.1 c.2.2)
    else integerOperator b p name a c

/-- `-`, `+`, `!` and `~` [5.9/44 to 46, 63, 64, 77]. [5.9/76] -/
def unaryScalar (b : Basic) (p : Precision) (name : String) (x : Approx) : Approx := match name, b with
  | "-", .float => operation p "neg" [x]
  | "-", b => let (n, low, high) := triple x; integer b p (-n) (-high) (-low)
  | "~", b => let (n, low, high) := triple x; integer b p (-n - 1) (-high - 1) (-low - 1) |> fun y => if b = .uint ∧ low = high then .ofInt (2 ^ 32 - 1 - n) else y
  | "!", _ => let (b, isSure) := truth x; .bool (!b) isSure
  | _, _ => x

/-! ## Conversions (§5.4.1) -/

/-- What a constructor of a scalar makes of another one [5.4.1/2]. [5.4.1/9] -/
def convertScalar (from_ to : Basic) (x : Approx) : Approx :=
  if from_ = to then x
  else match from_, to, x with
    -- What is 0 is false, and everything else true [5.4.1/5].
    | .float, .bool, .float v i _ => .bool (!v.isZero) (i.any fun i => i = .point 0 || !i.has 0)
    | _, .bool, .int n low high => .bool (n ≠ 0) (low = high ∨ 0 < low ∨ high < 0)
    -- [5.4.1/6]
    | .bool, .float, .bool b isSure => .float (.finite (if b then 1 else 0)) (some (if isSure then .point (if b then 1 else 0) else ⟨0, 1⟩)) none
    | .bool, _, .bool b isSure => .int (if b then 1 else 0) (if isSure ∧ b then 1 else 0) (if isSure ∧ !b then 0 else 1)
    -- What is behind the point is dropped [5.4.1/3; 12.5/75]. A negative number is undefined as an unsigned one [5.4.1/4], and so is what is out of range: what is taken there is what all browsers give on a processor,
    -- the least signed integer, and of 64 bits of an integer the lowest 32.
    | .float, to, x =>
      let (v, i) := numberOf x
      let (least, greatest) := to.scalar.range
      let n := match v with
        | .finite d =>
          let n := truncate d
          if least ≤ n ∧ n ≤ greatest then n else if to = .uint ∧ -2 ^ 63 ≤ n ∧ n < 2 ^ 63 then n.emod (2 ^ 32) else if to = .uint then 0 else least
        | _ => if to = .uint then 0 else least
      match i with
      | some i => if truncate i.low < least ∨ greatest < truncate i.high ∨ to = .uint ∧ i.low < 0 then openInteger to n else .int n (truncate i.low) (truncate i.high)
      | none => openInteger to n
    -- Rounded up or down [4.5.1/25, 26].
    | _, .float, .int n low high => .float (Wgsl.roundNearest binary32 (n : Dyadic)) (Wgsl.preserved binary32 ⟨(low : Dyadic), (high : Dyadic)⟩) none
    -- The bits stay the same [5.4.1/7, 8].
    | _, to, .int n low high => if low = high then .ofInt (Wgsl.wrap to.scalar n) else if to.scalar.range.1 ≤ low ∧ high ≤ to.scalar.range.2 then .int n low high else openInteger to n
    | _, _, x => x

/-- A number outside of the expression that made it; of a zero it stays known that it can be a negative one. -/
def settle : Approx → Approx
  | .float v i made => if v = .finite 0 ∧ i = some (.point 0) then .float v i made else .float v i none
  | x => x

/-- A scalar that goes into a variable of a precision. What fits into it is the same [4.5.2/1, 2]; of an integer that does not, the bits that are kept are open [4.5.2/3 to 5], and a floating point number
can be rounded [4.5.2/6]. [4.5.2/7] -/
def stored (b : Basic) (p : Precision) (x : Approx) : Approx := match b, x with
  | .float, .float v i _ =>
    if p = .highp then settle x
    -- An infinity is not among the numbers that the lower precisions have to have [4.5.1/46, 49].
    else let (_, j) := numberOf x; .float v ((j.bind p.holds).map fun k => (i.map k.hull).getD k) none
  | .float, x => x
  | .bool, x => x
  | b, .int n low high => if p = .highp then x else integer b p n low high
  | _, x => x

/-! ## Literals -/

/-- An integer literal: its bits, as a signed number without a suffix [4.1.3/29, 37, 43, 48, 53]. [4.1.3/39 to 42, 44 to 50, 54] -/
def literalInteger (n : Nat) (isUnsigned : Bool) : Value :=
  let b : Basic := if isUnsigned then .uint else .int
  .scalar b.scalar (.ofInt (Wgsl.wrap b.scalar n))

/-- A floating point literal. What is too great is an infinity [4.1.4/24; 12.42/25], what is too small is 0 [4.1.4/25; 12.42/26], and what is subnormal can be [4.1.4/26]. -/
def literalFloat (digits : Nat) (exponent : Int) : Value :=
  -- Far outside of the type the power of ten is not worked out.
  let size : Int := (toString digits).length + exponent
  let x : Approx :=
    if digits = 0 ∨ size < -60 then .ofFloat 0
    else if size > 60 then infinite false true
    else
      let i := ofRat 200 (if exponent < 0 then mkRat digits (10 ^ exponent.natAbs) else (digits * 10 ^ exponent.toNat : Nat))
      if i.high < twoTo (binary32.least - binary32.fractionBits) then .ofFloat 0
      else match Wgsl.roundNearest binary32 i.middle with
        | .finite x => .float (.finite x) (Wgsl.roundedRange binary32 i) none
        | _ => infinite false true
  .scalar .f32 x

/-! ## Bits -/

/-- The 32 bits of a number, with all that they can be. -/
def bitsOfNumber (x : Approx) : Wgsl.Bits :=
  let all := Wgsl.bitsOf .f32 x
  match infinityOf x with
  | some (_, isSigned) => { all with within := if isSigned then [(all.value, all.value)] else [(0x7f800000, 0x7f800000), (0xff800000, 0xff800000)] }
  | none => if isPositiveZero x then { all with within := [(0, 0)] } else all

/-- The number that 32 bits are. Those of an infinity and of a NaN give any number [8.3/47], and all others stay as they are [8.3/48]. -/
def numberOfBits (b : Wgsl.Bits) : Approx :=
  let isKnown : Bool := b.within = [(b.value, b.value)]
  let x := b.toFloat binary32
  if isKnown ∧ b.value = 2 ^ 31 then zeroMade x else x

end Shaders.Glsl
