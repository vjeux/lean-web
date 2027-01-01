import Node.Cpp.Number

/-! # What Node's C++ calls of C's library, by its man-pages -/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp

/-- An answer as the comparison prints it: whether it is a `double`, and its number. -/
def shown {α : Type} [Whole α] (a : α) : String := s!"0 {toInt a}"

namespace Library

/-- The number of a byte that somebody has written. -/
def known (b : Byte) : M UInt8 := match b.value with
  | .ok n => pure n
  | .error why => stop why

/-- The first `n` bytes of what a pointer leads to, of any numbers. -/
def bytesFrom (p : Ptr) (n : Nat) : M (List UInt8) := if n = 0 then pure [] else do (← readBytes p n).mapM known

/-- The same while nothing else is done. -/
def knownAt (b : Array Byte) (k : Nat) : Except Stop UInt8 := match b[k]? with
  | some x => x.value
  | none => .error (.undefined "a read outside of an object")

/-- The bytes from a place up to a zero, at most `most`. -/
def bytesAt (p : Ptr) (most : Option Nat := none) : M (List UInt8) := look p none fun b k => go b k (b.size - k) (most.getD b.size) []
where
  go (b : Array Byte) (k : Nat) : (left most : Nat) → List UInt8 → Except Stop (List UInt8)
    | _, 0, out => .ok out.reverse
    | 0, _, _ => .error (.undefined "a read outside of an object")
    | left + 1, most + 1, out => match knownAt b k with
      | .ok x => if x = 0 then .ok out.reverse else go b (k + 1) left most (x :: out)
      | .error why => .error why

def strlen (p : Ptr) : M UInt64 := return (← bytesAt p).length.toUInt64

def order : List UInt8 → List UInt8 → Int32
  | [], [] => 0
  | [], _ => -1
  | _, [] => 1
  | a :: as, b :: bs => if a < b then -1 else if b < a then 1 else order as bs

/-- The number of the byte at a place. -/
def byteAt (p : Ptr) : M UInt8 := do match ← readBytes p 1 with
  | [b] => known b
  | _ => undefined "a read outside of an object"

/-- `strcmp(3)`, `strncmp(3)`: byte by byte up to the first that differs, and nothing is read behind that. -/
def strcmp (p q : Ptr) (n : Option Nat := none) : M Int32 := fun σ => match p, q with
  | .to o _, .to _ _ => match sizeAt σ o with
    | .ok size => go (min (size + 1) (n.getD (size + 1))) p q σ
    | .error why => .error why σ
  | _, _ => if n = some 0 then .ok 0 σ else .error (.undefined "a read of what is no object") σ
where
  go : Nat → Ptr → Ptr → M Int32
    | 0, _, _ => pure 0
    | n + 1, p, q => do
      let a ← byteAt p
      let b ← byteAt q
      if a < b then return -1
      if b < a then return 1
      if a = 0 then return 0
      go n (p +ₚ 1) (q +ₚ 1)

def strncmp (p q : Ptr) (n : UInt64) : M Int32 := strcmp p q (some n.toNat)
def memcmp (p q : Ptr) (n : UInt64) : M Int32 := return order (← bytesFrom p n.toNat) (← bytesFrom q n.toNat)

/-- `memcpy(3)`, `memmove(3)` -/
def memcpy (to_ from_ : Ptr) (n : UInt64) : M Ptr := do
  copy n.toNat to_ from_
  return to_

/-- `memset(3)` -/
def memset (p : Ptr) (value : Int32) (n : UInt64) : M Ptr := do
  if n ≠ 0 then writeBytes p (List.replicate n.toNat (.number (cast UInt8 value)))
  return p

/-- `memchr(3)`: byte by byte up to the first that is it. -/
def memchr (p : Ptr) (value : Int32) (n : UInt64) : M Ptr := do
  if n = 0 then return .null
  match ← look p none fun b k => go b k 0 (min n.toNat (b.size - k + 1)) with
  | some i => return p +ₚ i
  | none => return .null
where
  go (b : Array Byte) (k i : Nat) : Nat → Except Stop (Option Nat)
    | 0 => .ok none
    | n + 1 => match knownAt b (k + i) with
      | .ok x => if x = cast UInt8 value then .ok (some i) else go b k (i + 1) n
      | .error why => .error why

def strchr (p : Ptr) (value : Int32) : M Ptr := do
  match ((← bytesAt p) ++ [0]).findIdx? (· == cast UInt8 value) with
  | some i => forward p i 1
  | none => return .null

def strrchr (p : Ptr) (value : Int32) : M Ptr := do
  let all := (← bytesAt p) ++ [0]
  match all.reverse.findIdx? (· == cast UInt8 value) with
  | some i => forward p (all.length - 1 - i : Nat) 1
  | none => return .null

def strcpy (to_ from_ : Ptr) : M Ptr := do memcpy to_ from_ ((← strlen from_) + 1)

/-- `byteorder(3)`: x86-64 has the lowest byte first, the network the highest. -/
def swapped16 (n : UInt16) : M UInt16 := return n >>> 8 ||| n <<< 8
def swapped32 (n : UInt32) : M UInt32 := return n >>> 24 ||| ((n >>> 8) &&& (0xFF00 : UInt32)) ||| ((n <<< 8) &&& (0xFF0000 : UInt32)) ||| n <<< 24
def swapped64 (n : UInt64) : M UInt64 := do return (← swapped32 (n >>> 32).toUInt32).toUInt64 ||| (← swapped32 n.toUInt32).toUInt64 <<< 32

/-- `qsort(3)`: of two that are equal the first one stays the first, as in glibc. `compare` gives a number below, at or above 0. -/
def qsort (p : Ptr) (n size : UInt64) (compare : Ptr → Ptr → M Int32) : M Unit := do
  let places := (List.range n.toNat).map fun i => p +ₚ i * size.toNat
  let sorted ← sort n.toNat places
  let bytes ← sorted.mapM (readBytes · size.toNat)
  if n ≠ 0 then writeBytes p bytes.flatten
where
  merge (steps : Nat) (a b : List Ptr) : M (List Ptr) := match steps, a, b with
    | _, [], b => pure b
    | _, a, [] => pure a
    | 0, _, _ => pure []
    | steps + 1, x :: a, y :: b => do
      if (← compare x y) ≤ 0 then return x :: (← merge steps a (y :: b)) else return y :: (← merge steps (x :: a) b)
  sort (most : Nat) (all : List Ptr) : M (List Ptr) := match most with
    | 0 => pure all
    | most + 1 => if all.length ≤ 1 then pure all else do
      let half := all.length / 2
      merge all.length (← sort most (all.take half)) (← sort most (all.drop half))

/-- `free(3)` -/
def free (p : Ptr) : M Unit := Node.Cpp.free p

/-- `malloc(3)`: a program on x86-64 has 2 ^ 47 bytes of addresses, so for more there is never room, and that is so of a number of elements whose bytes have no number, too. Whether a machine
has room for less nobody knows here. -/
def malloc (n : UInt64) : M Ptr := if n.toNat ≥ 2 ^ 47 then pure .null else if n.toNat > 2 ^ 32 then limit "so much memory" else alloc n.toNat
def calloc (n size : UInt64) : M Ptr :=
  if n.toNat * size.toNat ≥ 2 ^ 47 then pure .null
  else if n.toNat * size.toNat > 2 ^ 32 then limit "so much memory"
  else allocWith (Array.replicate (n.toNat * size.toNat) (.number 0))

/-- `realloc(3)`: the same bytes at another place, and behind them some that nobody has written. With 0 it is `free`. -/
def realloc (p : Ptr) (n : UInt64) : M Ptr := do
  match p with
  | .null => malloc n
  | .to _ 0 => do
    if n = 0 then
      free p
      return .null
    if n.toNat ≥ 2 ^ 47 then return .null
    if n.toNat > 2 ^ 32 then limit "so much memory"
    let old ← look p none fun b _ => .ok b
    let q ← allocWith (old.extract 0 n.toNat ++ Array.replicate (n.toNat - old.size) .blank)
    free p
    return q
  | _ => undefined "realloc of memory that nobody gave"

/-- The number at the beginning of a text, behind white space, and where it ends. -/
def number (all : List UInt8) (base : Nat) : Int × Nat :=
  let blank := all.takeWhile fun b => b == 32 || (9 ≤ b && b ≤ 13)
  let rest := all.drop blank.length
  let sign := match rest with | 45 :: _ | 43 :: _ => 1 | _ => 0
  let digits := (rest.drop sign).takeWhile fun b => 48 ≤ b && b < 48 + base.toUInt8
  let n := digits.foldl (fun n b => n * base + (b.toNat - 48)) 0
  (if rest.head? == some 45 then -(n : Int) else n, if digits.isEmpty then 0 else blank.length + sign + digits.length)

def atoi (p : Ptr) : M Int32 := do exact (number (← bytesAt p) 10).1
/-- `strtol(3)`: a number that has no room gives the nearest one that has. That it sets `errno` then nobody sees here. -/
def strtol (p end_ : Ptr) (base : Int32) : M Int64 := do
  if base ≠ 10 then missing "strtol in another base than 10"
  let (n, k) := number (← bytesAt p) 10
  if end_ ≠ .null then store end_ (← forward p k 1)
  return Int64.ofInt (max (least Int64) (min n (most Int64)))

def absolute (n : Int32) : M Int32 := if n < 0 then negate n else pure n

/-- A `double` as a fraction, rounded to a whole number by `f`. The sign of a zero stays. -/
def rounded (f : Rat → Int) (x : Double) : Double := match x with
  | .finite neg m e _ => let r := f (mkRat ((if neg then -1 else 1) * (m * 2 ^ e : Nat)) (2 ^ 1074)); if r = 0 then EcmaEngine.Binary64.zero neg else EcmaEngine.Binary64.ofRat r
  | x => x

def halfAway (q : Rat) : Int := if q < 0 then -((-q + 1 / 2).floor) else (q + 1 / 2).floor
def floor (x : Double) : M Double := return rounded Rat.floor x
def ceil (x : Double) : M Double := return rounded Rat.ceil x
def round (x : Double) : M Double := return rounded halfAway x
def lround (x : Double) : M Int64 := (rounded halfAway x).toWhole
def ceilf (x : Single) : M Single := return (rounded Rat.ceil x.double).toSingle
def fabs (x : Double) : M Double := return match x with
  | .finite _ m e h => .finite false m e h
  | .inf _ => .inf false
  | .nan => .nan
def sqrt (x : Double) : M Double := return EcmaEngine.Binary64.sqrt x

def leading (bits n : Nat) : M Int32 := if n = 0 then undefined "the leading zeros of zero" else pure (Int32.ofNat (bits - 1 - Nat.log2 n))
def clz32 (n : UInt32) : M Int32 := leading 32 n.toNat
def clz64 (n : UInt64) : M Int32 := leading 64 n.toNat
def trailing (bits n : Nat) : M Int32 := match (List.range bits).find? fun i => n.testBit i with | some i => pure (Int32.ofNat i) | none => undefined "the trailing zeros of zero"
def ctz32 (n : UInt32) : M Int32 := trailing 32 n.toNat
def ctz64 (n : UInt64) : M Int32 := trailing 64 n.toNat

/-! ## `...`, and what is printed -/

/-- `va_start`: the words behind the last parameter are one object, eight bytes for each. The list says so in the way of the x86-64 psABI 3.5.7: as if no
argument had come in a register (`gp_offset` 48, `fp_offset` 176), so each `va_arg` takes the next word of `overflow_arg_area`. -/
def vaStart (list rest : Ptr) : M Unit := do
  store list (48 : UInt32)
  store (list +ₚ 4) (176 : UInt32)
  store (list +ₚ 8) rest
  store (list +ₚ 16) Ptr.null

/-- `va_arg` -/
def vaArg (α : Type) [Scalar α] (list : Ptr) : M α := do
  let p ← load Ptr (list +ₚ 8)
  store (list +ₚ 8) (p +ₚ 8)
  load α p

/-- One conversion of a format: `%-08.3lx`. -/
structure Conversion where
  isLeft : Bool := false
  hasZeros : Bool := false
  hasSign : Bool := false
  hasSpace : Bool := false
  isOther : Bool := false
  width : Nat := 0
  precision : Option Nat := none
  /-- `hh`, `h`, `l`, `ll`, `z`, `j`, `t`, by how many bytes the number has. -/
  bytes : Nat := 4

/-- The digits of a number, at least `least` of them. -/
def digitsOf (base n least : Nat) (isUpper : Bool := false) : List UInt8 :=
  let all := (Nat.toDigits base n).map fun c => (if isUpper then c.toUpper else c).toNat.toUInt8
  let all := if n = 0 && least = 0 then [] else all
  List.replicate (least - all.length) 48 ++ all

/-- What a conversion gives, filled up to its width: with zeros behind the sign, or with blanks. -/
def Conversion.fill (c : Conversion) (sign all : List UInt8) (canHaveZeros : Bool) : List UInt8 :=
  let more := c.width - (sign.length + all.length)
  if c.isLeft then sign ++ all ++ List.replicate more 32
  else if c.hasZeros && canHaveZeros then sign ++ List.replicate more 48 ++ all
  else List.replicate more 32 ++ sign ++ all

def Conversion.signOf (c : Conversion) (isNegative : Bool) : List UInt8 := if isNegative then [45] else if c.hasSign then [43] else if c.hasSpace then [32] else []

/-- `printf(3)`: what a format gives with the arguments of a list. -/
def printed (list : Ptr) : List UInt8 → List UInt8 → M (List UInt8)
  | [], out => pure out.reverse
  | 37 :: rest, out => flags {} rest out
  | b :: rest, out => printed list rest (b :: out)
partial_fixpoint
where
  flags (c : Conversion) : List UInt8 → List UInt8 → M (List UInt8)
    | 45 :: rest, out => flags { c with isLeft := true } rest out
    | 48 :: rest, out => flags { c with hasZeros := true } rest out
    | 43 :: rest, out => flags { c with hasSign := true } rest out
    | 32 :: rest, out => flags { c with hasSpace := true } rest out
    | 35 :: rest, out => flags { c with isOther := true } rest out
    | 42 :: rest, out => do
      let n : Int32 ← vaArg Int32 list
      -- One below zero is the flag `-` and a width.
      precision (if n < 0 then { c with isLeft := true, width := (toInt n).natAbs } else { c with width := (toInt n).toNat }) rest out
    | rest, out => let (n, rest) := digits rest 0; precision { c with width := n } rest out
  partial_fixpoint
  digits : List UInt8 → Nat → Nat × List UInt8
    | b :: rest, n => if 48 ≤ b && b ≤ 57 then digits rest (10 * n + (b.toNat - 48)) else (n, b :: rest)
    | [], n => (n, [])
  precision (c : Conversion) : List UInt8 → List UInt8 → M (List UInt8)
    | 46 :: 42 :: rest, out => do
      let n : Int32 ← vaArg Int32 list
      -- One below zero is as if it weren't there.
      size { c with precision := if n < 0 then none else some (toInt n).toNat } rest out
    | 46 :: rest, out => let (n, rest) := digits rest 0; size { c with precision := some n } rest out
    | rest, out => size c rest out
  partial_fixpoint
  size (c : Conversion) : List UInt8 → List UInt8 → M (List UInt8)
    | 104 :: 104 :: rest, out => convert { c with bytes := 1 } rest out
    | 104 :: rest, out => convert { c with bytes := 2 } rest out
    | 108 :: 108 :: rest, out | 108 :: rest, out | 122 :: rest, out | 106 :: rest, out | 116 :: rest, out => convert { c with bytes := 8 } rest out
    | rest, out => convert c rest out
  partial_fixpoint
  signed (c : Conversion) : M Int := do
    if c.bytes = 8 then return toInt (← vaArg Int64 list)
    let n : Int32 ← vaArg Int32 list
    return if c.bytes = 1 then toInt (cast Int8 n) else if c.bytes = 2 then toInt (cast Int16 n) else toInt n
  unsigned (c : Conversion) : M Nat := do
    if c.bytes = 8 then return (← vaArg UInt64 list).toNat
    return (← vaArg UInt32 list).toNat % 2 ^ (8 * c.bytes)
  whole (c : Conversion) (sign : List UInt8) (base n : Nat) (isUpper : Bool := false) : List UInt8 := c.fill sign (digitsOf base n (c.precision.getD 1) isUpper) c.precision.isNone
  convert (c : Conversion) : List UInt8 → List UInt8 → M (List UInt8)
    | 37 :: rest, out => printed list rest (37 :: out)
    | 100 :: rest, out | 105 :: rest, out => do
      let n ← signed c
      printed list rest ((whole c (c.signOf (n < 0)) 10 n.natAbs).reverse ++ out)
    | 117 :: rest, out => do printed list rest ((whole c [] 10 (← unsigned c)).reverse ++ out)
    | 120 :: rest, out => do
      let n ← unsigned c
      printed list rest ((whole c (if c.isOther && n ≠ 0 then [48, 120] else []) 16 n).reverse ++ out)
    | 88 :: rest, out => do
      let n ← unsigned c
      printed list rest ((whole c (if c.isOther && n ≠ 0 then [48, 88] else []) 16 n true).reverse ++ out)
    | 99 :: rest, out => do printed list rest ((c.fill [] [cast UInt8 (← vaArg Int32 list)] false).reverse ++ out)
    | 115 :: rest, out => do
      let p ← vaArg Ptr list
      -- glibc says what null is, where C leaves it open.
      let all ← if p = .null then pure (if c.precision.any (· < 6) then [] else "(null)".toUTF8.toList) else bytesAt p c.precision
      printed list rest ((c.fill [] all false).reverse ++ out)
    | 102 :: rest, out => do
      if c.bytes ≠ 4 && c.bytes ≠ 8 then missing "a `long double` in a format"
      match (← vaArg Double list) with
      | .finite neg m e _ =>
        let places := c.precision.getD 6
        -- The value as it is, and the nearest number with so many places: of two that are as near the even one.
        let q : Rat := mkRat (m * 2 ^ e * 10 ^ places : Nat) (2 ^ 1074)
        let low := q.floor.toNat
        let half := q - low
        let n := if half < 1 / 2 || (half == 1 / 2 && low % 2 == 0) then low else low + 1
        let all := digitsOf 10 (n / 10 ^ places) 1 ++ if places = 0 && !c.isOther then [] else 46 :: (if places = 0 then [] else digitsOf 10 (n % 10 ^ places) places)
        printed list rest ((c.fill (c.signOf neg) all true).reverse ++ out)
      | _ => missing "a number that is no number, or too large, in a format"
    | b :: _, _ => missing s!"the conversion {b} of a format"
    | [], _ => undefined "a format that ends in a conversion"
  partial_fixpoint

/-- `vsnprintf(3)`: at most `n` bytes with the zero at the end, and how many there would be without a bound. -/
def vsnprintf (to_ : Ptr) (n : UInt64) (format list : Ptr) : M Int32 := do
  let all ← printed list (← bytesAt format) []
  if n ≠ 0 then writeBytes to_ (((all.take (n.toNat - 1)) ++ [0]).map .number)
  exact all.length

/-- `snprintf(3)` -/
def snprintf (to_ : Ptr) (n : UInt64) (format rest : Ptr) : M Int32 := do
  let list ← alloc 24
  vaStart list rest
  vsnprintf to_ n format list

end Library

end Node.Cpp

namespace Node.Cpp

class ShownDouble (α : Type) where
  bits : α → Nat
instance : ShownDouble Double := ⟨EcmaEngine.Binary64.toBits⟩
instance : ShownDouble Single := ⟨fun x => EcmaEngine.Binary64.toBits x.double⟩
def shownDouble {α : Type} [ShownDouble α] (a : α) : String := s!"1 {ShownDouble.bits a}"

/-- What a call gives in the memory that a program begins with, behind what is done before `main`; or that it stops, since C++ gives it no meaning or something is not there yet. -/
def given [Surroundings] (variables : Store) (begin : M Unit) (call : M String) : String := match (do begin; call).run ⟨variables, Surroundings.any⟩ with
  | .ok s _ => s
  | .error (.undefined _) _ => "undefined"
  | .error (.missing _) _ => "missing"
  | .error (.unsupported _) _ => "unsupported"
  | .error (.broken _) _ => "broken"
  | .error (.limit _) _ => "limit"
  | .error (.check _) _ => "it ends"
  | .error .forever _ => "it goes on"
  | .error .asks _ => "it asks"

end Node.Cpp
