import Node.Cpp.Std.Text

/-!
# Numbers as texts, and back

[charconv], and `to_string` of [string.conversions]. A result is 16 bytes: a place in the text, and an `errc`, which is 0 when all went well.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Digits

/-- `errc::invalid_argument`, `errc::result_out_of_range` and `errc::value_too_large`: Linux's numbers of the errors ([system.error.syn]). -/
def invalid : Int32 := 22
def outOfRange : Int32 := 34
def tooLarge : Int32 := 75

def told (result p : Ptr) (why : Int32) : M Unit := do
  store result p
  store (result +ₚ 8) why

/-- A whole number in a base, with `-` before one below zero. -/
def ofWhole (base : Nat) (n : Int) : List UInt8 := (if n < 0 then [45] else []) ++ Library.digitsOf base n.natAbs 1

/-- Bytes for `to_chars`: where there is room for all of them they stand from `first` on. -/
def put (result first last : Ptr) (all : List UInt8) : M Unit := do
  if (all.length : Int) > (← distance last first 1) then told result last tooLarge
  else
    writeBytes first (all.map .number)
    told result (first +ₚ all.length) 0

/-- `to_chars(char *, char *, Tp)`: [charconv.to.chars]: with base 10. -/
def toChars {α : Type} [Whole α] (result first last : Ptr) (value : α) : M Unit := put result first last (ofWhole 10 (toInt value))
/-- `to_chars(char *, char *, Tp, int)`, `to_chars(char *, char *, int, int)` -/
def toCharsIn {α : Type} [Whole α] (result first last : Ptr) (value : α) (base : Int32) : M Unit := put result first last (ofWhole base.toInt.toNat (toInt value))

/-- A number that isn't negative, rounded to `n` digits, to the nearest and of two as near to the even one: the digits as one number, and the power of ten of the first one. -/
def rounded (q : Rat) (n : Nat) : Nat × Int := if q = 0 then (0, 0) else
  let e := exponent
  let (m, up) := nearest (q / (10 : Rat) ^ (e - (n - 1)))
  -- 9.9999996 is 10.0000 then.
  if m = 10 ^ n then (m / 10, up + e + 1) else (m, up + e)
where
  nearest (x : Rat) : Nat × Int :=
    let low := x.floor.toNat
    let half := x - low
    (if half < 1 / 2 || (half == 1 / 2 && low % 2 == 0) then low else low + 1, 0)
  /-- The largest `e` with 10 ^ e ≤ q. -/
  exponent : Int :=
    let first : Int := ((Nat.toDigits 10 q.num.natAbs).length : Int) - (Nat.toDigits 10 q.den).length
    if (10 : Rat) ^ first ≤ q then first else first - 1

/-- C's `%g` with a precision (C17, 7.21.6.1): with an exponent when that is below -4 or not below the precision, and else without; zeros at the end go. -/
def general (x : Double) (precision : Nat) : M (List UInt8) := match x with
  | .finite neg m e _ =>
    let n := max precision 1
    let (d, k) := rounded (mkRat (m * 2 ^ e : Nat) (2 ^ 1074)) n
    let sign : List UInt8 := if neg then [45] else []
    let digits := Library.digitsOf 10 d n
    if k < -4 || k ≥ n then
      let rest := cut (digits.drop 1)
      pure <| sign ++ digits.take 1 ++ dot rest ++ [101, if k < 0 then 45 else 43] ++ Library.digitsOf 10 k.natAbs 2
    else if k < 0 then pure <| sign ++ [48, 46] ++ List.replicate (k.natAbs - 1) 48 ++ (if d = 0 then [] else cut digits)
    else
      let whole := digits.take (k.toNat + 1)
      pure <| sign ++ whole ++ dot (cut (digits.drop (k.toNat + 1)))
  | .inf neg => pure ((if neg then "-inf" else "inf").toUTF8.toList)
  | .nan => pure "nan".toUTF8.toList
where
  cut (l : List UInt8) : List UInt8 := (l.reverse.dropWhile (· == 48)).reverse
  dot (l : List UInt8) : List UInt8 := if l.isEmpty then [] else 46 :: l

/-- `to_chars(char *, char *, double, chars_format, int)`: [charconv.to.chars]: only the general form has been asked for. -/
def toCharsOf (result first last : Ptr) (value : Double) (format precision : Int32) : M Unit := do
  if format ≠ 3 then missing "a form of `to_chars` for a number with a point"
  put result first last (← general value (if precision < 0 then 6 else precision.toInt.toNat))

/-- `from_chars(const char *, const char *, Tp &)`: [charconv.from.chars]: digits in base 10, and `-` before them when the type has numbers below zero. -/
def fromChars (α : Type) [Scalar α] [Whole α] (result first last place : Ptr) : M Unit := do
  let all ← Library.bytesFrom first (← distance last first 1).toNat
  let (isNegative, digits) := match all with
    | 45 :: rest => if Whole.isSigned α then (true, rest) else (false, all)
    | _ => (false, all)
  let own := digits.takeWhile fun b => 48 ≤ b && b ≤ 57
  if own.isEmpty then return ← told result first invalid
  let behind := first +ₚ (own.length + if isNegative then 1 else 0)
  let n : Int := own.foldl (fun n b => 10 * n + (b.toNat - 48)) 0
  let n := if isNegative then -n else n
  if n < least α ∨ n > most α then return ← told result behind outOfRange
  store place (ofInt n : α)
  told result behind 0

/-- `to_chars_result::operator=(to_chars_result &&)`, `to_chars_result::operator=(const to_chars_result &)` -/
def assign (this other : Ptr) : M Ptr := do
  copy 12 this other
  return this

/-- `to_string(int)`, `to_string(unsigned int)`, `to_string(long)`, `to_string(unsigned long)`, `to_string(long long)`, `to_string(unsigned long long)`: [string.conversions]: what `sprintf` gives for it. -/
def toText {α : Type} [Whole α] (result : Ptr) (value : α) : M Unit := do
  let p ← allocWith (ofWhole 10 (toInt value) |>.map Byte.number).toArray
  Text.ofView 1 result ⟨p, (ofWhole 10 (toInt value)).length⟩
  free p

end Node.Cpp.Std.Digits

namespace Node.Cpp.Std.Literals

/-- `operator""sv(const char *, size_t)`, `literals::string_view_literals::operator""sv(const char *, size_t)`: [string.view.literals] -/
def view (result p : Ptr) (n : UInt64) : M Unit := View.write result ⟨p, n.toNat⟩

end Node.Cpp.Std.Literals
