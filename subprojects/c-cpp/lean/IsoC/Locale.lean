import IsoC.Calendar
import Unicode.Database

/-!
# Locales

C23 7.11: what depends on the nation, the language and the culture, as data. A program changes which one holds (`setlocale`), and an implementation says which ones there are (C23 7.11.2p3). Every implementation has the one with the name `"C"`.
-/

namespace IsoC

/-- What a sequence of bytes begins with, as a multibyte character (C23 5.3.2p2, 3.10.2p1/2). -/
inductive Multibyte where
  /-- A whole one: its wide character, and how many bytes it has. -/
  | complete (wide length : Nat)
  /-- The beginning of one. -/
  | incomplete
  | invalid
deriving DecidableEq, Repr, Inhabited

/-- The names and the formats for the time (C23 7.29.3.5p3). -/
structure TimeNames where
  /-- The days of the week from Sunday on, and the months, each short and whole. -/
  days : List (String × String)
  months : List (String × String)
  morning : String
  afternoon : String
  /-- What `%c`, `%x`, `%X` and `%r` stand for, as formats. -/
  both : String
  date : String
  time : String
  twelve : String
  /-- What a conversion with the modifier `E` or `O` is replaced by, by that, its letter and the time, where there is another form (C23 7.29.3.6p4). -/
  alternative : Char → Char → Calendar.Broken → Option String := fun _ _ _ => none
deriving Inhabited

/-- C23 3.5.2p1/2 -/
structure Locale where
  name : String
  /-- Other names that it has. -/
  others : List String := []
  /-- The greatest number of bytes of a multibyte character: MB_CUR_MAX (C23 7.24.1p4/9). There is no shift state in any of these encodings (C23 5.3.2p1/6, 5.3.2p2). -/
  longest : Nat
  /-- The characters beside the basic ones, and their bytes (C23 5.3.1p1/2, 5.3.2p1/5, 5.3.2p1/4, 5.3.2p1/7 to 5.3.2p1/10, 7.1.1p5/2). -/
  decode : List UInt8 → Multibyte
  encode : Nat → Option (List UInt8)
  /-- Whether a wide character belongs to one of the classes of C23 7.32.2.2, by the name that `wctype` takes (C23 7.32.2.3.2p3); which ones are printed, among them (C23 7.4.2.10p2, 7.32.2.2.10p2, 7.32.2.1p2/1, 7.32.2.1p2/2). -/
  isOf : String → Nat → Bool
  toLower : Nat → Nat
  toUpper : Nat → Nat
  /-- Members of `struct lconv` that aren't empty or `CHAR_MAX` (C23 7.11.1p2, 7.11.3.1p3), with the character in front of the fraction of a number (C23 7.1.1p2/2, 7.11.3.1p4/1 to 7.11.3.1p4/5). -/
  texts : List (String × String) := [("decimal_point", ".")]
  /-- C23 7.11.3.1p5/1 to 7.11.3.1p5/5, 7.11.3.1p6/1 to 7.11.3.1p6/6 -/
  numbers : List (String × Nat) := []
  /-- The names of further classes that `isOf` knows, and further mappings of characters (C23 7.32.1p2/3, 7.32.1p2/5). -/
  classes : List String := []
  mappings : List (String × (Nat → Nat)) := []
  /-- What a string is compared by, for its order among others: characters that compare as the strings do (C23 7.26.4.4p2/1, 7.31.4.5.3p2/1). -/
  key : List Nat → List Nat := id
  /-- Further spellings of a number that `strtol` and the like read: how many characters of a text, and the number (C23 7.24.2.8p6/1). -/
  spelled : (base : Nat) → List Nat → Option (Nat × Int) := fun _ _ => none
  time : TimeNames
deriving Inhabited

namespace Locale

/-- C23 7.4.2.6p2 -/
def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
/-- C23 7.4.2.12p2/1, 7.4.2.12p2/2 -/
def isUpper (c : Nat) : Bool := 65 ≤ c && c ≤ 90
/-- C23 7.4.2.8p2/1, 7.4.2.8p2/2 -/
def isLower (c : Nat) : Bool := 97 ≤ c && c ≤ 122
/-- C23 7.4.2.3p2/1, 7.4.2.3p2/2 -/
def isAlpha (c : Nat) : Bool := isUpper c || isLower c
/-- C23 7.4.2.2p2 -/
def isAlnum (c : Nat) : Bool := isAlpha c || isDigit c
/-- Space, form feed, new line, carriage return and the two tabs (C23 7.4.2.11p2/2, 7.4.2.11p2/1, 7.4.2.11p2/3). -/
def isSpace (c : Nat) : Bool := c = 32 || (9 ≤ c && c ≤ 13)
/-- Space and the horizontal tab (C23 7.4.2.4p2/2, 7.4.2.4p2/1, 7.4.2.4p2/3). -/
def isBlank (c : Nat) : Bool := c = 32 || c = 9
/-- C23 7.4.1p3/1, 7.4.1p3/2, 7.4.2.9p2 -/
def isPrint (c : Nat) : Bool := 32 ≤ c && c ≤ 126
/-- C23 7.4.2.5p2 -/
def isControl (c : Nat) : Bool := c < 32 || c = 127
/-- C23 7.4.2.13p2 -/
def isHexadecimal (c : Nat) : Bool := isDigit c || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)
/-- C23 7.4.2.10p2/1, 7.4.2.10p2/2 -/
def isPunct (c : Nat) : Bool := isPrint c && !isSpace c && !isAlnum c

/-- The classes of the basic characters, by their names (C23 7.4.2, 7.32.2.2, 7.4.2.7p2, 7.32.2.2.4p2/2, 7.32.2.2.4p2/3). -/
def basic (kind : String) (c : Nat) : Bool :=
  match kind with
  | "alnum" => isAlnum c
  | "alpha" => isAlpha c
  | "blank" => isBlank c
  | "cntrl" => isControl c
  | "digit" => isDigit c
  | "graph" => isPrint c && c ≠ 32
  | "lower" => isLower c
  | "print" => isPrint c
  | "punct" => isPunct c
  | "space" => isSpace c
  | "upper" => isUpper c
  | "xdigit" => isHexadecimal c
  | _ => false

/-- C23 7.29.3.6p7/1 to 7.29.3.6p7/5, 7.29.3.6p7/7, 7.29.3.6p7/8 -/
def english : TimeNames where
  days := [("Sun", "Sunday"), ("Mon", "Monday"), ("Tue", "Tuesday"), ("Wed", "Wednesday"), ("Thu", "Thursday"), ("Fri", "Friday"), ("Sat", "Saturday")]
  months := [("Jan", "January"), ("Feb", "February"), ("Mar", "March"), ("Apr", "April"), ("May", "May"), ("Jun", "June"), ("Jul", "July"), ("Aug", "August"), ("Sep", "September"), ("Oct", "October"), ("Nov", "November"),
    ("Dec", "December")]
  morning := "AM"
  afternoon := "PM"
  both := "%a %b %e %T %Y"
  date := "%m/%d/%y"
  time := "%T"
  twelve := "%I:%M:%S %p"

/-- One byte for each of 128 characters (C23 5.3.1). -/
def decodeAscii : List UInt8 → Multibyte
  | [] => .incomplete
  | c :: _ => if c < 128 then .complete c.toNat 1 else .invalid

/-- The least environment for C (C23 7.11.2p3/1), in which a byte with its highest bit set is no character. -/
def c : Locale where
  name := "C"
  others := ["POSIX"]
  longest := 1
  decode := decodeAscii
  encode c := if c < 128 then some [UInt8.ofNat c] else none
  isOf := basic
  toLower c := if isUpper c then c + 32 else c
  toUpper c := if isLower c then c - 32 else c
  time := english

/-- UTF-8 as it was before it ended at U+10FFFF: with up to six bytes for a number below 2^31, no longer form than needed, and no surrogates. -/
def decodeUtf8 : List UInt8 → Multibyte
  | [] => .incomplete
  | first :: rest =>
    let n := first.toNat
    let (count, value, least) :=
      if n < 0x80 then (0, n, 0) else if n < 0xc2 then (7, 0, 0) else if n < 0xe0 then (1, n - 0xc0, 0x80) else if n < 0xf0 then (2, n - 0xe0, 0x800) else if n < 0xf8 then (3, n - 0xf0, 0x10000)
      else if n < 0xfc then (4, n - 0xf8, 0x200000) else if n < 0xfe then (5, n - 0xfc, 0x4000000) else (7, 0, 0)
    if count = 7 then .invalid
    else
      let rec go (left value taken : Nat) : List UInt8 → Multibyte
        | [] => if left = 0 then .complete value (taken + 1) else .incomplete
        | c :: rest =>
          if left = 0 then .complete value (taken + 1)
          else if c.toNat / 64 ≠ 2 then .invalid
          else
            let value := 64 * value + c.toNat % 64
            -- As soon as it is known that nothing valid can come of it.
            let final := value * 64 ^ (left - 1)
            if final + 64 ^ (left - 1) ≤ least || (left = 1 && 0xd800 ≤ value && value < 0xe000) || (left = 2 && count = 2 && 0xd800 ≤ final && final < 0xe000) then .invalid
            else go (left - 1) value (taken + 1) rest
      go count value 0 rest

/-- The bytes of a character, up to six of them, as `decodeUtf8` reads them. -/
def encodeUtf8 (c : Nat) : Option (List UInt8) :=
  let tail (count : Nat) : List UInt8 := (List.range count).reverse.map fun i => UInt8.ofNat (0x80 + c / 64 ^ i % 64)
  if c < 0x80 then some [UInt8.ofNat c]
  else if 0xd800 ≤ c && c < 0xe000 then none
  else if c < 0x800 then some (UInt8.ofNat (0xc0 + c / 64) :: tail 1)
  else if c < 0x10000 then some (UInt8.ofNat (0xe0 + c / 64 ^ 2) :: tail 2)
  else if c < 0x200000 then some (UInt8.ofNat (0xf0 + c / 64 ^ 3) :: tail 3)
  else if c < 0x4000000 then some (UInt8.ofNat (0xf8 + c / 64 ^ 4) :: tail 4)
  else if c < 0x80000000 then some (UInt8.ofNat (0xfc + c / 64 ^ 5) :: tail 5)
  else none

end Locale

end IsoC
