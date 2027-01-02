import Rust.Written.Patterns

/-!
# Format strings

`format_args!` is a macro that the compiler has inside. What it takes stands in the documentation of `std::fmt`, and what it writes in that of `core::fmt::Arguments`: a template of bytes, in which
each placeholder is an index into the arguments with the options of `core::fmt::FormattingOptions`.
-/

namespace Rust.Written.Format

open Lexer

/-- "argument := integer | identifier": which argument a placeholder is about. -/
inductive Which where
  /-- The next one, if none is named: this "can be thought of as an iterator over the argument" (std::fmt). -/
  | next
  | index (n : Nat)
  | name (own : String)
  deriving Repr, BEq, Inhabited

/-- "width := count", "precision := count | '*'", "count := parameter | integer", "parameter := argument '$'". -/
inductive Count where
  | none
  | is (n : Nat)
  | argument (own : Which)
  deriving Repr, BEq, Inhabited

/-- What stands between `{` and `}`. -/
structure Placeholder where
  argument : Which := .next
  fill : Option Char := none
  /-- "align := '<' | '^' | '>'" -/
  align : Option Char := none
  /-- "sign := '+' | '-'" -/
  sign : Option Char := none
  isAlternate : Bool := false
  isZero : Bool := false
  width : Count := .none
  precision : Count := .none
  /-- "type := '?' | 'x?' | 'X?' | 'o' | 'x' | 'X' | 'p' | 'b' | 'e' | 'E'" -/
  kind : String := ""
  deriving Repr, BEq, Inhabited

inductive Piece where
  | text (own : String)
  | place (own : Placeholder)
  deriving Repr, BEq, Inhabited

def isAlign (c : Char) : Bool := c == '<' || c == '^' || c == '>'

/-- "`identifier` is an `IDENTIFIER_OR_KEYWORD` … except for a bare `_`." -/
def word (all : List Char) : List Char × List Char :=
  match all with
  | c :: rest => if c == '_' || (characters .e2024 identifiers).has .xidStart c then let own := rest.takeWhile ((characters .e2024 identifiers).has .xidContinue); (c :: own, rest.drop own.length) else ([], all)
  | [] => ([], [])

def digits (all : List Char) : List Char × List Char := all.span Char.isDigit

def number (all : List Char) : Nat := all.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

/-- "count := parameter | integer" -/
def count (all : List Char) : Count × List Char :=
  match digits all with
  | (own@(_ :: _), '$' :: rest) => (.argument (.index (number own)), rest)
  | (own@(_ :: _), rest) => (.is (number own), rest)
  | ([], _) => match word all with
    | (own@(_ :: _), '$' :: rest) => (.argument (.name (String.ofList own)), rest)
    | _ => (.none, all)

/-- "format_spec := [[fill]align][sign]['#']['0'][width]['.' precision][type]" -/
def spec (own : Placeholder) (all : List Char) : Placeholder × List Char :=
  let (own, all) := match all with
    | fill :: align :: rest => if isAlign align then ({ own with fill := some fill, align := some align }, rest) else if isAlign fill then ({ own with align := some fill }, align :: rest) else (own, all)
    | [align] => if isAlign align then ({ own with align := some align }, []) else (own, all)
    | [] => (own, [])
  let (own, all) := match all with
    | '+' :: rest => ({ own with sign := some '+' }, rest)
    | '-' :: rest => ({ own with sign := some '-' }, rest)
    | _ => (own, all)
  let (own, all) := match all with
    | '#' :: rest => ({ own with isAlternate := true }, rest)
    | _ => (own, all)
  /- `0$` is the width that the first argument gives, and no zero in front of one. -/
  let (own, all) := match all with
    | '0' :: '$' :: _ => (own, all)
    | '0' :: rest => ({ own with isZero := true }, rest)
    | _ => (own, all)
  let (width, all) := count all
  let own := { own with width }
  let (own, all) := match all with
    | '.' :: '*' :: rest => ({ own with precision := .argument .next }, rest)
    | '.' :: rest => let (precision, rest) := count rest; ({ own with precision }, rest)
    | _ => (own, all)
  match all with
  | '?' :: rest => ({ own with kind := "?" }, rest)
  | _ => match word all with
    | (kind, '?' :: rest) => ({ own with kind := String.ofList kind ++ "?" }, rest)
    | (kind, rest) => ({ own with kind := String.ofList kind }, rest)

/-- "format_string := text [ maybe_format text ] *", "maybe_format := '{' '{' | '}' '}' | format", "format := '{' [ argument ] [ ':' format_spec ] [ ws ] * '}'". Nothing, if it's none. -/
def pieces : (most : Nat) → List Char → (text : List Char) → Option (List Piece)
  | 0, _, _ => none
  | most + 1, all, text =>
    let before := if text.isEmpty then [] else [Piece.text (String.ofList text.reverse)]
    match all with
    | [] => some before
    | '{' :: '{' :: rest => pieces most rest ('{' :: text)
    | '}' :: '}' :: rest => pieces most rest ('}' :: text)
    | '}' :: _ => none
    | '{' :: rest =>
      let rest := rest.dropWhile Char.isWhitespace
      let (argument, rest) := match digits rest with
        | (own@(_ :: _), rest) => (Which.index (number own), rest)
        | ([], _) => match word rest with
          | ([], _) => (.next, rest)
          | (own, rest) => (.name (String.ofList own), rest)
      let (own, rest) := match rest.dropWhile Char.isWhitespace with
        | ':' :: rest => spec { argument } rest
        | rest => ({ argument }, rest)
      match rest.dropWhile Char.isWhitespace with
      | '}' :: rest => (pieces most rest []).map fun behind => before ++ .place own :: behind
      | _ => none
    | c :: rest => pieces most rest (c :: text)

def piecesOf (text : String) : Option (List Piece) := pieces (text.length + 1) text.toList []

/-- The functions of `core::fmt::rt::Argument` by the types: "The current mapping of types to traits is" the list of `std::fmt`. -/
def functionOf : List (String × String) :=
  [("", "new_display"), ("?", "new_debug"), ("x?", "new_debug"), ("X?", "new_debug"), ("o", "new_octal"), ("x", "new_lower_hex"), ("X", "new_upper_hex"), ("p", "new_pointer"), ("b", "new_binary"),
   ("e", "new_lower_exp"), ("E", "new_upper_exp")]

/-- An entry of the arguments: the argument and how it's made, where `from_usize` is for a width and a precision. -/
abbrev Entry := Nat × String

/-- A format string with its arguments: the template without its end, the entries, and where the next argument is. -/
structure Build where
  template : List UInt8 := []
  entries : Array Entry := #[]
  /-- "… this `{}` … the 'next argument' counter": which argument is next, and which entry. -/
  next : Nat := 0
  nextEntry : Nat := 0
  /-- The names that stand for variables around, and come behind the arguments. -/
  captured : Array String := #[]

/-- "Flags, with the following bit fields" (core::fmt::FormattingOptions). -/
def Placeholder.flags (own : Placeholder) : Nat :=
  let align := match own.align with
    | some '<' => 0
    | some '>' => 1
    | some '^' => 2
    | _ => 3
  let bit (isSet : Bool) (place : Nat) : Nat := if isSet then 2 ^ place else 0
  (own.fill.getD ' ').toNat + bit (own.sign == some '+') 21 + bit (own.sign == some '-') 22 + bit own.isAlternate 23 + bit own.isZero 24 + bit (own.kind == "x?") 25 + bit (own.kind == "X?") 26
    + bit (own.width != .none) 27 + bit (own.precision != .none) 28 + align * 2 ^ 29

def littleEndian (width : Nat) (n : Nat) : List UInt8 := (List.range width).map fun i => UInt8.ofNat (n / 256 ^ i)

/-- "For pieces of up to 127 bytes, these are represented as a single byte containing the length followed directly by the bytes of the string. For larger pieces up to u16::MAX bytes, these are
represented as a 0x80 followed by their length in 16-bit little endian", and "longer pieces are split into multiple pieces". -/
def textPiece (text : String) : List UInt8 :=
  let chunk (own : List UInt8) : List UInt8 := if own.length < 128 then UInt8.ofNat own.length :: own else 0x80 :: littleEndian 2 own.length ++ own
  let (done, last) := text.toList.foldl (fun (done, last) c =>
    let own := c.toString.toUTF8.toList
    if last.length + own.length > 65535 then (done ++ chunk last, own) else (done, last ++ own)) (([] : List UInt8), ([] : List UInt8))
  if last.isEmpty then done else done ++ chunk last

section
/- How many arguments have no name, and the names of the others, in their order. -/
variable (positional : Nat) (names : List String)

/-- The number of an argument. "If a named parameter does not appear in the argument list, `format!` will reference a variable with that name in the current scope." -/
def Build.find (build : Build) : Which → Option (Nat × Build)
  /- "If omitted it is assumed to be 'the next argument'" (std::fmt), also if that one has a name. -/
  | .next => if build.next < positional + names.length then some (build.next, { build with next := build.next + 1 }) else none
  | .index n => if n < positional + names.length then some (n, build) else none
  | .name own => match names.findIdx? (· == own) with
    | some i => some (positional + i, build)
    | none => match build.captured.findIdx? (· == own) with
      | some i => some (positional + names.length + i, build)
      | none => some (positional + names.length + build.captured.size, { build with captured := build.captured.push own })

def Build.entry (build : Build) (own : Entry) : Nat × Build :=
  match build.entries.findIdx? (· == own) with
  | some i => (i, build)
  | none => (build.entries.size, { build with entries := build.entries.push own })

/-- A count of a placeholder: what stands in its field, and whether that is an index. -/
def Build.count (build : Build) : Count → Option (Option Nat × Bool × Build)
  | .none => some (none, false, build)
  | .is n => some (some n, false, build)
  | .argument own => do
    let (argument, build) ← build.find positional names own
    let (entry, build) := build.entry (argument, "from_usize")
    return (some entry, true, build)

/-- "Placeholders … are represented as a byte with the highest two bits set, followed by zero or more fields depending on the flags in the first byte" (core::fmt::Arguments). -/
def Build.place (build : Build) (own : Placeholder) : Option Build := do
  let function ← functionOf.lookup own.kind
  /- "If a format string in the fashion of `{:<spec>.*}` is used, then the first input holds the `usize` precision, and the second holds the value to print." -/
  let (precision, isPrecisionIndex, build) ← build.count positional names own.precision
  let (argument, build) ← build.find positional names own.argument
  let (width, isWidthIndex, build) ← build.count positional names own.width
  let (entry, build) := build.entry (argument, function)
  let flags := own.flags
  let hasFlags := flags != ' '.toNat + 3 * 2 ^ 29
  let bit (isSet : Bool) (value : Nat) : Nat := if isSet then value else 0
  let first := 0xC0 + bit hasFlags 1 + bit width.isSome 2 + bit precision.isSome 4 + bit (entry != build.nextEntry) 8 + bit isWidthIndex 16 + bit isPrecisionIndex 32
  let bytes := UInt8.ofNat first :: (if hasFlags then littleEndian 4 flags else []) ++ (width.elim [] (littleEndian 2)) ++ (precision.elim [] (littleEndian 2))
    ++ (if entry != build.nextEntry then littleEndian 2 entry else [])
  return { build with template := build.template ++ bytes, nextEntry := entry + 1 }

def build (all : List Piece) : Option Build := all.foldlM (fun (build : Build) piece => match piece with
  | .text own => some { build with template := build.template ++ textPiece own }
  | .place own => build.place positional names own) {}
end

end Rust.Written.Format
