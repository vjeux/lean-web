import Pdf.Characters
import Pdf.Fault
import Pdf.Object

/-!
# The tokens of a file (ISO 32000-2, 7.2 and 7.3)

A token is a string, a name, one of the signs around arrays and dictionaries, or a sequence of regular characters: a number, a keyword, or
an operator. Said for whoever writes a file, and nothing to a reader: 0x2aa2aca0, 0xae7dfd48 (keys and keywords are ASCII).
-/

namespace Pdf

inductive Token where
  | string (bytes : ByteArray)
  | name (name : String)
  /-- `[` and `]` -/
  | openArray
  | closeArray
  /-- `<<` and `>>` (0xd37b5f9a) -/
  | openDictionary
  | closeDictionary
  /-- Regular characters. -/
  | regular (characters : List UInt8)
  /-- There is none any more. -/
  | dataEnd
deriving Inhabited

/-! ## Literal strings (7.3.4.2)

They are one of the two ways to write a string (7.3.4.1: 0x73fb4a37). -/

/-- What stands behind `\` for a character, with the character's number (table 3). -/
def escapes : List (UInt8 × UInt8) := Gen.escapeSequences.filterMap fun one =>
  match one.sequence.toUTF8.toList, one.code with
  | [_, c], some code => some (c, code.toUInt8)
  | _, _ => none

def isOctal (c : UInt8) : Bool := '0'.toUInt8 ≤ c && c ≤ '7'.toUInt8

/-- One, two or three octal digits, as many as there are (0xa875ebfc), after those that are read already: what they say, and the place
behind them. -/
def octal (bytes : ByteArray) : (atMost pos value : Nat) → Nat × Nat
  | 0, pos, value => (value, pos)
  | atMost + 1, pos, value =>
    match bytes[pos]? with
    | some c => if isOctal c then octal bytes atMost (pos + 1) (8 * value + (c.toNat - '0'.toNat)) else (value, pos)
    | none => (value, pos)

/-- What stands behind `\` (0x46b701e7): the character that it is for, if there is one, and the place behind it.

- Digits are the character's number, and what is above eight bits is ignored (table 3, 0xa875ebfc).
- The end of a line is no part of the string (0x59c3342e, 0x97661fb0).
- Behind it something else can stand, and then `\` alone is ignored (0x3489207a). -/
def escape (bytes : ByteArray) (pos : Nat) : Option UInt8 × Nat :=
  match bytes[pos]? with
  | none => (none, pos)
  | some c =>
    if isOctal c then let (value, next) := octal bytes 3 pos 0; (some value.toUInt8, next)
    else if isLineEnd c then (none, behindLineEnd bytes pos)
    else match escapes.lookup c with
      | some code => (some code, pos + 1)
      | none => (none, pos)

/-- The bytes of a literal string, from a place inside of it on (0xa79af145), before any operator has it (9.4.3, 0x301e4e92). `depth` pairs of parentheses are open in it, which need
nothing before them (0xfee2f9ac, 0x0a454b60). The end of a line stands there as it is written, as both viewers have it, and isn't made a LINE FEED (0x57556bf4;
`docs/spec-issues/pdf-line-ends-in-strings.md`). -/
def literal (bytes : ByteArray) (start : Nat) : (fuel pos depth : Nat) → (before : ByteArray) → Read ByteArray
  | 0, _, _, _ => .error ⟨start, .openString⟩
  | fuel + 1, pos, depth, before =>
    match bytes[pos]? with
    | none => .error ⟨start, .openString⟩
    | some c =>
      if c == ')'.toUInt8 then
        match depth with
        | 0 => .ok (before, pos + 1)
        | depth + 1 => literal bytes start fuel (pos + 1) depth (before.push c)
      else if c == '('.toUInt8 then literal bytes start fuel (pos + 1) (depth + 1) (before.push c)
      else if c == '\\'.toUInt8 then
        match escape bytes (pos + 1) with
        | (some c, next) => literal bytes start fuel next depth (before.push c)
        | (none, next) => literal bytes start fuel next depth before
      else literal bytes start fuel (pos + 1) depth (before.push c)

/-! ## Hexadecimal strings (7.3.4.3) -/

def hexadecimalDigit? (c : UInt8) : Option Nat :=
  if '0'.toUInt8 ≤ c && c ≤ '9'.toUInt8 then some (c.toNat - '0'.toNat)
  else if 'A'.toUInt8 ≤ c && c ≤ 'F'.toUInt8 then some (c.toNat - 'A'.toNat + 10)
  else if 'a'.toUInt8 ≤ c && c ≤ 'f'.toUInt8 then some (c.toNat - 'a'.toNat + 10)
  else none

/-- The bytes of a hexadecimal string, from a place inside of it on (0xb21e993c): two digits for each, with white space wherever it stands
(0x97901548). `first` is a digit without its second one, and where none comes that is 0 (0x832eb02e). -/
def hexadecimal (bytes : ByteArray) : (fuel pos : Nat) → (first : Option Nat) → (before : ByteArray) → Read ByteArray
  | 0, pos, _, _ => .error ⟨pos, .hexadecimal⟩
  | fuel + 1, pos, first, before =>
    match bytes[pos]? with
    | none => .error ⟨pos, .hexadecimal⟩
    | some c =>
      if c == '>'.toUInt8 then
        .ok (match first with | some digit => before.push (16 * digit).toUInt8 | none => before, pos + 1)
      else if isWhite c then hexadecimal bytes fuel (pos + 1) first before
      else match hexadecimalDigit? c, first with
        | some digit, some first => hexadecimal bytes fuel (pos + 1) none (before.push (16 * first + digit).toUInt8)
        | some digit, none => hexadecimal bytes fuel (pos + 1) (some digit) before
        | none, _ => .error ⟨pos, .hexadecimal⟩

/-! ## Names (7.3.5) -/

/-- The characters of a name (0xea0896ec): the regular ones behind `/` (0xdeefc721), each as itself or as `#` and its number in two
hexadecimal digits (0xf484c154, 0xe4cb8dba). What is no regular character can only stand there by its number (0x2a50647d, 0x0c5f37dd), and
the character 0 not at all (0xb082f4f1). -/
def nameOf : (characters : List UInt8) → (place : Nat) → (before : List UInt8) → Except Fault String
  | [], _, before => .ok (text before.reverse)
  | c :: rest, place, before =>
    if c != '#'.toUInt8 then nameOf rest (place + 1) (c :: before)
    else match rest with
      | a :: b :: rest =>
        match hexadecimalDigit? a, hexadecimalDigit? b with
        | some 0, some 0 => .error ⟨place, .nullInName⟩
        | some a, some b => nameOf rest (place + 3) ((16 * a + b).toUInt8 :: before)
        | _, _ => .error ⟨place, .nameEscape⟩
      | _ => .error ⟨place, .nameEscape⟩

/-! ## Tokens -/

/-- The token at a place, which has neither white space nor a comment. -/
def tokenAt (bytes : ByteArray) (pos : Nat) : Except Fault (Token × Nat) :=
  match bytes[pos]? with
  | none => .ok (.dataEnd, pos)
  | some c =>
    if isRegular c then let (characters, next) := regular bytes Class.inFile bytes.size pos []; .ok (.regular characters, next)
    else if c == '/'.toUInt8 then do
      -- `/` begins a name (0x139f45cd, 0x638dffe4), which can have no characters at all (0x111cadfd).
      let (characters, next) := regular bytes Class.inFile bytes.size (pos + 1) []
      return (.name (← nameOf characters (pos + 1) []), next)
    else if c == '('.toUInt8 then do
      let (string, next) ← literal bytes pos bytes.size (pos + 1) 0 .empty
      return (.string string, next)
    else if c == '['.toUInt8 then .ok (.openArray, pos + 1)
    else if c == ']'.toUInt8 then .ok (.closeArray, pos + 1)
    else if c == '<'.toUInt8 then
      if bytes[pos + 1]? = some '<'.toUInt8 then .ok (.openDictionary, pos + 2)
      else do
        let (string, next) ← hexadecimal bytes bytes.size (pos + 1) none .empty
        return (.string string, next)
    else if c == '>'.toUInt8 then
      if bytes[pos + 1]? = some '>'.toUInt8 then .ok (.closeDictionary, pos + 2) else .error ⟨pos, .angle⟩
    else .error ⟨pos, .parenthesis⟩

end Pdf
