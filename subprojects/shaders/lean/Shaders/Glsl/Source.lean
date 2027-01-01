import Std.Data.HashMap
/-!
# The source of a GLSL ES shader

What happens to the text of a shader before its preprocessor runs (GLSL ES 3.00, §3.1 to §3.6; GLSL ES 1.00, §3.1 to §3.6): which version of the language it is, its lines, its comments, and the tokens that the
preprocessor sees. Khronos's words may not stand here, so what follows names the sections only.
-/

namespace Shaders.Glsl

/-- The two versions of the language that WebGL has. -/
inductive Version where
  /-- GLSL ES 1.00, which a shader without a version is in. -/
  | es100
  /-- GLSL ES 3.00. -/
  | es300
deriving DecidableEq, Repr, Inhabited

/-- The number that `__VERSION__` stands for (§3.5). -/
def Version.number : Version → Nat
  | .es100 => 100
  | .es300 => 300

/-- Which processor a shader is for (§2). -/
inductive ShaderKind where
  | vertex
  | fragment
deriving DecidableEq, Repr, Inhabited

/-- Why a shader does not compile, or a program does not link. -/
inductive Why where
  /-- The numbers of §10 and §11 of the two texts, with what is wrong. -/
  | error (number message : String)
  /-- What nobody has written yet. -/
  | unsupported (what : String)
deriving DecidableEq, Repr, Inhabited

/-- What is wrong, and in which line. -/
structure Problem where
  line : Nat
  why : Why
deriving DecidableEq, Repr, Inhabited

abbrev Checked (α : Type) := Except Problem α

def wrong {α : Type} (line : Nat) (number message : String) : Checked α := .error { line, why := .error number message }

def missing {α : Type} (line : Nat) (what : String) : Checked α := .error { line, why := .unsupported what }

/-! ## Characters and lines -/

/-- A character with the number of its line. -/
abbrev Placed := Char × Nat

/-- The characters with their lines, where each end of a line is one newline. A carriage return and a line feed beside each other are one. -/
def lines : (line : Nat) → List Char → List Placed
  | _, [] => []
  | n, '\r' :: '\n' :: rest | n, '\n' :: '\r' :: rest => ('\n', n) :: lines (n + 1) rest
  | n, '\r' :: rest | n, '\n' :: rest => ('\n', n) :: lines (n + 1) rest
  | n, c :: rest => (c, n) :: lines n rest

/-- Lines that end with a backslash go on in the next one: both characters are gone. WebGL 1.0 (§4.3) has that for GLSL ES 1.00 too. -/
def joined : List Placed → List Placed
  | [] => []
  | ('\\', _) :: ('\n', _) :: rest => joined rest
  | c :: rest => c :: joined rest

mutual
/-- The text with a space for each comment (§3.6). A newline in a comment stays where the version keeps the places of lines: in both, the numbers of the lines are on the characters already. -/
def uncommented : List Placed → Checked (List Placed)
  | [] => .ok []
  | ('/', n) :: ('/', _) :: rest => do return (' ', n) :: (← lineComment rest)
  | ('/', n) :: ('*', _) :: rest => do return (' ', n) :: (← blockComment n rest)
  | c :: rest => do return c :: (← uncommented rest)

def lineComment : List Placed → Checked (List Placed)
  | [] => .ok []
  | ('\n', n) :: rest => do return ('\n', n) :: (← uncommented rest)
  | _ :: rest => lineComment rest

def blockComment (start : Nat) : List Placed → Checked (List Placed)
  | [] => wrong start "P0001" "a comment has no end"
  | ('*', _) :: ('/', _) :: rest => uncommented rest
  | _ :: rest => blockComment start rest
end

def isLetter (c : Char) : Bool := c.isAlpha || c = '_'
def isWordPart (c : Char) : Bool := isLetter c || c.isDigit

/-- A space, a tab and so on, without the newline (§3.2). -/
def isBlank (c : Char) : Bool := c = ' ' || c = '\t' || c = Char.ofNat 11 || c = Char.ofNat 12

/-! ## Tokens of the preprocessor -/

inductive TokenKind where
  | identifier
  /-- What begins like a number. Whether it is one is asked when the preprocessor is through. -/
  | number
  | operator
  /-- A character that the language does not have (§3.2). -/
  | other
  | newline
deriving DecidableEq, Repr, Inhabited

structure Token where
  kind : TokenKind
  text : String
  line : Nat
  /-- Whether nothing stands between it and the token before it, which decides what a macro with parameters is (§3.5). -/
  isAttached : Bool := false
  /-- The names of the macros whose expansion it came from, and which do not expand it again. -/
  hidden : List String := []
deriving DecidableEq, Repr, Inhabited

/-- The operators with more than one character, the longest first (§5.1). -/
def longOperators : List String :=
  ["<<=", ">>=", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "^^", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="]

/-- The characters of the other operators and signs (§3.2). -/
def signs : List Char := "!#%&()*+,-./:;<=>?[]^{|}~".toList

/-- How many characters a number has: digits, letters and periods, and a sign behind an `e`. In `0xe+1` the sign is none of it, for there the `e` is a digit. -/
def numberLength (isHexadecimal : Bool) : (before : Char) → List Placed → Nat
  | _, [] => 0
  | before, (c, _) :: rest =>
    if isWordPart c ∨ c = '.' ∨ ((c = '+' ∨ c = '-') ∧ !isHexadecimal ∧ (before = 'e' ∨ before = 'E')) then 1 + numberLength isHexadecimal c rest else 0

def textOf (all : List Placed) : String := String.ofList (all.map (·.1))

/-- One token, if there is one in front, with the characters behind it. -/
def nextToken (isAttached : Bool) : List Placed → Option (Token × List Placed)
  | [] => none
  | (c, line) :: rest =>
    let all := (c, line) :: rest
    let taken (kind : TokenKind) (n : Nat) : Token × List Placed := ({ kind, text := textOf (all.take n), line, isAttached }, all.drop n)
    if c = '\n' then some (taken .newline 1)
    else if isLetter c then some (taken .identifier (all.takeWhile fun p => isWordPart p.1).length)
    else if c.isDigit ∨ (c = '.' ∧ (rest.head?.any fun p => p.1.isDigit)) then
      let isHexadecimal := c = '0' ∧ rest.head?.any fun p => p.1 = 'x' ∨ p.1 = 'X'
      some (taken .number (1 + numberLength isHexadecimal c rest))
    else match longOperators.find? fun op => textOf (all.take op.length) = op with
      | some op => some (taken .operator op.length)
      | none => some (taken (if signs.contains c then .operator else .other) 1)

/-- All tokens, with the newlines. `fuel` is at least the number of characters, of which each token takes one or more. -/
def tokens : (fuel : Nat) → (isAttached : Bool) → List Placed → List Token
  | 0, _, _ => []
  | fuel + 1, isAttached, all => match all with
    | [] => []
    | (c, _) :: rest =>
      if isBlank c then tokens fuel false rest
      else match nextToken isAttached all with
        | none => []
        | some (t, rest) => t :: tokens fuel (t.kind ≠ .newline) rest

/-! ## The version (§3.4) -/

/-- Which version a shader is in. GLSL ES 3.00 has the directive in the first line, before comments and continued lines are looked at; in GLSL ES 1.00 only spaces and comments may stand in front of it, which is
asked with the tokens that are left. -/
def versionOf (source : List Char) : Version :=
  let first := source.takeWhile fun c => c ≠ '\n' ∧ c ≠ '\r'
  let trimmed := first.dropWhile isBlank
  match trimmed with
  | '#' :: rest =>
    let words := ((String.ofList rest).splitToList isBlank).filter (· ≠ "")
    if words = ["version", "300", "es"] then .es300 else .es100
  | _ => .es100

/-- The tokens of a shader, each at its line. -/
def tokensOf (source : String) : Checked (Version × List Token) := do
  let all := source.toList
  let text ← uncommented (joined (lines 1 all))
  return (versionOf all, tokens (text.length + 1) false text)

end Shaders.Glsl
