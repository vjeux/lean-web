import Shaders.Glsl.Gen.Es100.Words
import Shaders.Glsl.Gen.Es300.Words
import Shaders.Glsl.Source

/-!
# Tokens

Comments, and the tokens of the preprocessor and of the language (GLSL ES 3.00 §3.1, §3.2, §3.6 to §3.9, §4.1.3 and §4.1.4).
-/

namespace Shaders.Glsl

/-- What is wrong with a shader, with the line and the string that a message names [3.3/6]. -/
structure Wrong where
  what : String
  place : Place
deriving DecidableEq, Repr, Inhabited

/-- A part of a compiler that stops at the first error. -/
abbrev Checked (α : Type) := Except Wrong α

def wrong {α : Type} (what : String) (place : Place) : Checked α := .error { what, place }

/-- What a token of the preprocessor is [3.1/25]. -/
inductive PieceKind where
  | name
  | number
  | sign
  /-- A character that no token begins with. -/
  | other
  | newline
deriving DecidableEq, Repr, Inhabited

/-- A token of the preprocessor, with its line [3.1/26]. -/
structure Piece where
  kind : PieceKind
  text : String
  place : Place
  /-- Whether white space is in front of it. -/
  isApart : Bool := false
  /-- The macros that it came from, which are not put in for it again: ISO C++, [cpp.rescan]. -/
  hidden : List String := []
deriving DecidableEq, Repr, Inhabited

/-- `a` to `z`, `A` to `Z` and `_` [3.2/9, 12; 3.9/5]. -/
def isNondigit (c : Char) : Bool := 'a' ≤ c ∧ c ≤ 'z' ∨ 'A' ≤ c ∧ c ≤ 'Z' ∨ c = '_'

/-- `0` to `9` [3.2/10, 13; 3.9/7]. -/
def isDigit (c : Char) : Bool := '0' ≤ c ∧ c ≤ '9'

/-- The space, both tabs and the form feed; what ends a line is a newline here [3.2/6]. -/
def isSpace (c : Char) : Bool := c = ' ' ∨ c = '\t' ∨ c.toNat = 11 ∨ c.toNat = 12

/-- The signs that are tokens, longer ones first [3.2/14; 5.1/3 to 20], and `#`, which is for the preprocessor [3.2/7]. There are no others [3.2/15, 16]. [3.2/23] -/
def signs : List String :=
  ["<<=", ">>=", "++", "--", "<=", ">=", "==", "!=", "&&", "||", "^^", "<<", ">>", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=",
   ".", "+", "-", "/", "*", "%", "<", ">", "[", "]", "(", ")", "{", "}", "^", "|", "&", "~", "=", "!", ":", ";", ",", "?", "#"]

/-- The letters behind a comment that began, and whether it has an end. A comment that begins with `//` goes up to the newline, which is not in it, and the other one up to its `*/`; neither has
another one inside [3.6/1]. -/
def skipComment (isLine : Bool) : List Letter → List Letter × Bool
  | [] => ([], isLine)
  | a :: rest =>
    if isLine then if a.is = '\n' then (a :: rest, true) else skipComment isLine rest
    else match rest with
      | b :: after => if a.is = '*' ∧ b.is = '/' then (after, true) else skipComment isLine rest
      | [] => ([], false)

/-- A number of the preprocessor, ISO C++ [lex.ppnumber]: a digit, or a point and a digit, and then digits, letters, points, and signs behind an `e`. So `0x1` and `2e` are one token each. -/
private def numberFrom : (isBehindE : Bool) → List Letter → List Letter × List Letter
  | _, [] => ([], [])
  | isBehindE, a :: rest =>
    if !a.isStray ∧ (isDigit a.is ∨ isNondigit a.is ∨ a.is = '.' ∨ isBehindE ∧ (a.is = '+' ∨ a.is = '-')) then
      let (word, left) := numberFrom (a.is = 'e' ∨ a.is = 'E') rest
      (a :: word, left)
    else ([], a :: rest)

/-- The place of a token that has these letters: the line of the last one, and where that line goes on right behind it, the next one. In the text it's the line of the first one; all browsers do it so
(`DIFFERENCES.md`), and it's another one only where a token has the end of a line in it or beside it. -/
private def placeOf : List Letter → Place
  | [] => default
  | [a] => if a.isJoined then { a.place with line := a.place.line + 1 } else a.place
  | _ :: rest => placeOf rest

/-- The tokens of the preprocessor [3.1/24; 12.20/6]. A comment is one space [3.1/22; 3.6/1], and any character may stand in one, and any byte [3.2/2, 25; 12.18/13, 16, 21]. [3.9/2, 3] -/
def pieces : (fuel : Nat) → (isApart : Bool) → List Letter → List Piece → Checked (List Piece)
  | 0, _, _, done => .ok done.reverse
  | _, _, [], done => .ok done.reverse
  | fuel + 1, isApart, a :: rest, done =>
    let next := (rest.head?.map (·.is)).getD ' '
    if a.is = '\n' then pieces fuel false rest ({ kind := .newline, text := "\n", place := placeOf [a], isApart } :: done)
    else if isSpace a.is ∧ !a.isStray then pieces fuel true rest done
    else if a.is = '/' ∧ (next = '/' ∨ next = '*') then
      let (left, isClosed) := skipComment (next = '/') rest.tail
      if isClosed then pieces fuel true left done else wrong "a comment has no end" a.place
    else
      let add (kind : PieceKind) (word : List Letter) (left : List Letter) :=
        pieces fuel false left ({ kind, text := String.ofList (word.map (·.is)), place := placeOf word, isApart } :: done)
      if isNondigit a.is ∧ !a.isStray then
        let (word, left) := (a :: rest).span fun b => (isNondigit b.is ∨ isDigit b.is) ∧ !b.isStray
        add .name word left
      else if !a.isStray ∧ (isDigit a.is ∨ a.is = '.' ∧ isDigit next) then
        let (word, left) := numberFrom false (a :: rest)
        add .number word left
      else
        let chars := ((a :: rest).take 3).map (·.is)
        match signs.find? fun s => s.toList.isPrefixOf chars ∧ !a.isStray with
        | some s => add .sign ((a :: rest).take s.length) ((a :: rest).drop s.length)
        | none => add .other [a] rest

/-! ## The tokens of the language -/

/-- A token of the language, with its characters and its place [3.7/1, 3]. -/
structure Word where
  token : Token
  text : String
  place : Place
deriving DecidableEq, Repr, Inhabited

/-- The name of each sign in chapter 9. [3.7/4] -/
def signTokens : List (String × Token) :=
  [("!", .BANG), ("!=", .NE_OP), ("%", .PERCENT), ("%=", .MOD_ASSIGN), ("&", .AMPERSAND), ("&&", .AND_OP), ("&=", .AND_ASSIGN), ("(", .LEFT_PAREN), (")", .RIGHT_PAREN), ("*", .STAR), ("*=", .MUL_ASSIGN),
   ("+", .PLUS), ("++", .INC_OP), ("+=", .ADD_ASSIGN), (",", .COMMA), ("-", .DASH), ("--", .DEC_OP), ("-=", .SUB_ASSIGN), (".", .DOT), ("/", .SLASH), ("/=", .DIV_ASSIGN), (":", .COLON), (";", .SEMICOLON),
   ("<", .LEFT_ANGLE), ("<<", .LEFT_OP), ("<<=", .LEFT_ASSIGN), ("<=", .LE_OP), ("=", .EQUAL), ("==", .EQ_OP), (">", .RIGHT_ANGLE), (">=", .GE_OP), (">>", .RIGHT_OP), (">>=", .RIGHT_ASSIGN),
   ("?", .QUESTION), ("[", .LEFT_BRACKET), ("]", .RIGHT_BRACKET), ("^", .CARET), ("^=", .XOR_ASSIGN), ("^^", .XOR_OP), ("{", .LEFT_BRACE), ("|", .VERTICAL_BAR), ("|=", .OR_ASSIGN), ("||", .OR_OP),
   ("}", .RIGHT_BRACE), ("~", .TILDE)]

/-- The value of digits in a base, if each is one of it. -/
def digitsOf (base : Nat) (all : List Char) : Option Nat := all.foldlM (init := 0) fun n c =>
  let digit := if isDigit c then c.toNat - 48 else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87 else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 55 else 99
  if digit < base then some (base * n + digit) else none

/-- An integer constant: its value and whether it has the suffix `u` or `U` [4.1.3/11 to 14, 29]. Decimal ones begin with another digit than 0 [4.1.3/15, 24], octal ones with 0 [4.1.3/16 to 18, 26]
and hexadecimal ones with `0x` or `0X`, with a digit behind it at least [4.1.3/19, 28]. [4.1.3/20 to 23, 25, 27, 30, 31] -/
def integerConstant (text : String) : Option (Nat × Bool) :=
  let all := text.toList
  let isUnsigned := all.getLast? = some 'u' ∨ all.getLast? = some 'U'
  let all := if isUnsigned then all.dropLast else all
  let value := match all with
    | '0' :: 'x' :: d :: rest | '0' :: 'X' :: d :: rest => digitsOf 16 (d :: rest)
    | '0' :: rest => digitsOf 8 rest
    | d :: rest => digitsOf 10 (d :: rest)
    | [] => none
  value.map (·, decide isUnsigned)

/-- A floating point constant: its digits as an integer, and the power of ten that they are multiplied with [4.1.4/8 to 18]. Digits with a point among them or at an end, or an exponent
part, and then `f` or `F`, if one stands there; without a point there has to be the exponent part [4.1.4/19]. Nothing limits how many digits there are [4.1.4/23; 12.42/24]. [4.1.4/20 to 22] -/
def floatConstant (text : String) : Option (Nat × Int) :=
  let all := text.toList
  let all := match all.getLast? with
    | some 'f' | some 'F' => all.dropLast
    | _ => all
  let (before, rest) := all.span isDigit
  let (hasPoint, behind, rest) := match rest with
    | '.' :: rest => let (behind, rest) := rest.span isDigit; (true, behind, rest)
    | _ => (false, [], rest)
  let exponent : Option Int := match rest with
    | [] => if hasPoint then some 0 else none
    | e :: rest => if e ≠ 'e' ∧ e ≠ 'E' then none else
      let (isNegative, digits) := match rest with
        | '-' :: digits => (true, digits)
        | '+' :: digits => (false, digits)
        | digits => (false, digits)
      if digits.isEmpty then none else (digitsOf 10 digits).map fun n => if isNegative then -(n : Int) else n
  if before.isEmpty ∧ behind.isEmpty then none
  else do return (← digitsOf 10 (before ++ behind), (← exponent) - behind.length)

/-- The greatest length of a name [3.5/30; 3.9/10]. -/
def mostLetters : Nat := 1024

/-- The keywords of a version [3.8/2 to 25], and the words that no shader may use [3.8/27 to 56; 1.3/15; 1.5/4; 10.2/6]. [3.8/1] -/
def Version.keywords : Version → List (String × Token)
  | .es100 => Es100.keywords
  | .es300 => Es300.keywords

def Version.reserved : Version → List String
  | .es100 => Es100.reserved
  | .es300 => Es300.reserved

/-- The token of the language that one of the preprocessor is [3.1/33]. Whether a name is that of a type, the scopes say, which the parser knows. [3.2/22; 4.1.3/51, 52, 55] -/
def wordOf (version : Version) (p : Piece) : Checked Word :=
  let be (token : Token) : Checked Word := .ok { token, text := p.text, place := p.place }
  match p.kind with
  | .name => match version.keywords.lookup p.text with
    | some token => be token
    | none =>
      if version.reserved.contains p.text then wrong s!"{p.text} is reserved" p.place
      -- A longer name is an error [3.9/11; 10.2/7].
      else if p.text.length > mostLetters then wrong "a name is too long" p.place
      -- By the text such a name is no error [3.8/57, 58], and in all browsers it is (`DIFFERENCES.md`).
      else if (p.text.splitOn "__").length > 1 then wrong s!"{p.text} has two underscores" p.place
      else be .IDENTIFIER
  | .number => match integerConstant p.text with
    -- No more than 32 bits [4.1.3/32; 10.2/8; 12.42/8].
    | some (n, isUnsigned) => if n ≥ 2 ^ 32 then wrong s!"{p.text} needs more than 32 bits" p.place else be (if isUnsigned then .UINTCONSTANT else .INTCONSTANT)
    | none => if (floatConstant p.text).isSome then be .FLOATCONSTANT else wrong s!"{p.text} is not a number" p.place
  | .sign => match signTokens.lookup p.text with
    | some token => be token
    | none => wrong s!"{p.text} is no token" p.place
  -- Only the characters of §3.2 are left behind the preprocessor [3.2/11; 12.18/8].
  | .other => wrong "a character that no token has" p.place
  | .newline => wrong "a newline" p.place

end Shaders.Glsl
