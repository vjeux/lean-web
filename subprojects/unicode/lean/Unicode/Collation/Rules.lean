import Unicode.Normalization.Forms

/-!
# The syntax of tailorings

UTS #35 Part 5, `#Rules` to `#Special_Purpose_Commands`: how a text says what differs from the root order. This reads a text
into its rules and does nothing with them. What a rule means is in `Unicode.Collation.Tailoring`.

The definitions say in this project's words what the sections with these names ask for.
-/

namespace Unicode.Collation

/-- How strong a difference is: its level, or none. -/
inductive Strength where
  | primary
  | secondary
  | tertiary
  | quaternary
  | identical
deriving Repr, DecidableEq, Hashable, Inhabited

/-- The positions that a reset can name in the place of a string (`#Logical_Reset_Positions`). -/
inductive Position where
  | tertiaryIgnorable
  | secondaryIgnorable
  | primaryIgnorable
  | variable
  | regular
  | implicit
  | trailing
deriving Repr, DecidableEq, Inhabited

/-- Where a chain of rules begins. -/
inductive Anchor where
  | text (string : List Nat)
  | position (isLast : Bool) (position : Position)
deriving Repr, DecidableEq, Inhabited

/-- One rule, or one of the settings and commands that can stand between them. -/
inductive Rule where
  /-- `&` with a string or a position, and `[before n]` for a place in front of it. -/
  | reset (before : Option Strength) (anchor : Anchor)
  /-- A relation: `prefix | string / extension`. One with a `*` is as many of these as it has characters. -/
  | relation (strength : Strength) (before string extension : List Nat)
  /-- `[keyword value]`, whose words are separated by one space each. -/
  | setting (words : List String)
  | importing (tag : String)
  /-- A key of a language tag with its value, which sets the same as a setting does. No text of rules has one. -/
  | key (name value : String)
  /-- `< [variable top]`, which the text has given up for `[maxVariable …]`. -/
  | variableTop
  /-- A set of characters as it is written: its syntax is that of sets, and not of rules. -/
  | suppressContractions (set : List Nat)
  | optimize (set : List Nat)
deriving Repr, DecidableEq, Inhabited

/-- What is wrong with a text, and how many characters are left of it from there on. -/
structure RuleError where
  why : String
  left : Nat
deriving Repr, DecidableEq, Inhabited

namespace Rules

variable (db : Database)

/-- The characters that the syntax keeps for itself: the punctuation and the symbols of ASCII. [Rules/prose-3] -/
def isSyntax (c : Nat) : Bool :=
  (Nat.ble 0x21 c && Nat.ble c 0x2F) || (Nat.ble 0x3A c && Nat.ble c 0x40) || (Nat.ble 0x5B c && Nat.ble c 0x60) ||
    (Nat.ble 0x7B c && Nat.ble c 0x7E)

def skipSpace (text : List Nat) : List Nat := text.dropWhile db.isPatternWhiteSpace

/-! ## Escapes

UTS #35 Part 5, `#Rules`, names `\uhhhh`, `\U00hhhhhh` and the usual ones, two of them, `\t` and `\n`. For all others it goes to the documentation of ICU's `UnicodeString::unescape()`, from which they are (`docs/open-points.md`). They are resolved before the rules are
read, as it says, so an escaped character of the syntax still needs apostrophes. -/

def hexDigit? (c : Nat) : Option Nat :=
  if Nat.ble 0x30 c && Nat.ble c 0x39 then some (c - 0x30)
  else if Nat.ble 0x41 c && Nat.ble c 0x46 then some (c - 0x37)
  else if Nat.ble 0x61 c && Nat.ble c 0x66 then some (c - 0x57)
  else none

/-- The number that the digits at the beginning of a text are, `most` of them at most; how many there are, and what is behind them. -/
def digitsFrom (base : Nat) : (most : Nat) → (text : List Nat) → (value : Nat) → Nat × Nat × List Nat
  | 0, text, value => (value, 0, text)
  | _, [], value => (value, 0, [])
  | most + 1, c :: rest, value => match (hexDigit? c).filter (· < base) with
    | some digit => let (value, count, rest) := digitsFrom base most rest (base * value + digit); (value, count + 1, rest)
    | none => (value, 0, c :: rest)

/-- The characters that a letter after a backslash stands for. -/
def namedEscape? : Nat → Option Nat
  | 0x61 => some 0x7
  | 0x62 => some 0x8
  | 0x74 => some 0x9
  | 0x6E => some 0xA
  | 0x76 => some 0xB
  | 0x66 => some 0xC
  | 0x72 => some 0xD
  | 0x65 => some 0x1B
  | _ => none

/-- What stands behind a backslash, and what is left: `\uhhhh`, `\Uhhhhhhhh`, `\xhh` with one digit or two, `\x{h…}`, `\ooo` with up to three octal digits, `\cX`, a letter with a meaning, and else the character itself. `none` for one that has
too few digits, or a number that is no code point. -/
def escape? (text : List Nat) : Option (Nat × List Nat) := do
  let (value, rest) ← match text with
    | [] => none
    | 0x75 :: rest => let (value, count, rest) := digitsFrom 16 4 rest 0; if count == 4 then some (value, rest) else none
    | 0x55 :: rest => let (value, count, rest) := digitsFrom 16 8 rest 0; if count == 8 then some (value, rest) else none
    | 0x78 :: 0x7B :: rest => match digitsFrom 16 8 rest 0 with
      | (value, _ + 1, 0x7D :: rest) => some (value, rest)
      | _ => none
    | 0x78 :: rest => let (value, count, rest) := digitsFrom 16 2 rest 0; if count == 0 then none else some (value, rest)
    | 0x63 :: c :: rest => some (c % 32, rest)
    | c :: rest => match digitsFrom 8 3 (c :: rest) 0 with
      | (value, _ + 1, rest) => some (value, rest)
      | _ => some ((namedEscape? c).getD c, rest)
  if value ≤ 0x10FFFF then some (value, rest) else none

/-- Two halves of a surrogate pair that came from escapes as one character. -/
def joinSurrogates : List Nat → List Nat
  | [] => []
  | c :: rest => match joinSurrogates rest with
    | d :: more => if 0xD800 ≤ c && c < 0xDC00 && 0xDC00 ≤ d && d < 0xE000 then (0x10000 + (c - 0xD800) * 0x400 + (d - 0xDC00)) :: more else c :: d :: more
    | [] => [c]

/-- A text with its escapes resolved. Every step takes a character or more, so `fuel` is as many as there are. [Rules/prose-6/1 to 6; Rules/requirement-1/1, 2] -/
def unescape (text : List Nat) : Except RuleError (List Nat) := joinSurrogates <$> go text.length text
where
  go : (fuel : Nat) → (text : List Nat) → Except RuleError (List Nat)
    | 0, text => .ok text
    | _, [] => .ok []
    | fuel + 1, c :: rest => match c == 0x5C, escape? rest with
      | true, some (c, rest) => (c :: ·) <$> go fuel rest
      | true, none => .error ⟨"no escape is like this", rest.length⟩
      | false, _ => (c :: ·) <$> go fuel rest

/-! ## Strings -/

/-- A string up to white space or a character of the syntax. Apostrophes enclose what is taken literally, and two of them are
one, inside and outside. `found` has what was read, the last character first. [Rules/prose-4/1, 2; Rules/prose-5/1 to 3] -/
def takeString : (fuel : Nat) → (isQuoted : Bool) → (found text : List Nat) → Except RuleError (List Nat × List Nat)
  | 0, _, _, text => .error ⟨"the string has no end", text.length⟩
  | _, true, _, [] => .error ⟨"an apostrophe is not closed", 0⟩
  | _, false, found, [] => .ok (found.reverse, [])
  | fuel + 1, isQuoted, found, c :: rest => match c, rest with
    | 0x27, 0x27 :: rest => takeString fuel isQuoted (0x27 :: found) rest
    | 0x27, _ => takeString fuel (!isQuoted) found rest
    | _, _ => match isQuoted || !(isSyntax c || db.isPatternWhiteSpace c) with
      | true => takeString fuel isQuoted (c :: found) rest
      | false => .ok (found.reverse, c :: rest)

/-- Whether a character can be in a rule: U+FFFD to U+FFFF have fixed places (`#tailored_noncharacter_weights`), and half a surrogate pair is no character. [tailored_noncharacter_weights/prose-5/1 to 3; tailored_noncharacter_weights/data-2] -/
def isAllowed (c : Nat) : Bool := !(Nat.ble 0xFFFD c && Nat.ble c 0xFFFF) && !(Nat.ble 0xD800 c && Nat.blt c 0xE000)

/-- A string that has to be there, and the text behind the white space that follows. -/
def string (text : List Nat) : Except RuleError (List Nat × List Nat) := do
  let text := skipSpace db text
  let (own, rest) ← takeString db (text.length + 1) false [] text
  if own.isEmpty then throw ⟨"a string is missing", text.length⟩
  if !own.all isAllowed then throw ⟨"U+FFFD, U+FFFE, U+FFFF and half a surrogate pair are in no rule", text.length⟩
  return (own, skipSpace db rest)

/-! ## Relations -/

/-- The operator at the beginning of a text, and whether it has a `*`. -/
def operator? (text : List Nat) : Option (Strength × Bool × List Nat) :=
  let starred (s : Strength) (rest : List Nat) : Option (Strength × Bool × List Nat) := match rest with
    | 0x2A :: rest => some (s, true, rest)
    | _ => some (s, false, rest)
  match text with
  | 0x3C :: 0x3C :: 0x3C :: 0x3C :: rest => starred .quaternary rest
  | 0x3C :: 0x3C :: 0x3C :: rest => starred .tertiary rest
  | 0x3C :: 0x3C :: rest => starred .secondary rest
  | 0x3C :: rest => starred .primary rest
  | 0x3D :: rest => starred .identical rest
  | _ => none

/-- `prefix | string / extension`, the first and the last of which can be missing. [Context_Before/table-1; Context_Before/prose-1/1; Context_Before/prose-4; Context_Before/prose-5; Context_Before/prose-6] -/
def relation (strength : Strength) (text : List Nat) : Except RuleError (Rule × List Nat) := do
  let (first, rest) ← string db text
  let (before, own, rest) ← match rest with
    | 0x7C :: rest => do let (own, rest) ← string db rest; pure (first, own, rest)
    | _ => pure ([], first, rest)
  let (extension, rest) ← match rest with
    | 0x2F :: rest => string db rest
    | _ => pure ([], rest)
  return (.relation strength before own extension, rest)

/-- The characters behind an operator with a `*`: strings with a `-` between them, which stands for all characters from the
last one before it to the first one after it. `last` is the character that a `-` can follow; the end of a range is none. [Orderings/prose-11/1 to 5; Orderings/table-4] -/
def starredFrom (left : Nat) : (fuel : Nat) → (last : Option Nat) → (text : List Nat) → Except RuleError (List Nat × List Nat)
  | 0, _, text => .error ⟨"the characters have no end", text.length⟩
  | fuel + 1, last, text => do
    let (own, rest) ← takeString db (text.length + 1) false [] text
    let (first, own) ← match last, own with
      | _, [] => throw ⟨"characters are missing", left⟩
      | none, own => pure ([], own)
      | some low, high :: own =>
        if high < low then throw ⟨"a range has its end before its beginning", left⟩
        pure ((List.range (high - low)).map (low + 1 + ·), own)
    match rest with
    | 0x2D :: rest => match own.getLast? with
      | none => throw ⟨"a range begins where another one ends", rest.length⟩
      | last => let (others, rest) ← starredFrom left fuel last rest; return (first ++ own ++ others, rest)
    | _ => return (first ++ own, rest)

/-! ## What stands in brackets -/

/-- The words up to a bracket, with one space between two of them, and what is left from the bracket on. -/
def words (text : List Nat) : List String × List Nat :=
  let own := text.takeWhile fun c => !(Nat.beq c 0x5B || Nat.beq c 0x5D)
  let parts := (own.map fun c => if db.isPatternWhiteSpace c then 0x20 else c).splitOn 0x20
  ((parts.filter (!·.isEmpty)).map fun word => String.ofList (word.map Char.ofNat), text.drop own.length)

/-- A set of characters: all up to the bracket that closes the first one. `depth` is how many are open. -/
def takeSet : (depth : Nat) → (found text : List Nat) → Except RuleError (List Nat × List Nat)
  | _, _, [] => .error ⟨"a set is not closed", 0⟩
  | depth, found, c :: rest => match c, depth with
    | 0x5B, _ => takeSet (depth + 1) (c :: found) rest
    | 0x5D, 0 | 0x5D, 1 => .ok ((c :: found).reverse, rest)
    | 0x5D, depth + 1 => takeSet depth (c :: found) rest
    | _, _ => takeSet depth (c :: found) rest

/-- The positions with a name (`#Logical_Reset_Positions`). `[first Hani]`, which only `#Interpretation_reordering` names, is the edge in front of the ideographs, as `[last regular]` is. [Interpretation_reordering/prose-4] -/
def position? : List String → Option Anchor
  | ["first", "Hani"] => named "last" .regular
  | [which, "variable"] => named which .variable
  | [which, "regular"] => named which .regular
  | [which, "implicit"] => named which .implicit
  | [which, "trailing"] => named which .trailing
  | [which, "tertiary", "ignorable"] => named which .tertiaryIgnorable
  | [which, "secondary", "ignorable"] => named which .secondaryIgnorable
  | [which, "primary", "ignorable"] => named which .primaryIgnorable
  | _ => none
where
  named (which : String) (position : Position) : Option Anchor := match which with
    | "first" => some (.position false position)
    | "last" => some (.position true position)
    | _ => none

/-- [Placing_Characters_Before_Others/prose-3] -/
def before? : String → Option Strength
  | "1" => some .primary
  | "2" => some .secondary
  | "3" => some .tertiary
  | _ => none

/-- `&`, with what may stand behind it. [Placing_Characters_Before_Others/prose-2; Orderings/prose-6] -/
def reset (text : List Nat) : Except RuleError (Rule × List Nat) := do
  let text := skipSpace db text
  let bracket (text : List Nat) : Option (List String × List Nat) := match text with
    | 0x5B :: inside => match words db inside with
      | (own, 0x5D :: rest) => some (own, skipSpace db rest)
      | _ => none
    | _ => none
  let (before, text) ← match bracket text with
    | some (["before", n], rest) => match before? n with
      | some strength => pure (some strength, rest)
      | none => throw ⟨"`before` needs 1, 2 or 3", text.length⟩
    | _ => pure (none, text)
  match text, bracket text with
  | 0x5B :: _, some (own, rest) => match position? own with
    | some anchor => return (.reset before anchor, rest)
    | none => throw ⟨"no such position", text.length⟩
  | 0x5B :: _, none => throw ⟨"a position is not closed", text.length⟩
  | _, _ => let (own, rest) ← string db text; return (.reset before (.text own), rest)

/-- A setting or a command, behind its bracket. -/
def command (text : List Nat) : Except RuleError (Rule × List Nat) := do
  match words db text with
  | (["import", tag], 0x5D :: rest) => return (.importing tag, rest)
  | ([], _) => throw ⟨"nothing is in the brackets", text.length⟩
  | (own, 0x5D :: rest) => return (.setting own, rest)
  | ([name], 0x5B :: rest) =>
    let (set, rest) ← takeSet 1 [0x5B] rest
    let 0x5D :: rest := skipSpace db rest | throw ⟨"a command is not closed", rest.length⟩
    match name with
    | "suppressContractions" => return (.suppressContractions set, rest)
    | "optimize" => return (.optimize set, rest)
    | _ => throw ⟨"no command with a set has this name", text.length⟩
  | _ => throw ⟨"a setting is not closed", text.length⟩

/-! ## A whole text -/

/-- Whether a character ends a line. -/
def endsLine (c : Nat) : Bool := [0xA, 0xC, 0xD, 0x85, 0x2028, 0x2029].contains c

/-- Where in a text its reader is. -/
inductive Place where
  /-- In no chain, so a relation has nothing that it relates to. -/
  | outside
  /-- Right behind a reset, which needs a relation, and one of the strength that `[before n]` has. -/
  | behindReset (before : Option Strength)
  | inChain

/-- Every rule of a text. Each step takes a character or more, so `fuel` is one more than there are. [Rules/prose-7/1, 2; Rules/prose-8; Orderings/prose-1/1; Orderings/requirement-6/1 to 4; Placing_Characters_Before_Others/prose-4/1, 2; Placing_Characters_Before_Others/prose-5; Placing_Characters_Before_Others/prose-6] -/
def rulesFrom : (fuel : Nat) → Place → (text : List Nat) → Except RuleError (List Rule)
  | 0, _, text => .error ⟨"the text has no end", text.length⟩
  | fuel + 1, place, text => do
    let text := skipSpace db text
    let isWaiting := match place with
      | .behindReset _ => true
      | _ => false
    match text, operator? text with
    -- A comment stands behind a whole reset, a relation, a setting or a command, and at the beginning.
    | 0x23 :: rest, _ => rulesFrom fuel place (rest.dropWhile (!endsLine ·))
    | _, some (strength, isStarred, rest) =>
      match place with
      | .outside => throw ⟨"a relation without a reset", text.length⟩
      | .behindReset (some before) =>
        if before != strength then throw ⟨"the first relation has another strength than `before`", text.length⟩
      | _ => pure ()
      match isStarred with
      | false =>
        let rest := skipSpace db rest
        match strength, rest.head? with
        | .primary, some 0x5B => match words db (rest.drop 1) with
          | (["variable", "top"], 0x5D :: rest) => return .variableTop :: (← rulesFrom fuel .inChain rest)
          | _ => throw ⟨"only the variable top can be set by a relation", rest.length⟩
        | _, _ => let (own, rest) ← relation db strength rest; return own :: (← rulesFrom fuel .inChain rest)
      | true =>
        let (all, rest) ← starredFrom db rest.length (rest.length + 1) none (skipSpace db rest)
        if !all.all isAllowed then throw ⟨"U+FFFD, U+FFFE, U+FFFF and half a surrogate pair are in no rule", text.length⟩
        -- Each has to stand for itself, whatever is beside it.
        if all.any fun c => db.normalize .nfd [c] != [c] || !db.isStarter c then
          throw ⟨"a character of a list decomposes or moves", text.length⟩
        return all.map (.relation strength [] [·] []) ++ (← rulesFrom fuel .inChain rest)
    | _, none =>
      if isWaiting then throw ⟨"a reset without a relation", text.length⟩
      match text with
      | [] => return []
      | 0x26 :: rest =>
        let (own, rest) ← reset db rest
        let before := match own with
          | .reset before _ => before
          | _ => none
        return own :: (← rulesFrom fuel (.behindReset before) rest)
      | 0x5B :: rest => let (own, rest) ← command db rest; return own :: (← rulesFrom fuel .outside rest)
      | _ => throw ⟨"no rule begins like this", text.length⟩

/-- The rules of a text as the locale data has it. -/
def read (text : String) : Except RuleError (List Rule) := do
  let points ← unescape (text.toList.map Char.toNat)
  rulesFrom db (points.length + 1) .outside points

end Rules

end Unicode.Collation
