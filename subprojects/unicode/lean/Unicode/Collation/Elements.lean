import Unicode.Normalization.Forms

/-!
# Collation elements of a text

Unicode's collation algorithm, UTS #10, steps 1 and 2 (§7.1, §7.2): a text is normalized and divided into the strings that a
table has elements for. A table is an argument, so that the default one and any that is made from it for a language are used
in the same way. What differs between the versions of the standard is a part of the table.

The definitions say in this project's words what the ones with these numbers ask for.
-/

namespace Unicode.Collation

open Database

/-- A collation element table (UTS10-D23) for a version of the Character Database. -/
structure ElementTable where
  db : Database
  /-- The elements of a string that the table lists (UTS10-D24): of one character, or of several, a contraction
  (UTS10-D22). -/
  find? : List Nat → Option (List CollationElement)
  /-- How many characters the longest contraction has. -/
  longest : Nat
  /-- The elements of a character that it does not list (UTS10-D25). -/
  implicit : Nat → List CollationElement
  /-- The primary weight of U+FFFE where it parts a text into segments that are compared one after the other: since 18.0.0
  (§10.1.5). -/
  separator : Option Nat := none

namespace ElementTable

variable (t : ElementTable)

/-! ## Finding the strings (S2.1) -/

/-- The longest string of `length` characters or fewer at the beginning of a text that the table lists, with its elements. -/
def longestMatch (text : List Nat) : (length : Nat) → Option (List Nat × List CollationElement)
  | 0 => none
  | length + 1 =>
    let own := text.take (length + 1)
    -- A shorter text has been looked for already.
    match if own.length = length + 1 then t.find? own else none with
    | some elements => some (own, elements)
    | none => longestMatch text length

/-- Whether a character is an unblocked non-starter behind some others (UTS10-D33 to UTS10-D35): no starter, and none of those
between has its combining class or a higher one, or is a starter. -/
def isUnblocked (between : List Nat) (c : Nat) : Bool := !t.db.isStarter c && !t.db.isBlocked between c

/-- S2.1.1 to S2.1.3: what a match becomes by the non-starters after it. Each one that is not blocked and makes a longer
string of the table goes to the match, and the others stay in the text. Here are the elements at last, and what is left of the
text. `passed` has the ones that stay, the last one first. -/
def extended (own : List Nat) (elements : List CollationElement) : (passed rest : List Nat) → List CollationElement × List Nat
  | passed, [] => (elements, passed.reverse)
  | passed, c :: rest => match t.db.isStarter c with
    | true => (elements, passed.reverse ++ c :: rest)
    | false => match if t.isUnblocked passed c then t.find? (own ++ [c]) else none with
      | some elements => extended (own ++ [c]) elements passed rest
      | none => extended own elements (c :: passed) rest

/-! ## The array of elements (S2.2 to S2.5) -/

/-- The elements of the string at the beginning of a text, and what is left. -/
def next (c : Nat) (rest : List Nat) : List CollationElement × List Nat := match t.longestMatch (c :: rest) t.longest with
  | some (own, elements) => t.extended own elements [] ((c :: rest).drop own.length)
  -- S2.2: a character without a match has derived elements.
  | none => (t.implicit c, rest)

/-- The elements of a text that is normalized. Every step takes a character or more, so `fuel` is as many as there are. -/
def elementsFrom : (fuel : Nat) → (text : List Nat) → List CollationElement
  | 0, _ => []
  | _, [] => []
  | fuel + 1, c :: rest => let (elements, rest) := t.next c rest; elements ++ elementsFrom fuel rest

/-- The collation element array of a text (steps 1 and 2), as the table has it. -/
def elements (text : List Nat) : List CollationElement :=
  let normalized := t.db.normalize .nfd text
  t.elementsFrom normalized.length normalized

end ElementTable

/-! ## Derived elements (§10.1.3) -/

/-- The two elements with the weights that are made from a base and from what a character is above an offset. No weight of the
second one but the first counts. -/
def derived (base offset c : Nat) : List CollationElement :=
  [{ isVariable := false, primary := base, secondary := 0x20, tertiary := 2 },
    { isVariable := false, primary := Nat.lor (c - offset) 0x8000, secondary := 0, tertiary := 0 }]

/-- Table 16. The scripts whose characters are derived from their code points are a part of the data of a version, by ranges
with a base for each; the offset is where the first range with that base begins. A Han ideograph has one of two bases, by its
block, and any other character the last one. [UTS #10: 12.1/data-1] -/
def implicitElements (db : Database) (c : Nat) : List CollationElement :=
  let ofScript := db.implicitWeights.find? fun (first, last, _) => Nat.ble first c && Nat.ble c last
  match ofScript, db.generalCategory c with
  | none, _ | _, .Cn =>
    let base := match db.isUnifiedIdeograph c, db.block c with
      | true, .CJK_Unified_Ideographs | true, .CJK_Compatibility_Ideographs => 0xFB40
      | true, _ => 0xFB80
      | false, _ => 0xFBC0
    derived (base + c / 0x8000) (c / 0x8000 * 0x8000) c
  | some (_, _, base), _ =>
    let offset := ((db.implicitWeights.find? fun (_, _, own) => Nat.beq own base).map (·.1)).getD 0
    derived base offset c

/-- The Default Unicode Collation Element Table (§6) of a version. [UTS #10: 12.1/data-1] -/
def ofDatabase (db : Database) : ElementTable where
  db
  find? := db.collationEntry?
  longest := 3
  implicit := implicitElements db
  -- Only a version that lists U+FFFE has a weight that is reserved for it.
  separator := match db.collationEntry? [0xFFFE] with
    | some [e] => some e.primary
    | _ => none

end Unicode.Collation
