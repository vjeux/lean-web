import Unicode.Gen.Editions

/-!
# The embedding levels of a text (UAX #9 §3.1 to §3.3.2)

A text in which some characters go to the left has a level for each character: even where the text goes to the right, odd where it goes to the left. Here are the paragraphs of a text, the level of each, and the levels that the
formatting characters give (P1 to X8). What the characters themselves say of the levels is in `Unicode.Bidi.Resolve`, and the order on a line in `Unicode.Bidi.Display`.

A step is asked of types alone, `BidiClass`, so that somebody else can say of which type a character is: markup, a style sheet, or a test.
-/

namespace Unicode.Bidi

/-! ## Directions and kinds of types -/

/-- A direction: to the right, `L`, or to the left, `R`. -/
inductive Direction where
  | left
  | right
deriving Repr, DecidableEq, Inhabited

/-- The type of a direction. -/
def Direction.type : Direction → BidiClass
  | .left => .L
  | .right => .R

/-- The deepest level that formatting characters can give, `max_depth`. [UAX #9: 3.1.1/prose-2/1, 3; explains: 3.1.1/prose-2/2] -/
def maxDepth : Nat := 125

/-- The embedding direction of a level: L of an even one and R of an odd one. [UAX #9: 3.1.1/prose-5/1 to 3; 3.3.5/prose-15/1, 2] -/
def directionOf (level : Nat) : Direction := if level % 2 = 0 then .left else .right

/-- The level of a paragraph that somebody wants to go in a direction. [UAX #9: 3.1.1/prose-7/1, 2; 3.1.1/prose-8/1, 2] -/
def Direction.level : Direction → Nat
  | .left => 0
  | .right => 1

/-- BD8. [UAX #9: 3.1.2/prose-1/1, 2] -/
def isIsolateInitiator (type : BidiClass) : Bool := type == .LRI || type == .RLI || type == .FSI

/-- BD10. [UAX #9: 3.1.2/prose-11/1, 2] -/
def isEmbeddingInitiator (type : BidiClass) : Bool := type == .LRE || type == .RLE || type == .LRO || type == .RLO

/-- What X9 removes: every formatting character but those of isolates, and BN. [UAX #9: 3.3.3/prose-2/1, 2] -/
def isRemoved (type : BidiClass) : Bool := isEmbeddingInitiator type || type == .PDF || type == .BN

/-- The strong types. -/
def isStrong (type : BidiClass) : Bool := type == .L || type == .R || type == .AL

/-! ## What an initiator matches (BD9, BD11) -/

/-- How many characters behind an isolate initiator its matching PDI stands, if it has one. `count` is how many isolates are open, 1 at first, and `read` how many characters are between the two so far.
[UAX #9: 3.1.2/prose-3/1, 2; 3.1.2/prose-4; 3.1.2/prose-5; 3.1.2/prose-6; 3.1.2/prose-7/1, 2; 3.1.2/prose-8; explains: 3.1.2/prose-9] -/
def matchingPdi? : (count read : Nat) → (behind : List BidiClass) → Option Nat
  | _, _, [] => none
  | count, read, type :: behind =>
    if isIsolateInitiator type then matchingPdi? (count + 1) (read + 1) behind
    else if type == .PDI then if count = 1 then some read else matchingPdi? (count - 1) (read + 1) behind
    else matchingPdi? count (read + 1) behind

/-- How many characters behind an embedding initiator its matching PDF stands, if it has one. Nothing in an isolate counts, and the isolate that the initiator stands in ends the search with its PDI. `count` is how many embeddings are open, 1
at first, `isolates` how many isolates behind the initiator are, and `read` how many characters are between the two so far.
[UAX #9: 3.1.2/prose-14/1, 2; 3.1.2/prose-15; 3.1.2/prose-16; 3.1.2/prose-17; 3.1.2/prose-18; 3.1.2/prose-19; 3.1.2/prose-20/1, 2; explains: 3.1.2/prose-21] -/
def matchingPdf? : (count isolates read : Nat) → (behind : List BidiClass) → Option Nat
  | _, _, _, [] => none
  | count, isolates, read, type :: behind =>
    if isIsolateInitiator type then matchingPdf? count (isolates + 1) (read + 1) behind
    else if type == .PDI then if isolates = 0 then none else matchingPdf? count (isolates - 1) (read + 1) behind
    else if 0 < isolates then matchingPdf? count isolates (read + 1) behind
    else if isEmbeddingInitiator type then matchingPdf? (count + 1) isolates (read + 1) behind
    else if type == .PDF then if count = 1 then some read else matchingPdf? (count - 1) isolates (read + 1) behind
    else matchingPdf? count isolates (read + 1) behind

/-- For each character of a paragraph the place of the one that it matches, if it is an initiator and has one. `place` is that of the first one. [UAX #9: 3.1.2/prose-3/1, 2; 3.1.2/prose-14/1, 2] -/
def matchesFrom : (place : Nat) → (types : List BidiClass) → List (Option Nat)
  | _, [] => []
  | place, type :: types =>
    let own := if isIsolateInitiator type then matchingPdi? 1 0 types else if isEmbeddingInitiator type then matchingPdf? 1 0 0 types else none
    own.map (· + place + 1) :: matchesFrom (place + 1) types

/-! ## The level of a paragraph (P2, P3) -/

/-- The first strong character of a paragraph that is in no isolate. `isolates` is how many are open: what is behind the last one without a PDI is no part of it.
[UAX #9: 3.3.1/prose-2/1, 2; 3.3.1/prose-6/1, 2; 3.3.1/prose-7] -/
def firstStrong? : (isolates : Nat) → (types : List BidiClass) → Option BidiClass
  | _, [] => none
  | isolates, type :: types =>
    if isIsolateInitiator type then firstStrong? (isolates + 1) types
    else if type == .PDI then firstStrong? (isolates - 1) types
    else if isolates = 0 && isStrong type then some type else firstStrong? isolates types

/-- The level of a paragraph by its first strong character, and where there is none, a default, which is that of a text to the right unless a higher-level protocol has another one.
[UAX #9: 3.3.1/prose-8/1, 2; 4.3/requirement-2] -/
def paragraphLevel (types : List BidiClass) (default : Nat := 0) : Nat := match firstStrong? 0 types with
  | some .L => 0
  | some _ => 1
  | none => default

/-! ## Explicit levels (X1 to X8) -/

/-- An entry of the directional status stack: a level, whose types are reset to if an override is on, and whether an isolate initiator began it.
[UAX #9: 3.1.1/prose-10/1, 2, 4; 3.1.1/table-1; 3.1.2/prose-25/1, 2; 3.3.2/prose-4; 3.3.2/prose-5; 3.3.2/prose-6; explains: 3.1.1/prose-10/3] -/
structure Status where
  level : Nat
  override : Option Direction := none
  isIsolate : Bool := false
deriving Repr, DecidableEq

/-- What the pass over a paragraph knows: the stack, its last entry first, and how many initiators are open that didn't get an entry, or got one. [UAX #9: 3.3.2/prose-2/1, 2; 3.3.2/prose-3; 3.3.2/prose-7/1, 2;
explains: 3.3.2/prose-7/3, 4] -/
structure State where
  /-- The last entry; the paragraph's own one is never taken off. -/
  last : Status
  /-- The entries below the last one. -/
  below : List Status := []
  /-- Of isolates beyond the depth limit. [UAX #9: 3.3.2/requirement-2/1, 2; explains: 3.3.2/requirement-2/3 to 5] -/
  overflowIsolates : Nat := 0
  /-- Of embeddings beyond the depth limit that are in no such isolate. [UAX #9: 3.3.2/requirement-3/1, 2, 5; explains: 3.3.2/requirement-3/3, 4, 6, 7, 8] -/
  overflowEmbeddings : Nat := 0
  /-- Of isolates on the stack. -/
  validIsolates : Nat := 0
deriving Repr, DecidableEq

/-- X1, at the start of a paragraph. [UAX #9: 3.3.2/prose-10/1, 2; 3.3.2/prose-11; 3.3.2/prose-12; 3.3.2/prose-13; 3.3.2/prose-14; 3.3.2/prose-15; 3.3.2/requirement-1/3; explains: 3.3.2/requirement-1/1, 2, 4, 5, 6, 7, 8] -/
def State.start (level : Nat) : State := { last := { level } }

/-- The least level of a direction that is greater than another one. [UAX #9: heading-30/prose-2; heading-30/prose-7; heading-31/prose-3; heading-31/prose-7; heading-32/prose-4; heading-32/prose-10] -/
def levelAbove (level : Nat) (direction : Direction) : Nat := if directionOf (level + 1) = direction then level + 1 else level + 2

/-- An entry on top of the stack. -/
def State.push (s : State) (entry : Status) : State := { s with last := entry, below := s.last :: s.below }

/-- The stack without its last entry. -/
def State.pop (s : State) : State := match s.below with
  | last :: below => { s with last, below }
  | [] => s

/-- Whether a new level would be valid: it is no deeper than the limit, and nothing is open beyond it. [UAX #9: 3.3.2/prose-16/1, 2; explains: 3.3.2/prose-16/3] -/
def State.allows (s : State) (level : Nat) : Bool := level ≤ maxDepth && s.overflowIsolates = 0 && s.overflowEmbeddings = 0

/-- X2 to X5: an embedding or an override. [UAX #9: heading-30/prose-1/1, 2; heading-30/prose-3/1, 2; heading-30/prose-4/1 to 3; heading-30/prose-6/1, 2; heading-30/prose-8/1, 2; heading-30/prose-9/1 to 3; heading-31/prose-2/1, 2;
heading-31/prose-4/1, 2; heading-31/prose-5/1 to 3; heading-31/prose-6/1, 2; heading-31/prose-8/1, 2; heading-31/prose-9/1 to 3] -/
def State.embed (s : State) (direction : Direction) (override : Option Direction) : State :=
  let level := levelAbove s.last.level direction
  if s.allows level then s.push { level, override }
  else if s.overflowIsolates = 0 then { s with overflowEmbeddings := s.overflowEmbeddings + 1 } else s

/-- X5a and X5b: what an isolate does to the stack. [UAX #9: heading-32/prose-5/1, 2; heading-32/prose-6/1, 2; heading-32/prose-11/1, 2; heading-32/prose-12/1, 2] -/
def State.isolate (s : State) (direction : Direction) : State :=
  let level := levelAbove s.last.level direction
  if s.allows level then { s.push { level, isIsolate := true } with validIsolates := s.validIsolates + 1 } else { s with overflowIsolates := s.overflowIsolates + 1 }

/-- The stack without the entries of embeddings that an isolate had opened and not closed. [UAX #9: heading-34/requirement-1/1; explains: heading-34/requirement-1/2 to 4] -/
def dropEmbeddings : (last : Status) → (below : List Status) → Status × List Status
  | last, [] => (last, [])
  | last, next :: below => if last.isIsolate then (last, next :: below) else dropEmbeddings next below

/-- X6a: what a PDI does to the stack. [UAX #9: heading-34/prose-3/1, 2; heading-34/prose-4/1, 2; heading-34/prose-5/1, 2; heading-34/prose-6/1; heading-34/prose-7/1; explains: heading-34/prose-6/2; heading-34/prose-7/2, 3] -/
def State.popIsolate (s : State) : State :=
  if 0 < s.overflowIsolates then { s with overflowIsolates := s.overflowIsolates - 1 }
  else if s.validIsolates = 0 then s
  else
    let (last, below) := dropEmbeddings s.last s.below
    { State.pop { s with last, below } with overflowEmbeddings := 0, validIsolates := s.validIsolates - 1 }

/-- X7: what a PDF does to the stack. [UAX #9: heading-35/prose-3/1; heading-35/prose-4/1; heading-35/prose-5/1; heading-35/prose-6/1; explains: heading-35/prose-3/2, 3; heading-35/prose-4/2; heading-35/prose-5/2, 3;
heading-35/prose-6/2] -/
def State.popEmbedding (s : State) : State :=
  if 0 < s.overflowIsolates then s
  else if 0 < s.overflowEmbeddings then { s with overflowEmbeddings := s.overflowEmbeddings - 1 }
  else if s.last.isIsolate then s else s.pop

/-- X5c: an FSI is an RLI if the characters up to its matching PDI, or all others behind one without, would be a paragraph that goes to the left, and an LRI otherwise. Beyond the depth limit both do the same (`isolate_of_overflow`), and
nothing is looked for. [UAX #9: heading-32/prose-13/1 to 4] -/
def directionOfFsi (s : State) (behind : List BidiClass) : Direction :=
  if 0 < s.overflowIsolates || 0 < s.overflowEmbeddings then .left
  else if paragraphLevel (behind.take ((matchingPdi? 1 0 behind).getD behind.length)) = 1 then .right else .left

/-- A character with its level and the type that is left of it, by an override. [UAX #9: heading-33/prose-3; heading-32/prose-3; heading-32/prose-9; heading-34/prose-10] -/
def Status.give (entry : Status) (type : BidiClass) : Nat × BidiClass := (entry.level, match entry.override with
  | some direction => direction.type
  | none => type)

/-- X2 to X8 for each character of a paragraph: its level and its type, and nothing for one that X9 removes. An isolate initiator and its PDI have the level of what is around them. `level` is that of the paragraph, which its separator
gets. `done` has those that are through, the last one first. [UAX #9: 3.3.2/prose-16/1, 2; heading-32/prose-1/1, 2; heading-32/prose-2; heading-32/prose-7/1, 2; heading-32/prose-8; heading-32/prose-13/1 to 4; heading-33/prose-1/1, 2;
heading-33/prose-2; heading-34/prose-2/1, 2; heading-34/prose-8; heading-34/prose-9; heading-34/prose-11; heading-35/prose-2/1, 2; heading-36/prose-1/1, 2; heading-36/prose-2/1 to 3; 3.3.3/prose-2/1, 2; explains: 3.3.2/prose-16/3] -/
def explicitLevels (level : Nat) : (done : List (Option (Nat × BidiClass))) → (s : State) → (types : List BidiClass) → List (Option (Nat × BidiClass))
  | done, _, [] => done.reverse
  | done, s, type :: types => match type with
    | .RLE => explicitLevels level (none :: done) (s.embed .right none) types
    | .LRE => explicitLevels level (none :: done) (s.embed .left none) types
    | .RLO => explicitLevels level (none :: done) (s.embed .right (some .right)) types
    | .LRO => explicitLevels level (none :: done) (s.embed .left (some .left)) types
    | .PDF => explicitLevels level (none :: done) s.popEmbedding types
    | .BN => explicitLevels level (none :: done) s types
    | .RLI => explicitLevels level (some (s.last.give type) :: done) (s.isolate .right) types
    | .LRI => explicitLevels level (some (s.last.give type) :: done) (s.isolate .left) types
    | .FSI => explicitLevels level (some (s.last.give type) :: done) (s.isolate (directionOfFsi s types)) types
    | .PDI => let s := s.popIsolate; explicitLevels level (some (s.last.give type) :: done) s types
    | .B => explicitLevels level (some (level, type) :: done) (.start level) types
    | _ => explicitLevels level (some (s.last.give type) :: done) s types

/-! ## Paragraphs (P1) -/

/-- The paragraphs of a text, each with what ends it, which `isEnd` says of a character and the one behind it. `done` has the characters of the one that is being read, the last one first. [UAX #9: 3.3.1/prose-1/1 to 4;
3/requirement-1/1, 2; explains: 3/requirement-1/3] -/
def paragraphsFrom {α : Type} (isEnd : α → Option α → Bool) : (through : List (List α)) → (done : List α) → (text : List α) → List (List α)
  | through, [], [] => through.reverse
  | through, done, [] => (done.reverse :: through).reverse
  | through, done, c :: text => if isEnd c text.head? then paragraphsFrom isEnd ((c :: done).reverse :: through) [] text else paragraphsFrom isEnd through (c :: done) text

/-- Whether a paragraph ends behind a character: it is of the type B, and no CR with a LF behind it. [UAX #9: 3/requirement-1/1, 2; explains: 3/requirement-1/3] -/
def endsParagraph (c : Nat × BidiClass) (next : Option (Nat × BidiClass)) : Bool := c.2 == .B && !(c.1 == 0xD && next.any (·.1 == 0xA))

end Unicode.Bidi
