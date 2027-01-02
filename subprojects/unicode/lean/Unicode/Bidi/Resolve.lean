import Unicode.Bidi.Levels
import Unicode.Normalization.Forms

/-!
# The levels that characters have by themselves (UAX #9 §3.1.2, §3.1.3, §3.3.3 to §3.3.6)

What X9 leaves of a paragraph is divided into isolating run sequences (X10). In each of them the types of numbers, marks and separators are resolved from their neighbors (W1 to W7), then brackets (N0) and what else is neutral (N1, N2),
and in the end each character gets its level by its type (I1, I2).

Each rule is one pass over the types of a sequence, `scan`, which goes from one end to the other with what it has seen so far.
-/

namespace Unicode.Bidi

/-- A pass over a list: each element is changed by what was seen in front of it. `done` has what is through, the last one first. -/
def scanFrom {σ α β : Type} (step : σ → α → β × σ) : (done : List β) → (seen : σ) → (list : List α) → List β
  | done, _, [] => done.reverse
  | done, seen, a :: list => let (b, seen) := step seen a; scanFrom step (b :: done) seen list

/-- A pass over a list from its start. -/
def scan {σ α β : Type} (step : σ → α → β × σ) (seen : σ) (list : List α) : List β := scanFrom step [] seen list

/-- A pass over a list from its end. -/
def scanBack {σ α β : Type} (step : σ → α → β × σ) (seen : σ) (list : List α) : List β := (scan step seen list.reverse).reverse

/-! ## Level runs and isolating run sequences (BD7, BD13, X10) -/

/-- A character that X9 leaves: where it stands in its paragraph, its own type, the type that is left of it by an override, and its level. -/
structure Item where
  place : Nat
  point : Nat
  original : BidiClass
  type : BidiClass
  level : Nat
deriving Repr, DecidableEq

/-- A level run: characters beside each other with the same level, as many as there are. `before` and `after` are the levels of the characters around it, or that of the paragraph at its ends. [UAX #9: 3.1.1/prose-12/1 to 3] -/
structure Run where
  first : Item
  /-- The others, the last one first. -/
  others : List Item
  before : Nat
  after : Nat
deriving Repr, DecidableEq

/-- The characters of a run, the last one first. -/
def Run.reversed (run : Run) : List Item := run.others ++ [run.first]

/-- The last character of a run. -/
def Run.last (run : Run) : Item := run.others.headD run.first

/-- The level runs of a paragraph behind one that is being read: `first` and `others` are of that one. [UAX #9: 3.1.1/prose-12/1 to 3] -/
def runsFrom (paragraph : Nat) : (done : List Run) → (before : Nat) → (first : Item) → (others : List Item) → (items : List Item) → List Run
  | done, before, first, others, [] => (⟨first, others, before, paragraph⟩ :: done).reverse
  | done, before, first, others, item :: items =>
    if item.level = first.level then runsFrom paragraph done before first (item :: others) items
    else runsFrom paragraph (⟨first, others, before, item.level⟩ :: done) first.level item [] items

/-- The level runs of a paragraph. -/
def levelRuns (paragraph : Nat) : (items : List Item) → List Run
  | [] => []
  | item :: items => runsFrom paragraph [] paragraph item [] items

/-- The isolating run sequences of some level runs, each with its runs, the last one first. A run that begins with a PDI goes on with the sequence that ends with its isolate initiator, which is the last one that waits for a PDI; and a
sequence that ends with an initiator waits. In the end those that still wait have no PDI.
[UAX #9: 3.1.2/requirement-1/1 to 3; 3.1.2/prose-26; 3.1.2/prose-27; 3.1.2/prose-28; 3.1.2/prose-29; 3.1.2/prose-30; 3.1.2/prose-32; 3.1.2/prose-33; 3.1.2/requirement-2/1, 2; 3.1.2/requirement-3/1, 2; 3.3.3/prose-6] -/
def sequencesFrom : (done waiting : List (List Run)) → (runs : List Run) → List (List Run)
  | done, waiting, [] => done.reverse ++ waiting
  | done, waiting, run :: runs =>
    let (own, waiting) := match run.first.original == .PDI, waiting with
      | true, last :: waiting => (run :: last, waiting)
      | _, waiting => ([run], waiting)
    if isIsolateInitiator run.last.original then sequencesFrom done (own :: waiting) runs else sequencesFrom (own :: done) waiting runs

/-- An isolating run sequence: its characters from the first to the last, their level, and the directions at its start and its end, sos and eos. [UAX #9: 3.1.4/table-1; 3.1.2/requirement-3/1, 2] -/
structure Sequence where
  items : List Item
  level : Nat
  start : Direction
  stop : Direction
deriving Repr, DecidableEq

/-- The direction of the higher one of two levels, which is that of the boundary between them. [UAX #9: 3.3.3/prose-7/1, 2; 3.3.3/prose-10] -/
def directionBetween (a b : Nat) : Direction := directionOf (max a b)

/-- A sequence from its runs, the last one first: at its start the level in front of it counts, and at its end the one behind it, or that of the paragraph behind an isolate initiator without a PDI.
[UAX #9: 3.3.3/prose-7/1, 2; 3.3.3/prose-8; 3.3.3/prose-9; 3.3.3/prose-11/1 to 3; 3.3.3/requirement-3] -/
def sequenceOf (paragraph : Nat) : (runs : List Run) → Option Sequence
  | [] => none
  | last :: runs =>
    let first := runs.getLast?.getD last
    let level := last.first.level
    let after := if isIsolateInitiator last.last.original then paragraph else last.after
    some {
      items := (last :: runs).foldl (fun items run => run.reversed.foldl (fun items item => item :: items) items) []
      level
      start := directionBetween level first.before
      stop := directionBetween level after }

/-- The isolating run sequences of a paragraph, those that end first in front. The rules are for each by itself, so that no order matters. [UAX #9: 3.3.3/prose-5/1, 2; 3.3.3/prose-6; 3.3.3/prose-11/1 to 3] -/
def sequences (paragraph : Nat) (items : List Item) : List Sequence := (sequencesFrom [] [] (levelRuns paragraph items)).filterMap (sequenceOf paragraph)

/-! ## Weak types (W1 to W7) -/

/-- W1: a mark gets the type of the character in front of it, or ON behind an isolate initiator or a PDI, and sos at the start. [UAX #9: 3.3.4/requirement-1/1, 2; 3.3.4/requirement-2/1 to 3; explains: 3.3.4/requirement-2/4] -/
def w1 (start : Direction) : List BidiClass → List BidiClass := scan (fun before type =>
  let own := if type == .NSM then (if isIsolateInitiator before || before == .PDI then .ON else before) else type
  (own, own)) start.type

/-- W2: a European number behind AL is an Arabic one, whatever weak or neutral types are between them. [UAX #9: 3.3.4/prose-3/1 to 3; 3.3.4/data-2] -/
def w2 (start : Direction) : List BidiClass → List BidiClass := scan (fun strong type =>
  (if type == .EN && strong == .AL then .AN else type, if isStrong type then type else strong)) start.type

/-- W3. [UAX #9: 3.3.4/prose-4/1, 2] -/
def w3 : List BidiClass → List BidiClass := List.map fun type => if type == .AL then .R else type

/-- W4: one separator with a number on both sides is part of them, if both have one type: a common one of either type, and a European one of European numbers. [UAX #9: 3.3.4/prose-5/1 to 3; 3.3.4/data-3] -/
def w4 (types : List BidiClass) : List BidiClass := scan (fun before (type, next) =>
  let own := if type == .ES && before == .EN && next == .EN then .EN else if type == .CS && before == next && (before == .EN || before == .AN) then before else type
  (own, own)) .ON (types.zip (types.drop 1 ++ [.ON]))

/-- W5: terminators beside a European number are part of it, on both sides and as many as there are. [UAX #9: 3.3.4/prose-6/1, 2; 3.3.4/data-4] -/
def w5 (types : List BidiClass) : List BidiClass :=
  let step (before type : BidiClass) : BidiClass × BidiClass := let own := if type == .ET && before == .EN then .EN else type; (own, own)
  scan step .ON (scanBack step .ON types)

/-- W6: what is left of separators and terminators is neutral. [UAX #9: 3.3.4/prose-7/1, 2; 3.3.4/data-5] -/
def w6 : List BidiClass → List BidiClass := List.map fun type => if type == .ES || type == .ET || type == .CS then .ON else type

/-- W7: a European number behind L is like a letter. [UAX #9: 3.3.4/prose-8/1 to 3; 3.3.4/data-6] -/
def w7 (start : Direction) : List BidiClass → List BidiClass := scan (fun strong type =>
  (if type == .EN && strong == .L then .L else type, if isStrong type then type else strong)) start.type

/-- W1 to W7, one behind the other, each for the whole sequence. `digits` is what a higher-level protocol makes of every number in the place of W2. [UAX #9: 3.3.3/prose-11/1 to 3; 3.3.4/requirement-1/1, 2; 4.3/prose-3/1, 2;
4.3/requirement-4/1; explains: 4.3/requirement-4/2] -/
def resolveWeak (start : Direction) (digits : Option BidiClass) (types : List BidiClass) : List BidiClass :=
  let numbers := match digits with
    | some own => List.map fun (type : BidiClass) => if type == BidiClass.EN || type == BidiClass.AN then own else type
    | none => w2 start
  w7 start (w6 (w5 (w4 (w3 (numbers (w1 start types))))))

/-! ## Brackets (BD14 to BD16, N0) -/

/-- What a bracket of a pair is, by its character and its type now: whether it opens, and the closing one as its canonical decomposition has it, so that U+232A and U+3009 are the same. [UAX #9: 3.1.3/prose-2/1, 2; 3.1.3/prose-3/1, 2;
3.1.3/prose-4/1 to 3; 3.1.3/1] -/
def bracket? (db : Database) (point : Nat) (type : BidiClass) : Option (Bool × List Nat) :=
  if type != .ON then none else match db.bidiPairedBracketType point with
    | .Open => (db.bidiPairedBracket point).map fun closing => (true, closing.flatMap (db.decompose false))
    | .Close => some (false, db.decompose false point)
    | .None => none

/-- So many brackets can be open. [UAX #9: 3.1.3/prose-5/1, 2] -/
def bracketDepth : Nat := 63

/-- BD16: the pairs of brackets in a sequence, by the places of both, in the order of their closing ones. `stack` has the ones that are open, the last one first, each with the closing one that it waits for. A closing one that none waits
for is passed over, and one that waits below others closes these with it, without a pair. Where no room is left, there are no pairs at all.
[UAX #9: 3.1.3/prose-4/1 to 3; 3.1.3/prose-5/1, 2; 3.1.3/prose-6/1, 2; 3.1.3/prose-7; 3.1.3/prose-8; 3.1.3/prose-9; 3.1.3/prose-10; 3.1.3/1] -/
def pairsFrom : (done : List (Nat × Nat)) → (stack : List (List Nat × Nat)) → (place : Nat) → (brackets : List (Option (Bool × List Nat))) → List (Nat × Nat)
  | done, _, _, [] => done
  | done, stack, place, bracket :: brackets => match bracket with
    | none => pairsFrom done stack (place + 1) brackets
    | some (true, closing) => if stack.length < bracketDepth then pairsFrom done ((closing, place) :: stack) (place + 1) brackets else []
    | some (false, closing) => match stack.dropWhile (·.1 != closing) with
      | (_, opening) :: stack => pairsFrom ((opening, place) :: done) stack (place + 1) brackets
      | [] => pairsFrom done stack (place + 1) brackets

/-- The pairs in the order of their opening brackets: each place has that of its closing one, and no closing one is at the first place. [UAX #9: 3.1.3/prose-11] -/
def bracketPairs (brackets : List (Option (Bool × List Nat))) : List (Nat × Nat) :=
  let closings := (pairsFrom [] [] 0 brackets).foldl (fun closings (opening, closing) => closings.setIfInBounds opening closing) (Array.replicate brackets.length 0)
  closings.toList.zipIdx.filterMap fun (closing, opening) => if closing = 0 then none else some (opening, closing)

/-- The direction that a type has for what is neutral beside it: numbers are like R. What has none is NI: it is neutral, or formats an isolate. [UAX #9: 3.1.4/table-1; 3.3.5/prose-2/1 to 3; 3.3.5/prose-13/1 to 4; 3.3.5/1] -/
def strongOf : BidiClass → Option Direction
  | .L => some .left
  | .R | .AL | .EN | .AN => some .right
  | _ => none

/-- The direction of the nearest strong type in front of a place, if there is one. -/
def strongBefore? (types : Array BidiClass) : (place : Nat) → Option Direction
  | 0 => none
  | place + 1 => match strongOf (types.getD place .ON) with
    | some direction => some direction
    | none => strongBefore? types place

/-- N0 for one pair of brackets: a strong type of the embedding direction inside gives both that direction. If there are only strong types of the other direction inside, both get the direction of the context in front of them, for it is
that other one or the embedding direction. And with no strong type inside they stay neutral. [UAX #9: 3.3.5/prose-2/1 to 3; 3.3.5/prose-5; 3.3.5/1] -/
def resolvePair (start embedding : Direction) (types : Array BidiClass) (pair : Nat × Nat) : Array BidiClass :=
  let inside := (types.extract (pair.1 + 1) pair.2).toList.filterMap strongOf
  let give (direction : Direction) : Array BidiClass := (types.setIfInBounds pair.1 direction.type).setIfInBounds pair.2 direction.type
  if inside.isEmpty then types
  else if inside.contains embedding then give embedding
  else give ((strongBefore? types pair.1).getD start)

/-- The marks behind a bracket that N0 changed get its type, too. Each character has its type in front of W1, in front of N0, and behind it. [UAX #9: 3.3.5/requirement-2] -/
def marksBehindBrackets : List (BidiClass × BidiClass × BidiClass) → List BidiClass := scan (fun changed (original, before, now) =>
  if before != now then (now, some now) else match original == .NSM, changed with
    | true, some type => (type, changed)
    | _, _ => (now, none)) none

/-- N0 for a sequence, one pair behind the other. `originals` are the types in front of W1. [UAX #9: 3.3.5/prose-2/1 to 3; 3.3.5/prose-3; 3.3.5/prose-4; 3.3.5/prose-5; 3.3.5/requirement-2] -/
def n0 (db : Database) (start embedding : Direction) (points : List Nat) (originals types : List BidiClass) : List BidiClass :=
  match bracketPairs ((points.zip types).map fun (point, type) => bracket? db point type) with
  | [] => types
  | pairs => marksBehindBrackets (originals.zip (types.zip (pairs.foldl (resolvePair start embedding) types.toArray).toList))

/-! ## Neutral types (N1, N2) and levels (I1, I2) -/


/-- N1 and N2: neutrals between two strong types of one direction get that, and others the embedding direction; at the ends of a sequence sos and eos count. The direction behind each place is found first, from the end.
[UAX #9: 3.3.5/prose-13/1 to 4; 3.3.5/data-1; 3.3.5/prose-14/1, 2; 3.3.5/data-2; 3.3.5/prose-15/1, 2; 3.3.5/data-3] -/
def n1n2 (start stop embedding : Direction) (types : List BidiClass) : List BidiClass :=
  let behind := scanBack (fun next type => let next := (strongOf type).getD next; (next, next)) stop types
  scan (fun before (type, next) => match strongOf type with
    | some direction => (type, direction)
    | none => ((if before = next then before else embedding).type, before)) start (types.zip behind)

/-- I1 and I2: what goes against the direction of its level goes one level up, and a number in a text to the right two. [UAX #9: 3.3.6/requirement-1/2, 3; 3.3.6/prose-1/1, 2; 3.3.6/prose-2/1, 2; 3.3.6/table-1;
explains: 3.3.6/requirement-1/1, 4, 5] -/
def implicitLevel (level : Nat) (type : BidiClass) : Nat := match directionOf level, type with
  | .left, .R => level + 1
  | .left, .AN | .left, .EN => level + 2
  | .right, .L | .right, .AN | .right, .EN => level + 1
  | _, _ => level

/-- The types of a sequence when all rules are through. [UAX #9: 3.3.3/prose-11/1 to 3] -/
def resolveTypes (db : Database) (digits : Option BidiClass) (s : Sequence) : List BidiClass :=
  let originals := s.items.map (·.type)
  let embedding := directionOf s.level
  n1n2 s.start s.stop embedding (n0 db s.start embedding (s.items.map (·.point)) originals (resolveWeak s.start digits originals))

/-- The places of a sequence with the levels of their characters. -/
def resolveSequence (db : Database) (digits : Option BidiClass) (s : Sequence) : List (Nat × Nat) :=
  (s.items.zip (resolveTypes db digits s)).map fun (item, type) => (item.place, implicitLevel s.level type)

/-! ## A paragraph -/

/-- The characters of a paragraph that X9 leaves. -/
def itemsOf (text : List (Nat × BidiClass)) (levels : List (Option (Nat × BidiClass))) : List Item :=
  (text.zip levels).zipIdx.filterMap fun (((point, original), own), place) => own.map fun (level, type) => { place, point, original, type, level }

/-- The level of each character of a paragraph, behind all rules up to I2, and none for one that X9 removes. `level` is that of the paragraph. [UAX #9: 3.3.3/prose-11/1 to 3] -/
def resolvedLevels (db : Database) (digits : Option BidiClass) (level : Nat) (text : List (Nat × BidiClass)) : List (Option Nat) :=
  let items := itemsOf text (explicitLevels level [] (.start level) (text.map (·.2)))
  ((sequences level items).foldl (fun levels s => (resolveSequence db digits s).foldl (fun levels (place, own) => levels.setIfInBounds place (some own)) levels) (Array.replicate text.length none)).toList

end Unicode.Bidi
