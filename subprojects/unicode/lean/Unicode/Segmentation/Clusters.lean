import Unicode.Gen.Database

/-!
# Where a grapheme cluster begins

The rules of UAX #29 §3.1.1 for extended grapheme clusters, by their names there: whether there is a boundary between two characters of a text. A rule looks at the character behind a place and at those in front of it, so a place is
given by both: `before` goes from the place back to the beginning of the text, with the nearest character first. Which character is of which kind comes from a version of the database (§3.1, table 2), and so does the one rule that
another version has otherwise, GB9c.
-/

namespace Unicode.Segmentation

/-- Whether a character is a control, between which and any other character there is a boundary, GB4 and GB5: `Control`, `CR` or `LF`. [UAX #29: 3.1.1/table-2] -/
def isControl : GraphemeClusterBreak → Bool
  | .Control | .CR | .LF => true
  | _ => false

/-- Whether two parts of a syllable of Hangul stay together, GB6 to GB8. [UAX #29: 3.1.1/table-2] -/
def isInASyllable : GraphemeClusterBreak → GraphemeClusterBreak → Bool
  | .L, .L | .L, .V | .L, .LV | .L, .LVT => true
  | .LV, .V | .LV, .T | .V, .V | .V, .T => true
  | .LVT, .T | .T, .T => true
  | _, _ => false

/-- What stands in front of a consonant by GB9c: some characters with InCB=Extend behind one with InCB=Linker. Up to version 17.0.0 there are linkers and extending characters in any order, at least one linker among them, behind
a consonant; `isLinked` is whether one was there. [UAX #29: 3.1.1/table-2] -/
def followsALinker (db : Database) (isLinked : Bool := false) : (before : List Nat) → Bool
  | [] => false
  | c :: before => match db.indicConjunctBreak c with
    | .Linker => match db.conjunctsBeginWithAConsonant with
      | true => followsALinker db true before
      | false => true
    | .Extend => followsALinker db isLinked before
    | .Consonant => isLinked
    | .None => false

/-- What stands in front of a joiner by GB11: characters of the kind `Extend`, behind a pictograph. [UAX #29: 3.1.1/table-2] -/
def followsAPictograph (db : Database) : (before : List Nat) → Bool
  | [] => false
  | c :: before => match db.graphemeClusterBreak c with
    | .Extend => followsAPictograph db before
    | _ => db.isExtendedPictographic c

/-- How many regional indicators stand in front of a place, one behind the other, by GB12 and GB13. [UAX #29: 3.1.1/table-2] -/
def indicators (db : Database) : (before : List Nat) → Nat
  | [] => 0
  | c :: before => match db.graphemeClusterBreak c with
    | .Regional_Indicator => indicators db before + 1
    | _ => 0

/-- The two kinds of grapheme clusters: a base with the marks behind it, and the same with more characters, which the annex recommends. The first one is a profile of the other, by three rules that it hasn't got.
[UAX #29: 2/prose-4/1, 2; 2/prose-5; 3/prose-7/1; 3/prose-8/1; 3/requirement-10/1, 2, 3, 4; 3.1.1/requirement-1/1, 2, 3; 3.1.1/table-1; explains: 3/prose-7/2; 3/prose-8/2] -/
inductive ClusterVariant where
  | extended
  | legacy
deriving Repr, DecidableEq, Inhabited

/-- Whether a grapheme cluster begins with `next`, where `before` stands in front of it. The rules are asked in their order: a text begins with a boundary (GB1), and there is one wherever no rule keeps two characters
together (GB999). Any text has clusters, also one of controls or of marks without a base. [UAX #29: 2/requirement-1/1, 2; 2/prose-2/1, 2; 3/requirement-9/1, 5, 6; 3/requirement-16/1, 2, 4, 6; 3.1.1/requirement-1/1; 3.1.1/table-1, table-2;
explains: 3/requirement-16/3, 5] -/
def isBoundary (db : Database) (before : List Nat) (next : Nat) (variant : ClusterVariant := .extended) : Bool := match before with
  -- GB1
  | [] => true
  | last :: rest => match db.graphemeClusterBreak last, db.graphemeClusterBreak next with
    -- GB3
    | .CR, .LF => false
    | a, b =>
      -- GB4, GB5
      if isControl a || isControl b then true
      -- GB6, GB7, GB8
      else if isInASyllable a b then false
      -- GB9
      else if b == .Extend || b == .ZWJ then false
      -- GB9a, GB9b, GB9c
      else if variant == .extended && (b == .SpacingMark || a == .Prepend || db.indicConjunctBreak next == .Consonant && followsALinker db false before) then false
      -- GB11
      else if a == .ZWJ && db.isExtendedPictographic next && followsAPictograph db rest then false
      -- GB12, GB13
      else if b == .Regional_Indicator && indicators db before % 2 == 1 then false
      -- GB999
      else true

/-- The places of a text where a cluster begins, counted in characters from `offset` on, and its end (GB2). [UAX #29: 3.1.1/table-2] -/
def boundariesFrom (db : Database) (before : List Nat) (offset : Nat) (after : List Nat) (variant : ClusterVariant := .extended) : List Nat := match after with
  | [] => [offset]
  | c :: after => match isBoundary db before c variant with
    | true => offset :: boundariesFrom db (c :: before) (offset + 1) after variant
    | false => boundariesFrom db (c :: before) (offset + 1) after variant

/-- All boundaries of a text, which an empty one has none of. [UAX #29: 2/prose-2/2, 3.1.1/table-2; Unicode Standard: 3.6.3/prose-9, prose-13] -/
def boundaries (db : Database) (text : List Nat) (variant : ClusterVariant := .extended) : List Nat := match text with
  | [] => []
  | text => boundariesFrom db [] 0 text variant

/-- How many characters the cluster has that ends at a place, by what stands in front of it. -/
def lastCluster (db : Database) : (before : List Nat) → Nat
  | [] => 0
  | c :: before => match isBoundary db before c with
    | true => 1
    | false => lastCluster db before + 1

/-- How many characters of `after` still belong to the cluster that a place is inside of or behind: those up to the next boundary. -/
def nextCluster (db : Database) (before : List Nat) : (after : List Nat) → Nat
  | [] => 0
  | c :: after => match isBoundary db before c with
    | true => 0
    | false => nextCluster db (c :: before) after + 1

end Unicode.Segmentation
