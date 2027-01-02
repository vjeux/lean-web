import Unicode.Normalization.Forms

/-!
# The results of an older version (UAX #15 §3, §11)

Since Unicode 4.1 a text has the same forms in every version in which all of its characters are assigned (§3). For versions before
that, §11.3 says how a later one gives what the older one gave: `normalizeAsIn`. That is for 3.1 and later (§11).
-/

namespace Unicode

/-- The first two numbers of a version: "4.0.1" and "4.0" are `(4, 0)`. What has no number is no version. -/
def versionOf (name : String) : Option (Nat × Nat) :=
  let number (digits : List Char) : Option Nat :=
    if digits.isEmpty || !digits.all Char.isDigit then none
    else some (digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  let rest (text : List Char) : List Char := (text.dropWhile (· != '.')).drop 1
  let text := name.toList
  match number (text.takeWhile (· != '.')), number ((rest text).takeWhile (· != '.')) with
  | some major, some minor => some (major, minor)
  | _, _ => none

/-- Whether one version is before another one. -/
def isEarlier (a b : Nat × Nat) : Bool := Nat.blt a.1 b.1 || (Nat.beq a.1 b.1 && Nat.blt a.2 b.2)

namespace Database

variable (db : Database)

/-- Whether a version has a code point as an assigned one, by the property Age (UAX #15 §11.3). -/
def isAssignedIn (version : Nat × Nat) (c : Nat) : Bool :=
  match (Named.names (db.age c)).head?.bind versionOf with
  | some age => !isEarlier version age
  | none => false

/-- Step 1: a character whose mapping a corrigendum after that version changed gets the mapping that it had. The six of Corrigenda
#3 and #4 are in the file; the one of Corrigendum #2, U+FB1D, was corrected before 3.1. [UAX #15: 11.2/table-1] -/
def premap (version : Nat × Nat) (c : Nat) : List Nat :=
  let isBetween (own : NormalizationCorrection) : Bool := (versionOf own.version).any (isEarlier version)
  match db.corrections.find? fun own => own.point = c && isBetween own with
  | some own => own.original
  | none => [c]

/-- Step 3, for a text in a composed form: the sequences of table 10 (§11.5), a first and a last character that compose, with
marks between them. The two are composed, and the marks follow. `between` has what is between them, the last one first. [UAX #15, explains: 11.5/requirement-1/2] -/
def composeOver (first : Nat) (between : List Nat) : (rest : List Nat) → List Nat
  | [] => first :: between.reverse
  | c :: rest => match db.isStarter c, between, db.composite? first c with
    | false, _, _ => composeOver first (c :: between) rest
    | true, _ :: _, some p => composeOver p between rest
    | true, _, _ => first :: (between.reverse ++ composeOver c [] rest)

/-- What an older version makes of a text that has only its characters. `isByLetter` is whether that is an implementation that did
what the specification said before version 4.1. Others did already what Corrigendum #5 made of it, and for them step 3 is left
out. -/
def normalizePiece (version : Nat × Nat) (isByLetter : Bool) (form : Form) (text : List Nat) : List Nat :=
  let result := db.normalize form (text.flatMap (db.premap version))
  match result, isByLetter && form.isComposed && isEarlier version (4, 1) with
  | first :: rest, true => db.composeOver first [] rest
  | result, _ => result

/-- The form that an older version gives a text (§11.3), from 3.1 on. By step 2 a code point that it does not have is a starter
that nothing decomposes or composes. So each stays, and what is before it has nothing to do with what follows it. `piece` has what
was read since the last one, the last character first. -/
def normalizeAsIn (version : Nat × Nat) (form : Form) (text : List Nat) (isByLetter : Bool := false) : List Nat :=
  go [] text
where
  go (piece : List Nat) : (rest : List Nat) → List Nat
    | [] => db.normalizePiece version isByLetter form piece.reverse
    | c :: rest => match db.isAssignedIn version c with
      | true => go (c :: piece) rest
      | false => db.normalizePiece version isByLetter form piece.reverse ++ c :: go [] rest

end Database

end Unicode
