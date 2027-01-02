import Ecma.Machine.Prim.Text
import Unicode.Idna.Processing
import Unicode.Segmentation.Clusters

/-!
# The domains of URLs

The URL Standard runs Unicode's ToASCII and ToUnicode (UTS #46 §4.2, §4.3) on every domain (URL §3.3, domain parser ToASCII and domain to Unicode). The sub-project `unicode` has them; here are their
arguments and results as the steps of the standard write them: a String is a list of code units, and an error is ~failure~, for no step asks which one.
-/

namespace Web.Domains

open Unicode (reference)
open Unicode.Idna (Flags)

/-- The code units of a text. -/
def unitsOf (text : List Nat) : List Nat := text.flatMap Ecma.Utf16.unitsOfCodePoint

/-- ToASCII of a String, or `none` for a failure. -/
def toAscii (flags : Flags) (domain : List Nat) : Option (List Nat) :=
  match Unicode.Idna.toAscii reference flags (Ecma.Machine.Prim.codePointsOf domain) with
  | .ok d => some (unitsOf d)
  | .error _ => none

/-- ToUnicode of a String, or `none` where an error was recorded. -/
def toUnicode (flags : Flags) (domain : List Nat) : Option (List Nat) :=
  match Unicode.Idna.toUnicode reference flags (Ecma.Machine.Prim.codePointsOf domain) with
  | { domain, errors := [] } => some (unitsOf domain)
  | _ => none

/-! ## The direction of a character -/

/-- The short name of a bidirectional character type (UAX #44, table 13). -/
def nameOfType : Unicode.BidiClass → Ecma.Name
  | .L => n%"L" | .R => n%"R" | .AL => n%"AL" | .EN => n%"EN" | .ES => n%"ES" | .ET => n%"ET" | .AN => n%"AN" | .CS => n%"CS" | .NSM => n%"NSM" | .BN => n%"BN" | .B => n%"B" | .S => n%"S"
  | .WS => n%"WS" | .ON => n%"ON" | .LRE => n%"LRE" | .LRO => n%"LRO" | .RLE => n%"RLE" | .RLO => n%"RLO" | .PDF => n%"PDF" | .LRI => n%"LRI" | .RLI => n%"RLI" | .FSI => n%"FSI" | .PDI => n%"PDI"

/-- The bidirectional character type of a code point, by its name. -/
def typeOf (codePoint : Nat) : Ecma.Name := nameOfType (reference.bidiClass codePoint)

/-! ## Names -/

/-- “the IdentifierStart set of code points” (URL Pattern §2.1, is a valid name code point): the characters of *IdentifierStartChar* (ECMA-262, 12.7), which are those with the property ID_Start, `$` and `_`. -/
def startsAName (codePoint : Nat) : Bool := reference.isIdStart codePoint || Nat.beq codePoint 0x24 || Nat.beq codePoint 0x5F

/-- “the IdentifierPart set of code points”: those of *IdentifierPartChar*, with the property ID_Continue, and `$`. -/
def goesOnInAName (codePoint : Nat) : Bool := reference.isIdContinue codePoint || Nat.beq codePoint 0x24

/-! ## Characters as somebody sees them -/

/-- The offset in code units at which the extended grapheme cluster in front of `offset` begins (UAX #29, §3.1.1): what one key deletes or passes. -/
def clusterBefore (units : List Nat) (offset : Nat) : Nat :=
  let before := (Ecma.Machine.Prim.codePointsOf (units.take offset)).reverse
  offset - (unitsOf (before.take (Unicode.Segmentation.lastCluster reference before))).length

/-- The offset in code units at which the cluster behind `offset` ends. -/
def clusterAfter (units : List Nat) (offset : Nat) : Nat := match Ecma.Machine.Prim.codePointsOf (units.drop offset) with
  | [] => offset
  | c :: rest =>
    let before := (Ecma.Machine.Prim.codePointsOf (units.take offset)).reverse
    offset + (unitsOf (c :: rest.take (Unicode.Segmentation.nextCluster reference (c :: before) rest))).length

end Web.Domains
