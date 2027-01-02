import Fonts.Said

/-!
# Which font of a family one is

What a file says of itself for whoever chooses one among several fonts: its names, as `name` has them for a family of four styles, for the family of a design, and for one whose styles differ by weight, width and slope alone;
the names that are for one font (`local()` of CSS); its version; and how bold, how wide and how slanted it is.
-/

namespace Fonts

/-- The text of a name: that for English as it is written in the United States, which Windows has under 0x409 and the other platforms in another way, or else the first one (CSS Fonts 4, `local()`; `name#name-ids/3`). -/
def Font.nameOf? (f : Font) (name : Nat) : Read (Option String) := do
  let all ← f.texts name
  return (all.find? (fun t => t.platform = Platform.windows && t.language = 0x409) <|> all.head?).map (·.text)

/-- The name of a family and that of a style in it. -/
abbrev FamilyName := Option String × Option String

/-- The families that a font belongs to, each with its style there. -/
structure FamilyNames where
  /-- Names 1 and 2, for a family that has four styles at most.
  [`name/Name IDs/1,14`] -/
  four : FamilyName
  /-- Names 16 and 17, for all fonts of a design; each is that of a family of four where it is not there.
  [`name/Name IDs/8,60,62,64,67`, `os2#fsselection/36`] -/
  typographic : FamilyName
  /-- Names 21 and 22, for a family whose styles are a weight, a width and a slope, which 16 and 17 are where these are not there.
  [`name/Name IDs/80,81,88,89`] -/
  wws : FamilyName
deriving Repr, DecidableEq, Inhabited

def Font.familyNames (f : Font) : Read FamilyNames := do
  let pair (family style : Nat) : Read FamilyName := return (← f.nameOf? family, ← f.nameOf? style)
  let orElse (a b : FamilyName) : FamilyName := (a.1 <|> b.1, a.2 <|> b.2)
  let four ← pair 1 2
  let typographic := orElse (← pair 16 17) four
  return { four, typographic, wws := orElse (← pair 21 22) typographic }

/-- The version of a font in its name 5: the first two numbers with a point between them in the text, each of digits alone and below 65,535. What `head` has in `fontRevision` is no answer.
[`head#/20,21`, `name/Name IDs/34,36`] -/
def versionIn? (text : String) : Option (Nat × Nat) := go text.toList none
where
  /-- `before?` has the digits right before the rest of the text, if there are any. -/
  go : (rest : List Char) → (before? : Option Nat) → Option (Nat × Nat)
    | [], _ => none
    | c :: rest, before? =>
      if c.isDigit then go rest (some (before?.getD 0 * 10 + (c.toNat - 48)))
      else if c ≠ '.' then go rest none
      else
        let digits := rest.takeWhile Char.isDigit
        let minor := digits.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
        match before? with
        | some major => if digits.isEmpty || major ≥ 65535 || minor ≥ 65535 then go rest none else some (major, minor)
        | none => go rest none

def Font.version? (f : Font) : Read (Option (Nat × Nat)) := return (← f.nameOf? 5).bind versionIn?

/-- How a font looks among those of its family. -/
structure FaceStyle where
  /-- `usWeightClass` and `usWidthClass`, or nothing in a font without `OS/2`. -/
  weight? : Option Nat
  width? : Option Nat
  isBold : Bool
  isItalic : Bool
  isOblique : Bool
deriving Repr, DecidableEq, Inhabited

/-- Bold and italic are two bits of `fsSelection`, or in a font without `OS/2` two of `macStyle`; what `PANOSE` and `post` have says nothing of it. A font is oblique by bit 9, which a table before version 4 does not have, whether it is italic or
not.
[`head#/18,19`, `os2#fsselection/36,37,39,41,42`, `recom#style-bits/1,3`] -/
def Font.style (f : Font) : Read FaceStyle := do
  match (← f.os2?).map (·.base) with
  | some t => return { weight? := some t.usWeightClass, width? := some t.usWidthClass, isBold := t.fsSelection.testBit SelectionBit.BOLD, isItalic := t.fsSelection.testBit SelectionBit.ITALIC
                       isOblique := t.version ≥ 4 && t.fsSelection.testBit SelectionBit.OBLIQUE }
  | none =>
    let macStyle := (← f.head).macStyle
    return { weight? := none, width? := none, isBold := macStyle.testBit 0, isItalic := macStyle.testBit 1, isOblique := false }

/-- What a file says of itself for whoever chooses a font. -/
structure FontNames where
  families : FamilyNames
  /-- Name 4, which a person reads: that of this font alone. CSS's `local()` asks for this one or for the next.
  [`name/Name IDs/25`] -/
  full? : Option String
  /-- Name 6, which is for PostScript, and also that of this font alone.
  [`name/Name IDs/38`] -/
  postScript? : Option String
  version? : Option (Nat × Nat)
  style : FaceStyle
deriving Repr, DecidableEq, Inhabited

def Font.saysOfItself (f : Font) : Read FontNames := do
  return { families := ← f.familyNames, full? := ← f.nameOf? 4, postScript? := ← f.nameOf? 6, version? := ← f.version?, style := ← f.style }

end Fonts
