import Fonts.Cff.Table
import Fonts.Gen.Post
import Fonts.Table.Head

/-!
# The names of glyphs

A glyph can have a name for PostScript: in `post` of version 1, 2 or 2.5, or in `CFF `. The first 258 names are those of the standard Macintosh glyphs, which `post` refers to and
does not list (`post#version-10`).
-/

namespace Fonts

/-- The names of the 258 standard Macintosh glyphs, in their order. The page only points to Apple's list (`post#version-10`): these are Apple's names, and were compared with those that HarfBuzz has. -/
def macintoshNames : Array String := #[
  ".notdef", ".null", "nonmarkingreturn", "space", "exclam", "quotedbl", "numbersign", "dollar", "percent", "ampersand", "quotesingle", "parenleft",
  "parenright", "asterisk", "plus", "comma", "hyphen", "period", "slash", "zero", "one", "two", "three", "four", "five", "six", "seven", "eight",
  "nine", "colon", "semicolon", "less", "equal", "greater", "question", "at", "A", "B", "C", "D", "E", "F", "G", "H", "I", "J", "K", "L", "M", "N",
  "O", "P", "Q", "R", "S", "T", "U", "V", "W", "X", "Y", "Z", "bracketleft", "backslash", "bracketright", "asciicircum", "underscore", "grave", "a",
  "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q", "r", "s", "t", "u", "v", "w", "x", "y", "z", "braceleft", "bar",
  "braceright", "asciitilde", "Adieresis", "Aring", "Ccedilla", "Eacute", "Ntilde", "Odieresis", "Udieresis", "aacute", "agrave", "acircumflex",
  "adieresis", "atilde", "aring", "ccedilla", "eacute", "egrave", "ecircumflex", "edieresis", "iacute", "igrave", "icircumflex", "idieresis",
  "ntilde", "oacute", "ograve", "ocircumflex", "odieresis", "otilde", "uacute", "ugrave", "ucircumflex", "udieresis", "dagger", "degree", "cent",
  "sterling", "section", "bullet", "paragraph", "germandbls", "registered", "copyright", "trademark", "acute", "dieresis", "notequal", "AE",
  "Oslash", "infinity", "plusminus", "lessequal", "greaterequal", "yen", "mu", "partialdiff", "summation", "product", "pi", "integral",
  "ordfeminine", "ordmasculine", "Omega", "ae", "oslash", "questiondown", "exclamdown", "logicalnot", "radical", "florin", "approxequal", "Delta",
  "guillemotleft", "guillemotright", "ellipsis", "nonbreakingspace", "Agrave", "Atilde", "Otilde", "OE", "oe", "endash", "emdash", "quotedblleft",
  "quotedblright", "quoteleft", "quoteright", "divide", "lozenge", "ydieresis", "Ydieresis", "fraction", "currency", "guilsinglleft",
  "guilsinglright", "fi", "fl", "daggerdbl", "periodcentered", "quotesinglbase", "quotedblbase", "perthousand", "Acircumflex", "Ecircumflex",
  "Aacute", "Edieresis", "Egrave", "Iacute", "Icircumflex", "Idieresis", "Igrave", "Oacute", "Ocircumflex", "apple", "Ograve", "Uacute",
  "Ucircumflex", "Ugrave", "dotlessi", "circumflex", "tilde", "macron", "breve", "dotaccent", "ring", "cedilla", "hungarumlaut", "ogonek", "caron",
  "Lslash", "lslash", "Scaron", "scaron", "Zcaron", "zcaron", "brokenbar", "Eth", "eth", "Yacute", "yacute", "Thorn", "thorn", "minus", "multiply",
  "onesuperior", "twosuperior", "threesuperior", "onehalf", "onequarter", "threequarters", "franc", "Gbreve", "gbreve", "Idotaccent", "Scedilla",
  "scedilla", "Cacute", "cacute", "Ccaron", "ccaron", "dcroat"]

/-- The strings behind the numbers of a `post` table of version 2, each with its length in front of it, until one doesn't fit (`post#version-20`).
[`post#version-20/12-14`] -/
def pascalStrings (b : ByteArray) : Array String := go b.size 0 #[]
where
  go : (fuel at_ : Nat) → Array String → Array String
    | 0, _, all => all
    | fuel + 1, at_, all => match b[at_]? with
      | none => all
      | some length =>
        let next := at_ + 1 + length.toNat
        if b.size < next then all
        else go fuel next (all.push (String.ofList ((b.extract (at_ + 1) next).toList.map fun c => Char.ofNat c.toNat)))

namespace Post

/-- The names that a `post` table has for the glyphs, or none if it has no names (version 3) or a version that nobody knows.
[`post#header/11,13`, `post#version-10/2`, `post#version-20/1-3,5-11,19`, `post#version-25/1-6`, `post#version-30/2-4`] -/
def namesOf (b : Bytes) (header : PostHeader) (behind : Nat) : Read (Option (Nat → Option String)) := do
  match header.version with
  | 0x00010000 => return some fun glyph => macintoshNames[glyph]?
  | 0x00020000 =>
    let t ← PostNames.read (← b.drop behind)
    let numbers ← t.glyphNameIndex.toArray
    let own := pascalStrings ((← t.stringData.toArray).map UInt8.ofNat).toList.toByteArray
    return some fun glyph => do
      let n ← numbers[glyph]?
      if n < macintoshNames.size then macintoshNames[n]? else own[n - macintoshNames.size]?
  | 0x00025000 =>
    let t ← PostOffsets.read (← b.drop behind)
    let offsets ← t.offset.toArray
    return some fun glyph => do
      let place := (glyph : Int) + (← offsets[glyph]?)
      if place < 0 then none else macintoshNames[place.toNat]?
  | _ => return none

end Post

/-- What names a font has for its glyphs: those of `post`, or of `CFF ` where that has none. A glyph without one has no name. -/
def Font.names (f : Font) : Read (Nat → Option String) := do
  let ofPost? ← match ← f.table? (.of "post") with
    | none => pure none
    | some b => match Post.PostHeader.readThen b with
      | .ok (header, behind) => Post.namesOf b header behind
      | .error (.version _) => pure none
      | .error e => .error e
  if let some names := ofPost? then return names
  match ← f.known? (.of "CFF ") Cff.Table.headerSize with
  | none => return fun _ => none
  | some (b, _) =>
    let t ← Cff.Table.read b
    if t.isCid then return fun _ => none
    let sids ← t.charset
    return fun glyph => do
      match t.string (← sids[glyph]?) with
      | .ok name => some name
      | .error _ => none

/-- The name of a glyph, if it has one. -/
def Font.glyphName (f : Font) (glyph : Nat) : Read (Option String) := return (← f.names) glyph

/-- The first glyph that has a name. -/
def Font.glyphNamed? (f : Font) (name : String) : Read (Option Nat) := do
  let names ← f.names
  return (List.range (← f.numGlyphs)).find? fun glyph => names glyph = some name

end Fonts
