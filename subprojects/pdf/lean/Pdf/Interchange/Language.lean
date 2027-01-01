import Pdf.Adobe.Gen.Languages
import Pdf.TextString

/-!
# Identifiers of languages (ISO 32000-2, 14.9.2.2)

A text says its language with a tag of BCP 47, whose form RFC 5646, 2.1, has as a grammar: a language, and behind it a script, a region,
variants and extensions, each with a hyphen in front. Large and small letters are the same there. What has another form is no language, and
then nobody knows it (table 29, 0xddd11856). Whether a tag of this form has a meaning is for the registry of languages.
-/

namespace Pdf

namespace LanguageTag

def isLetters (part : String) (least most : Nat) : Bool :=
  least ≤ part.length && part.length ≤ most && part.all fun c => 'a' ≤ c && c ≤ 'z'

def isOf (part : String) (least most : Nat) : Bool :=
  least ≤ part.length && part.length ≤ most && part.all fun c => 'a' ≤ c && c ≤ 'z' || '0' ≤ c && c ≤ '9'

def isDigitAt (part : String) : Bool := part.toList.head?.any fun c => '0' ≤ c && c ≤ '9'

/-- `privateuse`: `x`, and at least one part behind it. -/
def isPrivate : List String → Bool
  | "x" :: part :: rest => (part :: rest).all (isOf · 1 8)
  | _ => false

/-- What stands behind the variants: extensions, each of which is one letter or digit with at least one part behind it, and at the end
what is for private use. `isOpen` says that the last extension has none yet. -/
def areExtensions : (isOpen : Bool) → List String → Bool
  | isOpen, [] => !isOpen
  | isOpen, part :: rest =>
    if part.length = 1 then !isOpen && (if part == "x" then isPrivate (part :: rest) else isOf part 1 1 && areExtensions true rest)
    else isOf part 2 8 && areExtensions false rest

/-- `variant`: five to eight letters or digits, or four that begin with a digit. -/
def isVariant (part : String) : Bool := isOf part 5 8 || isOf part 4 4 && isDigitAt part

/-- The parts behind a language: one of `script` and one of `region`, each if it is there, and then the variants. -/
def isRest (parts : List String) : Bool :=
  let parts := match parts with | part :: rest => if isLetters part 4 4 then rest else parts | [] => []
  let parts := match parts with
    | part :: rest => if isLetters part 2 2 || part.length = 3 && part.all Char.isDigit then rest else parts
    | [] => []
  let behind := parts.dropWhile isVariant
  behind.isEmpty || behind.head?.any (·.length = 1) && areExtensions false behind

/-- `langtag`: a language of two or three letters with up to three others of three letters behind it, or one of four to eight letters. -/
def isTag : List String → Bool
  | language :: rest =>
    if isLetters language 2 3 then isRest (rest.drop (((rest.takeWhile (isLetters · 3 3)).take 3).length))
    else isLetters language 4 8 && isRest rest
  | [] => false

/-- The tags that were registered before the grammar was made and don't have its form (`irregular`). -/
def irregular : List String := ["en-GB-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak", "i-klingon", "i-lux", "i-mingo",
  "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu", "sgn-BE-FR", "sgn-BE-NL", "sgn-CH-DE"]

end LanguageTag

/-- Whether a text has the form of a tag (RFC 5646, 2.1 and 2.2.9; ISO 32000-2, 14.9.2.2: 0xcf417eaf, 0xe3c617cd). -/
def isLanguageTag (text : String) : Bool :=
  let text := text.toLower
  let parts := text.splitOn "-"
  LanguageTag.isTag parts || LanguageTag.isPrivate parts || LanguageTag.irregular.any (·.toLower == text)

/-- The language that an entry `Lang` says, which is the empty text where nobody knows it: for one that says so itself (0xcf417eaf), and for
one that is no language (table 29, 0xddd11856). -/
def languageIn (text : String) : String := if isLanguageTag text then text else ""

/-- Whether a language is read from right to left, by its tag (13.7.2.2.6, 0x842272aa): by the script in it, and without one by the script that the language is
likely written in there. An unknown one is not. -/
def isRightToLeft (tag : String) : Bool :=
  match tag.toLower.splitOn "-" with
  | [] => false
  | language :: rest => match rest.find? (LanguageTag.isLetters · 4 4) with
    | some script => Adobe.Gen.backwardScripts.contains script
    | none => Adobe.Gen.backwardLanguages.contains language
        || rest.head?.any fun region => Adobe.Gen.backwardLanguages.contains s!"{language}-{region}"

end Pdf
