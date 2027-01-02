import Fonts.Gen.Languages
import Fonts.Gen.Registry
import Fonts.Shape

/-!
# Language systems for the language of a text

A text says its language with a tag of BCP 47, `de`, `zh-Hant-HK` or `el-polyton`. OpenType's registry of language systems (`languagetags`) has the codes of ISO 639 with three letters, for one language, for several or for a group, and
in words what else a language system is about: the traditional script of Chinese, a region, a way to write. It says that "an application may make use of" the language and not how, so which rows come before others is a choice
(`docs/open-points.md`): it is the one of the engine that shapes for all browsers.
-/

namespace Fonts

/-- The parts of a language tag (BCP 47, RFC 5646 §2.1), in small letters. What comes behind a single letter is for other uses. -/
structure LanguageTag where
  language : String := ""
  script? : Option String := none
  region? : Option String := none
  variants : List String := []
deriving Repr, DecidableEq, Inhabited

/-- A language behind a language takes its place: `zh-yue` is `yue` (§2.2.2). -/
def LanguageTag.of (tag : String) : LanguageTag :=
  let parts := (tag.toLower.map fun c => if c = '_' then '-' else c).splitOn "-"
  let isLetters (part : String) : Bool := part.all Char.isAlpha
  (((parts.drop 1).takeWhile (·.length > 1)).foldl (init := ({ language := parts.headD "" } : LanguageTag))) fun t part =>
    if part.length = 3 && isLetters part && t.script?.isNone && t.region?.isNone then { t with language := part }
    else if part.length = 4 && isLetters part && t.region?.isNone then { t with script? := some part }
    else if part.length = 2 || part.length = 3 then { t with region? := some part }
    else { t with variants := t.variants ++ [part] }

/-- The code of three letters for a language, if there is one, and else the code that it has. Three languages have both codes in ISO 639, and in the locale data they only stand for another one. -/
def threeLettersOf (language : String) : String := (((Languages.threeLetters ++ [("mol", "mo"), ("tgl", "tl"), ("twi", "tw")]).find? (·.2 = language)).map (·.1)).getD language

/-- The codes by which the registry can have a language: its own; that of a language that stands for it, for some have two codes; and that of the one that it stands for, or of the group that it belongs to. A language whose own code
has a row in the registry counts for itself first. Two groups are in ISO 639 and not in the locale data: Kurdish, which Unicode takes for its northern form, and Mongolian. -/
def codesOf (language : String) : List String :=
  let short := ((Languages.threeLetters.find? (·.1 = language)).map (·.2)).getD language
  let groups := Languages.others ++ [("ckb", "ku"), ("sdh", "ku"), ("mvf", "mn")]
  let isRow (code : String) : Bool := Registry.languages.any fun (_, _, codes) => (codes.splitOn ", ").contains code
  let own := [language, short].map threeLettersOf
  -- `no` has its row under `nob`, the code of the language that Unicode takes for it
  let same := if own.any isRow then [] else (groups.filter (·.2 = short)).map (threeLettersOf ·.1)
  let group := (groups.find? fun (code, _) => code = short || code = language).toList.map (threeLettersOf ·.2)
  (own ++ same.take 1 ++ group).eraseDups

/-- Language systems that a tag asks for by more than its language, in the place of all others: a way to write speech down, the forms of the Syriac script, Greek with all of its accents, old scripts of Irish and Georgian, western
Armenian, and Mon in Thailand.
[`languagetags#/36,52-54,56`] -/
def namedSystems (t : LanguageTag) (code : String) : Option (List String) :=
  let isScript (script : String) : Bool := t.script? = some script
  if t.variants.contains "fonipa" then some ["IPPH"]
  else if t.variants.contains "fonnapa" then some ["APPH"]
  else if t.variants.contains "fonupa" then some ["UPPH"]
  else match code with
    | "syr" | "syc" => if isScript "syre" then some ["SYRE"] else if isScript "syrj" then some ["SYRJ"] else if isScript "syrn" then some ["SYRN"] else some ["SYR "]
    | "ell" => if t.variants.contains "polyton" then some ["PGR "] else none
    | "kat" => if isScript "geok" then some ["KGE "] else none
    | "gle" => if isScript "latg" then some ["IRT "] else none
    | "hye" => if t.variants.contains "arevmda" then some ["HYE "] else none
    | "mnw" => if t.region? = some "th" then some ["MONT"] else none
    | "mol" => some ["MOL ", "ROM "]
    | "ron" => if t.region? = some "md" then some ["MOL ", "ROM "] else none
    | _ => none

/-- The language systems of Chinese: by the script that the tag says, or that is usual for the language in the region. Cantonese in the traditional script goes with Hong Kong, and Macao comes before that. -/
def chineseSystems? (t : LanguageTag) : Option (List String) :=
  let usual (code : String) : Option String := (Languages.chinese.find? (·.1.toLower = code)).map (·.2.toLower)
  let own := (t.region?.bind fun region => usual s!"{t.language}_{region}") <|> usual t.language
  if own.isNone && threeLettersOf t.language ≠ "zho" && !(Languages.others.any fun (code, other) => code = t.language && other = "zh") then none
  else match (t.script?.filter fun script => ["hans", "hant"].contains script) <|> own with
    | some "hant" => match t.region? with
      | some "hk" => some ["ZHH "]
      | some "mo" => some ["ZHTM", "ZHH "]
      | _ => if t.language = "yue" then some ["ZHH "] else some ["ZHT "]
    | _ => some ["ZHS "]

/-- The tags of a language, from the registry (`languagetags#`). A row that names few languages comes before one that names many, so a language comes before its group, and of those that name as many the first one. Rows that are only for
a tag that says more (`namedSystems`), and one that is deprecated, come last or not at all. A tag of the registry itself is one, too.
[`languagetags#/22,37-51,55`] -/
def languageTagsOf (language : String) : List Tag :=
  let own := Registry.languages.filter fun (tag, _, _) => Tag.of tag = Tag.of language
  if !own.isEmpty then own.map fun (tag, _, _) => Tag.of tag
  else
    let t := LanguageTag.of language
    let codes := codesOf t.language
    match (codes.findSome? (namedSystems t)) <|> chineseSystems? t with
    | some tags => tags.map Tag.of
    | none =>
      let rows := codes.flatMap fun code =>
        let named := Registry.languages.filterMap fun (tag, _, all) =>
          let all := all.splitOn ", "
          if all.contains code && !["PGR ", "KGE "].contains tag then some (tag, if tag = "DHV " then 1000 else all.length) else none
        (named.mergeSort fun a b => a.2 ≤ b.2).map (·.1)
      rows.eraseDups.map Tag.of

end Fonts
