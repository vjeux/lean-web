import Intl.Collation.Types
import Intl.Syntax.CharSets
import Unicode.Collation.Tailored

/-!
# Collators from the locale data

What the collations of the locale data say as rules (UTS #35 Part 5, `#Rules`), on top of the root collation: a collator for a locale and a type. Here are the two things that a text with rules asks for beside itself: the rules of another
collation, `[import de-u-co-phonebk]`, and what a set of characters has, `[suppressContractions [Ии]]` (`#Special_Purpose_Commands`).
-/

namespace Intl.Collation

open Data (Element)
open Unicode.Collation

/-- The rules of a collation. One without any, as that of the root, changes nothing. [Collation_Tailorings/prose-1/2] -/
def rulesOf (db : Unicode.Database) (collation : Element) : Except String (List Rule) := match (collation.all "cr").head? with
  | none => .ok []
  | some rules => (Rules.read db rules.text).mapError fun e => s!"{e.why}, with {e.left} characters left"

/-- The rules that a tag of BCP 47 names: those of the collation with the type behind `-u-co-`, by the name that it has in a tag, and of `standard` where none stands there. The root is `und`, and nothing else can stand in the tag. The names that the data
have for some types, `phonebook`, are no part of a tag, whose subtags have eight characters at most. [Special_Purpose_Commands/requirement-1/1 to 4; Special_Purpose_Commands/prose-2; Special_Purpose_Commands/prose-3; Special_Purpose_Commands/requirement-2] -/
def Source.imported (d : Source) (db : Unicode.Database) (tag : String) : Except String (List Rule) := do
  if !Locale.isA d.core n%"unicode_locale_id" tag || Locale.usesOldSyntax d.core tag then throw s!"`{tag}` is no language tag"
  let some id := Locale.Id.read d.core tag | throw s!"`{tag}` is no language tag"
  let type ← match id.extensions, id.privateUse with
    | [], [] => pure "standard"
    | [.unicode [] [("co", type)]], [] => pure (d.dataName type)
    | _, _ => throw s!"`{tag}` says more than a language and a type"
  let some (_, collation) := d.find? (Data.fileName id.language) type | throw s!"no collation is called {tag}"
  rulesOf db collation

/-- Whether a character is a part of a Korean syllable: one of the blocks Hangul Jamo, Hangul Jamo Extended-A and Hangul Jamo Extended-B. -/
def isJamo (db : Unicode.Database) (c : Nat) : Bool := [.Hangul_Jamo, .Hangul_Jamo_Extended_A, .Hangul_Jamo_Extended_B].contains (db.block c)

/-- Rules without the chains that begin with parts of Korean syllables. -/
def withoutJamo (db : Unicode.Database) (rules : List Rule) : List Rule :=
  (rules.foldl (init := (false, [])) fun (isLeftOut, found) rule => match rule, isLeftOut with
    | .reset _ (.text string), _ => if string.any (isJamo db) then (true, found) else (false, rule :: found)
    | .relation .., true => (true, found)
    | _, _ => (false, rule :: found)).2.reverse

/-- The collator of rules on top of a root, where the locale data have what the rules ask for beside themselves. `sets` is the grammar of sets of characters, `isByRadical` is how ideographs are sorted that no rule is about, and `change` what somebody makes of all
rules, also of those that are taken from elsewhere. -/
def Source.byRules (d : Source) (sets : Syntax.Grammar) (root : RootData) (isByRadical : Bool) (read : Unicode.Database → Except String (List Rule)) (change : Unicode.Database → List Rule → List Rule := fun _ rules => rules) : Except String TailoredCollator := do
  let some db := root.database? | throw s!"no Unicode {root.unicode}"
  let sources : Unicode.Collation.Tailored.Sources := {
    rulesOf := fun tag => change db <$> d.imported db tag
    setOf? := fun set => (Syntax.readSet sets { database := db } set).map (·.has) }
  let (table, options) ← tailoring root sources (change db (← read db)) isByRadical
  return { table, options }

/-- The collator of a collation, with the settings that its rules have; without one it is the root as it is. -/
def Source.collator (d : Source) (sets : Syntax.Grammar) (root : RootData) (isByRadical : Bool) (collation : Option Element) (change : Unicode.Database → List Rule → List Rule := fun _ rules => rules) : Except String TailoredCollator :=
  d.byRules sets root isByRadical (fun db => (collation.map (rulesOf db)).getD (.ok [])) change

end Intl.Collation
