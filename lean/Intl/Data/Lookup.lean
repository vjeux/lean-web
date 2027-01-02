import Intl.Data.Element
import Intl.Locale.Data

/-!
# What a locale has at a path

The inheritance of Unicode's locale data (UTS #35 Part 1, `#Locale_Inheritance`): a value that a locale does not have itself is one of the
same locale at another path (`#Lateral_Inheritance`), then one of its parents (`#Parent_Locales`), and at last one of `root`, which
can send the search to another path, from the locale that was asked on (`#Element_alias`).
-/

namespace Intl.Data

/-- A step of a path: an element by its name and the attributes that distinguish it, by their names in alphabetical order. -/
structure Step where
  name : String
  key : List (String × String) := []
deriving DecidableEq, Repr, Inhabited, Hashable

abbrev Path := List Step

instance : Coe String Step := ⟨fun name => { name }⟩

/-- `calendar[type=gregorian]` -/
def Step.of (name : String) (key : List (String × String)) : Step := { name, key }

def Step.fits (s : Step) (e : Element) : Bool := e.name == s.name && e.key == s.key

/-- The element at a path below an element. -/
def Element.find? (e : Element) : Path → Option Element
  | [] => some e
  | s :: path => match e.children.find? s.fits with
    | some child => child.find? path
    | none => none
termination_by path => path.length

/-! ## Lateral inheritance -/

/-- What decides between forms of a word in a locale: the categories of its numbers, and the gender that a word has when nothing is said. -/
structure Forms where
  /-- The plural category of an explicit number such as `0`, for cardinals and for ordinals. -/
  category : (ordinal : Bool) → String → String
  gender : String

/-- What an attribute falls back to in the same locale, in this order; the attribute is left out at `none`. -/
def fallbacks (forms : Forms) (element name value : String) : List (Option String) :=
  let plural (ordinal : Bool) :=
    let category := if (readNumber value).isSome then [some value, some (forms.category ordinal value)] else [some value]
    (category ++ [some "other", none]).eraseDups
  if name == "alt" then [some value, none]
  else if name == "case" && element != "caseMinimalPairs" then [some value, some "nominative", none].eraseDups
  else if name == "gender" && element != "genderMinimalPairs" then [some value, some forms.gender, none].eraseDups
  else if name == "count" && element != "minDays" && element != "pluralMinimalPairs" then plural false
  else if name == "ordinal" && element != "ordinalMinimalPairs" then plural true
  else [some value]

/-- In which order the attributes vary: the first of them the fastest. -/
def varying : List String := ["alt", "case", "gender", "count", "ordinal"]

/-- The attributes of a step, all ways that they can fall back, the closest first. -/
def Step.lateral (forms : Forms) (s : Step) : List Step :=
  let vary (steps : List Step) (name : String) : List Step := match s.key.lookup name with
    | none => steps
    | some value => (fallbacks forms s.name name value).flatMap fun other => steps.map fun step =>
      { step with key := step.key.filterMap fun (n, own) => if n == name then other.map (n, ·) else some (n, own) }
  varying.foldl vary [s]

/-- All ways that a path can fall back in one locale, the closest first. -/
def laterals (forms : Forms) : Path → List Path
  | [] => [[]]
  | s :: path => (s.lateral forms).flatMap fun s => (laterals forms path).map (s :: ·)

/-! ## Parents -/

/-- How a locale is called in the data: `en-GB` is `en_GB`, and `root` is the one of which nothing is said (`#Unicode_Locale_Identifier_BCP_47_to_CLDR`). -/
def fileName (id : Locale.LanguageId) : String :=
  let more := (id.script.map Locale.titleCase).toList ++ (id.region.map (·.toUpper)).toList ++ id.variants.map (·.toUpper)
  "_".intercalate (id.language.getD (if more.isEmpty then "root" else "und") :: more)

/-- The locales that have a parent of their own, for one component of the data; `""` is the main one. -/
structure Parents where
  /-- The parent that the data gives a locale. -/
  given : String → Option String
  /-- Whether a script that is not the likely one of its language has `root` as its parent (`localeRules="nonlikelyScript"`). -/
  byScript : Bool
  /-- The locale that has the value at a path in the place of this one's parents, where that is another one (`Intl.apart?`). -/
  apart : (locale : String) → Path → Option String := fun _ _ => none

/-- What `supplementalData.xml` says of parents, for a component. -/
def parentsOf (r : Release) (component : String) : Parents :=
  let own := ((r.root "supplemental/supplementalData").all "parentLocales").filter fun e =>
    match e.attribute? "component" with
    | none => component == ""
    | some components => (Locale.words components).contains component
  let all := own.flatMap (·.all "parentLocale")
  let given := all.foldl (init := (∅ : Std.HashMap String String)) fun given e =>
    (Locale.words ((e.attribute? "locales").getD "")).foldl (init := given) fun given locale => given.insert locale ((e.attribute? "parent").getD "root")
  { given := fun locale => given[locale]?, byScript := all.any fun e => (e.attribute? "localeRules").isSome }

/-- The parent of a locale of the data, by its name there. `root` has none. -/
def parent (p : Parents) (likely : Locale.LikelySubtags) (locale : String) : Option String :=
  if locale == "root" then none
  else match p.given locale with
    | some parent => some parent
    | none =>
      let subtags := locale.splitOn "_"
      let isUnlikely : Bool := match subtags with
        | [language, script] => p.byScript && script.length == 4 &&
          (likely.find language).any fun l => l.script != some script.toLower
        | _ => false
      if isUnlikely then some "root"
      else match subtags.dropLast with
        | [] => some "root"
        | subtags => some ("_".intercalate subtags)

/-- A locale and all of its parents, the closest first. `fuel` bounds how many. [Locale_Inheritance/data-1] -/
def chain (p : Parents) (likely : Locale.LikelySubtags) : (fuel : Nat) → String → List String
  | 0, _ => []
  | fuel + 1, locale => locale :: match parent p likely locale with
    | some next => chain p likely fuel next
    | none => []

/-- Where a value is looked for that belongs to a region more than to a language (`#Region_Priority_Inheritance`): the locale as it is, the same without its variants, the region alone, and the
world. The region is that of the key `rg`, or the one of the identifier, or its likely one. A script that is the likely one is left out, as it is in the names of the data. [Region_Priority_Inheritance/data-1; Region_Priority_Inheritance/data-2] -/
def regionChain (likely : Locale.LikelySubtags) (id : Locale.LanguageId) (override : Option String) : List String :=
  let region := override <|> id.region <|> (Locale.addLikely likely id).bind (·.region)
  let id := { id with region }
  let isLikely := (Locale.addLikely likely { id with script := none }).any fun full => full.script == id.script
  let id := if isLikely then { id with script := none } else id
  (([fileName id, fileName { id with variants := [] }] ++ (region.map (·.toUpper)).toList) ++ ["001"]).eraseDups

/-! ## The search -/

/-- What the lookup of a value needs of a release. -/
structure Source where
  document : String → Option Element
  parents : Parents
  likely : Locale.LikelySubtags
  /-- The forms of a locale, by its name in the data. -/
  forms : String → Forms

/-- The locales that are asked for the value at a path, the closest first: a locale and its parents. -/
def Source.asked (d : Source) (locale : String) (path : Path) : List String := match d.parents.apart locale path with
  | some other => locale :: chain d.parents d.likely 15 other
  | none => chain d.parents d.likely 16 locale

/-- A step as an alias writes it: `dayPeriodWidth[@type='wide']`. -/
def readStep (s : String) : Step :=
  match s.splitOn "[" with
  | [] => { name := s }
  | name :: attributes =>
    let read (a : String) : Option (String × String) := match (replaceAll a "]" "").splitOn "=" with
      | [name, value] => some ((name.drop 1).toString, replaceAll (replaceAll value "'" "") "\"" "")
      | _ => none
    { name, key := (attributes.filterMap read).mergeSort fun a b => a.1 ≤ b.1 }

/-- A path relative to another one, as an alias writes it: `..` leads up. -/
def resolve (at_ : Path) (relative : String) : Path :=
  (relative.splitOn "/").foldl (fun path s => if s == ".." then path.dropLast else path ++ [readStep s]) at_

/-- The path that an alias of `root` sends a search to: the first element on the way that has nothing but an alias. -/
def aliased (e : Element) (gone : Path) : (rest : Path) → Option Path
  | [] => none
  | s :: rest => match e.children.find? s.fits with
    | none => none
    | some child => match (child.all "alias").head? with
      | some a => (a.attribute? "path").map fun path => resolve (gone ++ [s]) path ++ rest
      | none => aliased child (gone ++ [s]) rest

/-- A value that says that there is none, whatever the parents have (`#Lookup`, "Empty Override"). -/
def noValue : String := "∅∅∅"

/-- What an element has while data are collected, for a value that is the inherited one (`#Inheritance_Marker`): the same as no element. -/
def inheritedValue : String := "↑↑↑"

/-- The element at a path that has a value of its own. -/
def Element.own? (e : Element) (path : Path) : Option Element := (e.find? path).filter fun found => found.text != inheritedValue

/-- The first element that one of some locales has at a path, by itself or by lateral inheritance. -/
def firstIn (d : Source) (path : Path) : List String → Option Element
  | [] => none
  | locale :: locales => match d.document s!"main/{locale}" with
    | none => firstIn d path locales
    | some root => match (laterals (d.forms locale) path).findSome? root.own? with
      | some e => some e
      | none => firstIn d path locales

/-- The element that a locale has at a path below `ldml`, by inheritance. `root` is asked last, and an alias there begins the search again.
`fuel` bounds how many aliases one search follows. [months_days_quarters_eras/prose-5/1 to 3] -/
def Source.element? (d : Source) (locale : String) : (fuel : Nat) → Path → Option Element
  | 0, _ => none
  | fuel + 1, path =>
    let locales := d.asked locale path
    match firstIn d path (locales.filter (· != "root")) with
    | some e => some e
    | none => match d.document "main/root" with
      | none => none
      | some root => match (laterals (d.forms "root") path).findSome? fun path => (aliased root [] path) with
        | some path => d.element? locale fuel path
        | none => (laterals (d.forms "root") path).findSome? root.find?

/-- The elements that a locale has in the one at a path, its own first and then those that it inherits; one that is there twice counts the first
time. Lateral inheritance is about one element, and not about the list. `sorted` puts those of one document into an order, and without `withRoot` what
only `root` has is left out. -/
def Source.children (d : Source) (locale : String) : (fuel : Nat) → Path → (sorted : List Element → List Element := id) → (withRoot : Bool := true) → List Element
  | 0, _, _, _ => []
  | fuel + 1, path, sorted, withRoot =>
    let locales := (d.asked locale path).filter (· != "root")
    let own := locales.flatMap fun locale => match (d.document s!"main/{locale}").bind (·.find? path) with
      | some e => sorted (e.children.filter (·.text != inheritedValue))
      | none => []
    let last := match d.document "main/root" with
      | none => []
      | some root => match aliased root [] path with
        | some path => d.children locale fuel path sorted withRoot
        | none => if withRoot then ((root.find? path).map (sorted ·.children)).getD [] else []
    (own ++ last).foldl (init := (#[], (∅ : Std.HashSet (String × List (String × String))))) (fun (all, seen) e =>
      if seen.contains (e.name, e.key) then (all, seen) else (all.push e, seen.insert (e.name, e.key))) |>.1.toList

/-- The text that a locale has at a path. -/
def Source.text? (d : Source) (locale : String) (path : Path) : Option String :=
  match d.element? locale 16 path with
  | some e => if e.text == noValue then none else some e.text
  | none => none

/-- The text that a locale or one of its parents has at exactly this path, without lateral inheritance; `withRoot` says whether `root` is one of them. -/
def Source.exactText? (d : Source) (locale : String) (path : Path) (withRoot : Bool := true) : Option String :=
  ((d.asked locale path).filter fun locale => withRoot || locale != "root").findSome? fun locale => ((d.document s!"main/{locale}").bind (·.own? path)).map (·.text)

end Intl.Data
