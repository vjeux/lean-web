import Intl.Dates.Generator

/-!
# The pattern for a request as ICU finds it

V8, SpiderMonkey and JavaScriptCore have the patterns for requests from ICU, whose `DateTimePatternGenerator` finds them by other rules than UTS #35 (`docs/spec-issues/uts35-as-icu-finds-it.md`). Nothing here is from a sentence of the text, and no mark names it. Each definition names its function and its lines in
`dtptngen.cpp` of ICU 78.3, and two numbers are of `dtptngen_impl.h`:

* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/dtptngen.cpp
* https://github.com/unicode-org/icu/blob/21d1eb0f306e1141c10931e914dfc038c06121da/icu4c/source/i18n/dtptngen_impl.h
-/

namespace Intl.Dates

/-- A skeleton as it is matched: of two fields of a kind the last one counts, hours up to 12 have a period of the day, hours up to 24 have none, and a fraction behind minutes has seconds (`DateTimeMatcher::set`, lines 2333 to 2422). -/
def Skeleton.wholeByIcu (s : Skeleton) : Skeleton :=
  let s := s.whole
  if (s.find .minute).isSome && (s.find .fraction).isSome && (s.find .second).isNone then s ++ [{ letter := 's', length := 1 }] else s

/-! ## How far two fields are from each other -/

/-- The letters of one kind by how much they differ from the first, in steps of 16. Hours up to 12 and up to 24 differ the most (`dtTypes`, lines 147 to 260). -/
def variant (letter : Char) : Nat :=
  if "YqLebKgAZOVXx".toList.contains letter then 1
  else if "ucv".toList.contains letter then 2
  else if "rB".toList.contains letter then 3
  else if letter == 'H' then 10
  else if letter == 'k' then 11
  else 0

/-- How wide a word is in the same table, where the letters for zones that aren't names have widths of their own. -/
def widthByIcu (f : Field) : Nat :=
  match f.letter with
  | 'Z' => if f.length < 4 then 1 else if f.length == 4 then 4 else 3
  | 'V' => if f.length == 1 then 3 else f.length + 2
  | 'X' | 'x' => if f.length == 1 then 1 else if f.length < 4 then 3 else 4
  | _ => widthOfWord f.length

/-- The place of a field on a scale, on which close ones can take each other's place: numbers above 0 and words below. 256 and 16 are `DT_NUMERIC` and `DT_DELTA` (lines 95 to 100 of `dtptngen_impl.h`), and `DateTimeMatcher::set` adds the length of a number. -/
def Field.scale (f : Field) : Int :=
  if f.isNumber then 256 + f.length + 16 * variant f.letter else -(256 + widthByIcu f + 16 * variant f.letter : Int)

/-- How far two fields are from each other: letter and width are one number, so that `zzzz` is nearer to `v` than to `vvvv` (`DateTimeMatcher::getDistance`, lines 2436 to 2462).

Asking shows that the two numbers are large enough, and not what they are: with any step from 5 and any number from 3 in the place of 256 no request in our lists of CLDR 48.2 has another pattern. Of the requests that have one with a smaller step or other widths, 3,435 were asked on Jan 1 2027, and V8 and
JavaScriptCore had the pattern by these numbers for each. -/
def distanceByIcu (a b : Field) : Nat := (a.scale - b.scale).natAbs

/-! ## Finding the closest one -/

/-- How an available pattern fits a request: each missing field is further away than all else, and each further one still more (`DateTimeMatcher::getDistance`, lines 2436 to 2462). -/
def matchByIcu (request : Skeleton) (a : Available) : Option Match :=
  let kinds := a.skeleton.filterMap (·.kind)
  if kinds.any fun k => (request.find k).isNone then none
  else
    let distance := (kinds.filterMap fun k => do some (distanceByIcu (← request.find k) (← a.skeleton.find k))).sum
    some { found := a, distance, missing := (request.filterMap (·.kind)).filter (!kinds.contains ·) }

/-- A set of fields as a number that is larger the later the last field is. -/
def weightOf (kinds : List Kind) : Nat := (kinds.map fun k => 2 ^ k.index).sum

/-- The closest pattern for a request: with the fewest missing fields, then the closest, then with those missing that come late, and then the first one (`getBestRaw`, lines 1637 to 1682). -/
def Generator.closestByIcu (g : Generator) (request : Skeleton) : Option Match :=
  let isBetter (a b : Match) : Bool :=
    if a.missing.length != b.missing.length then a.missing.length < b.missing.length
    else if a.distance != b.distance then a.distance < b.distance
    else weightOf b.missing < weightOf a.missing
  g.available.foldl (init := none) fun best a => match matchByIcu request a, best with
    | none, best => best
    | some m, none => some m
    | some m, some best => if isBetter m best then some m else some best

/-! ## Adjusting it and putting patterns together -/

/-- A pattern whose fields are as wide as a request has them. A period of the day is always that of the request, and a day of the week of one letter or two has three before it is compared (`adjustFieldTypes`, lines 1684 to 1804). -/
def adjustByIcu (widths : Widths) (request : Skeleton) (a : Available) : List Item :=
  a.items.map fun
    | .literal t => .literal t
    | .field f => match f.kind.bind fun k => (request.find k).map (k, ·) with
      | none => .field f
      | some (k, r) =>
        let wanted := if r.letter == 'E' && r.length < 3 then 3 else r.length
        let ofData := (a.skeleton.find k).filter fun _ => a.isNamed
        let keeps := !widths.has k || ofData.any fun s => s.length == wanted || f.isNumber != r.isNumber
        let isOfPattern := [.hour, .month, .weekday].contains k || k == .year && r.letter != 'Y'
        .field { letter := if isOfPattern then f.letter else r.letter, length := if keeps then f.length else wanted }

/-- The pattern for some fields of a date alone or of a time alone: a fraction is put behind the seconds, if the pattern has them, and then one more pattern for what else is missing, by what the data have for the last field of it. What this one lacks is left out, for the loop ends after it: it compares what
is missing with what it has just put down as missing. So an era, a month and a day of the week together have no month or no day of the week, and an hour with seconds has no fraction of them (`getBestAppending`, lines 1806 to 1861). -/
def Generator.partByIcu (g : Generator) (widths : Widths) (request : Skeleton) : List Item := match g.closestByIcu request with
  | none => []
  | some m =>
    let items := adjustByIcu widths request m.found
    let fraction := if m.missing.contains .second || (request.find .second).isNone || !m.missing.contains .fraction then none else request.find .fraction
    let items := fraction.elim items fun f => withFraction g.decimal f items
    let missing := if fraction.isSome then m.missing.filter (· != .fraction) else m.missing
    if missing.isEmpty then items
    else match g.closestByIcu (request.filter fun f => f.kind.any missing.contains) with
      | none => items
      | some more =>
        let found := missing.filter (!more.missing.contains ·)
        match found.foldl (fun last k => if last.all (·.index < k.index) then some k else last) none with
        | none => items
        | some last => match g.append (requestName last) <|> g.appendElse with
          | some pattern => fillPlaces pattern [('0', items), ('1', adjustByIcu widths request more.found), ('2', [.literal (g.nameOf last)])]
          | none => items

/-- The pattern for a request (`getBestPattern`, lines 1174 to 1246). The hours are as wide as they are asked for, as the engines want it, but for those that come from a pattern. -/
def Generator.bestByIcu (g : Generator) (request : Skeleton) (widths : Widths := { hours := true }) : List Item :=
  let request := request.wholeByIcu
  match g.closestByIcu request with
  | some { found, missing := [], .. } => adjustByIcu widths request found
  | _ =>
    let (date, time) := (request.filter fun f => f.kind.any (·.isOfDate), request.filter fun f => f.kind.any (!·.isOfDate))
    if time.isEmpty then g.partByIcu widths date else if date.isEmpty then g.partByIcu widths time else g.join date time (g.partByIcu widths date) (g.partByIcu widths time)

/-! ## The patterns of a locale in their order -/

/-- The fields that are a pattern of their own (`addCanonicalItems`). -/
def ownFields : List Char := ['G', 'y', 'Q', 'M', 'w', 'E', 'd', 'a', 'H', 'm', 's', 'S', 'v']

/-- What two skeletons have in common that differ in the width of numbers alone. -/
def Skeleton.base (s : Skeleton) : List (Nat × Char × Nat) :=
  (s.filterMap fun f => f.kind.map fun k => (k.index, f.letter, if f.isNumber then 0 else widthOfWord f.length)).mergeSort fun x y => x.1 ≤ y.1

/-- A skeleton by its places on the scale. -/
def Skeleton.scales (s : Skeleton) : List (Nat × Int) := (s.filterMap fun f => f.kind.map fun k => (k.index, f.scale)).mergeSort fun x y => x.1 ≤ y.1

/-- The letter of the first field of a pattern, in the order of the kinds. ICU has its patterns in lists by this letter, `A` to `Z` and then `a` to `z`. -/
def Available.first (a : Available) : Char :=
  ((a.skeleton.filterMap fun f => f.kind.map fun k => (k.index, f.letter)).mergeSort fun x y => x.1 ≤ y.1).head?.elim ' ' (·.2)

/-- The patterns that a request is answered from: each field alone, the times and dates of each length by the skeletons that they have, and those that the data have with a skeleton, those of a locale before those of its parents. Of the lengths only the first one counts of those that differ in the width of
numbers alone, and a pattern with a skeleton takes the place of one that has the same, with the skeleton that stands there already, whose day of the week can have three letters where its own has one. The lists come one after the other by their letter (`addICUPatterns`, lines 804 to 859;
`addPatternWithOptionalSkeleton`, 1540 to 1600; `PatternMap::add`, 2100 to 2176; `PatternMapIterator::next`, 2707 to 2739). -/
def inOrderOfIcu (styles named : List Available) : List Available :=
  let own := ownFields.map fun letter => let f : Field := { letter, length := 1 }; { skeleton := [f], items := [.field f] : Available }
  let all := (styles ++ named).foldl (init := own) fun all a =>
    let a := { a with skeleton := a.skeleton.wholeByIcu }
    if !a.isNamed && all.any fun b => b.skeleton.base == a.skeleton.base then all
    else match all.findIdx? fun b => b.skeleton.scales == a.skeleton.scales with
      | some i => match all[i]? with
        | some b => if b.isNamed then all else all.set i { a with skeleton := b.skeleton }
        | none => all
      | none => all ++ [a]
  all.mergeSort fun a b => decide (a.first ≤ b.first)

/-- The pattern for a request, by the text or as ICU and every engine has it. By the text the hours have the width of the data, and in the engines that of the request. -/
def Generator.best (g : Generator) (request : Skeleton) : List Item := if g.asIcu then g.bestByIcu request else g.bestByText request

end Intl.Dates
