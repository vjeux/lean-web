import Pdf.Graphics.OptionalContent
import Pdf.Profile

/-!
# Optional content in the viewers of browsers (ISO 32000-2, 8.11)

Each of the two viewers has a way of its own to say what is seen, and both leave something of the text aside: PDFium goes by the usage of a group first and by
the first configuration that is for looking at, and pdf.js knows no intents. Neither asks for the language, the size or the person. Here are both ways, as the
viewers showed them for the cases in `tests/profiles/iso32000-2/` and as their sources say it (`CPDF_OCContext`; `OptionalContentConfig` and
`parseMarkedContentProps`), and the rule for what a profile does (`docs/spec-issues/pdf-optional-content-in-viewers.md`).
-/

namespace Pdf.OptionalContent

/-- A dictionary in an entry. -/
private def part? (place : Place) (entries : Dictionary) (key : String) : Option Dictionary :=
  match (place.find? entries key).map place.follow with | some (.dictionary own) => some own | _ => none

/-- What the usage of a group says of its own state for an occasion, `ViewState` or `PrintState`, if it says anything: all but `OFF` is on. -/
def usageState? (place : Place) (group : Group) (occasion : Occasion) : Option Bool := do
  let usage ← part? place (place.objects.getD group .null).entries "Usage"
  let own ← part? place usage occasion.name
  return (← (place.find? own (occasion.name ++ "State")).map place.follow) != .name "OFF"

/-- The state that a configuration gives to a group without any other before it. -/
private def stateIn (place : Place) (configuration : Dictionary) (group : Group) : Bool :=
  let has (key : String) : Bool := (groups place (place.find? configuration key)).contains group
  !has "OFF" && (has "ON" || names place (place.find? configuration "BaseState") != ["OFF"])

private def byDefault (place : Place) (properties : Dictionary) : Dictionary := (part? place properties "D").getD []

/-! ## Chromium -/

/-- Whether a group is on in Chromium's viewer. One whose intents are others than `View` is, and one that the document doesn't list. Otherwise its usage says it,
whatever a configuration says and without any `AS`; and then a configuration: the first of `Configs` that has the intent `View` itself, or else `D`. Nobody can
switch a group. -/
def isOnInChromium (place : Place) (properties : Dictionary) (occasion : Occasion) (group : Group) : Bool :=
  let isForViewing (intents : List String) : Bool := intents.contains "All" || intents.contains "View"
  let intents := match place.find? (place.objects.getD group .null).entries "Intent" with | none => ["View"] | object => names place object
  if !isForViewing intents then true
  else match usageState? place group occasion <|> usageState? place group .view with
    | some isOn => isOn
    | none =>
      if !(all place properties).contains group then true
      else
        let others := (configurations place properties).drop 1
        let chosen := others.find? fun (_, own) => isForViewing (names place (place.find? own "Intent"))
        stateIn place ((chosen.map (·.2)).getD (byDefault place properties)) group

/-- A visibility expression in Chromium's viewer. One that is none is false, and so is an operand that is none. `Not` looks at its first operand only. -/
def expressionInChromium (place : Place) (isOn : Group → Bool) : (depth : Nat) → Object → Bool
  | 0, _ => false
  | depth + 1, object =>
    let value? (one : Object) : Option Bool := match place.follow one with
      | .dictionary _ => some (((place.identifier? one).map isOn).getD true)
      | .array _ => some (expressionInChromium place isOn depth one)
      | _ => none
    match place.follow object with
    | .array (operator :: operands) => match place.follow operator, operands with
      | .name "Not", one :: _ => (value? one) == some false
      | .name "And", _ :: _ => operands.all (value? · == some true)
      | .name "Or", _ :: _ => operands.any (value? · == some true)
      | _, _ => false
    | _ => false

/-- Whether content is seen in Chromium's viewer that belongs to a group or to a membership dictionary. For a single group `P` says nothing. -/
def isSeenInChromium (place : Place) (properties : Dictionary) (occasion : Occasion) (object : Object) : Bool :=
  let isOn := isOnInChromium place properties occasion
  let entries := (place.follow object).entries
  let single (object : Option Object) : Bool := ((object.bind place.identifier?).map isOn).getD true
  if [[], ["OCG"]].contains (names place (place.find? entries "Type")) then single (some object)
  else match (place.find? entries "VE").map place.follow, (place.find? entries "OCGs").map place.follow with
    | some (.array items), _ => expressionInChromium place isOn 33 (.array items)
    | _, some (.dictionary _) => single (place.find? entries "OCGs")
    | _, own =>
      let states := (groups place own).map isOn
      states.isEmpty || match names place (place.find? entries "P") with
        | ["AllOn"] => states.all id
        | ["AllOff"] => states.all (!·)
        | ["AnyOff"] => states.any (!·)
        | [] | ["AnyOn"] => states.any id
        | _ => false

/-! ## Firefox -/

/-- Whether a group is on in Firefox's viewer: as somebody has switched it, and otherwise as the default configuration says, but never where its usage is `OFF`. -/
def isOnInFirefox (place : Place) (properties : Dictionary) (occasion : Occasion) (byHand : GroupStates) (group : Group) : Bool :=
  let isAllowed := occasion = .export || (usageState? place group occasion).getD true
  (byHand.lookup group).getD (stateIn place (byDefault place properties) group && isAllowed)

/-- A visibility expression in Firefox's viewer. What is no expression says nothing, so that all is seen, and an operand that is no group of the document ends it
in the same way. `Not` looks at its first operand only. -/
def expressionInFirefox (place : Place) (state? : Group → Option Bool) : (depth : Nat) → Object → Bool
  | 0, _ => true
  | depth + 1, object => match place.follow object with
    | .array (operator :: operands) =>
      let values : List (Option Bool) := operands.filterMap fun one => match place.follow one with
        | .array _ => some (some (expressionInFirefox place state? depth one))
        | _ => (place.identifier? one).map state?
      match place.follow operator, values with
      | .name "Not", one :: _ => one != some true
      | .name "And", _ :: _ => values.find? (· != some true) != some (some false)
      | .name "Or", _ :: _ => values.any (· != some false)
      | _, _ => true
    | _ => true

/-- Whether content is seen in Firefox's viewer that belongs to a group or to a membership dictionary. A group that the document doesn't list makes everything seen
that names it before another one has settled it. -/
def isSeenInFirefox (place : Place) (properties : Dictionary) (occasion : Occasion) (byHand : GroupStates) (object : Object) : Bool :=
  let listed := all place properties
  let state? (group : Group) : Option Bool := if listed.contains group then some (isOnInFirefox place properties occasion byHand group) else none
  let entries := (place.follow object).entries
  let isExpression (object : Object) : Bool := match place.follow object with
    | .array (operator :: _ :: _) => [.name "And", .name "Or", .name "Not"].contains (place.follow operator)
    | _ => false
  let ofPolicy (own : List (Option Bool)) : Bool := match names place (place.find? entries "P") with
    | ["AllOn"] => own.find? (· != some true) != some (some false)
    | ["AllOff"] => own.find? (· != some false) != some (some true)
    | ["AnyOff"] => own.any (· != some true)
    | [] | ["AnyOn"] => own.any (· != some false)
    | _ => true
  match names place (place.find? entries "Type"), (place.find? entries "VE").filter isExpression, (place.find? entries "OCGs").map place.follow with
  | ["OCG"], _, _ => (((place.identifier? object).bind state?).getD true)
  | ["OCMD"], some own, _ => listed.isEmpty || expressionInFirefox place state? 10 own
  | ["OCMD"], none, some (.array items) => listed.isEmpty || ofPolicy (items.map fun item => (place.identifier? item).bind state?)
  | ["OCMD"], none, some (.dictionary _) => listed.isEmpty || ofPolicy [((place.find? entries "OCGs").bind place.identifier?).bind state?]
  | _, _, _ => true

/-! ## Everybody -/

/-- With what the optional content of a document is looked at. -/
structure Viewing where
  properties : Dictionary
  /-- The configuration that holds. -/
  configuration : Dictionary
  occasion : Occasion := .view
  /-- The states of all groups by the text, with those that somebody has switched. -/
  states : GroupStates
  byHand : GroupStates := []
  /-- Somebody has chosen another configuration, or has said who looks at the document and how. No viewer can do either, and then the text alone says what is
  seen. -/
  isOfText : Bool := false

/-- Whether content is seen that belongs to a group or to a membership dictionary, by who shows it. Where both viewers come to the same, everybody does, by the rule
at the head of `DIFFERENCES.md`, and otherwise `standard` goes by the text. An expression that is none is refused there. -/
def isSeen (place : Place) (viewing : Viewing) (profile : Profile) (object : Object) (limits : Limits := {}) : Except Stop Bool :=
  let inChromium := isSeenInChromium place viewing.properties viewing.occasion object
  let inFirefox := isSeenInFirefox place viewing.properties viewing.occasion viewing.byHand object
  match profile with
  | .chromium => .ok inChromium
  | .firefox => .ok inFirefox
  | .standard => (isVisible place viewing.properties viewing.configuration viewing.states object limits).map fun own =>
    if !viewing.isOfText && inChromium == inFirefox then inChromium else own

/-- The states of all groups as a profile has them, for what somebody does to them next. -/
def Viewing.statesIn (place : Place) (viewing : Viewing) (profile : Profile) : GroupStates := (all place viewing.properties).map fun group =>
  let inChromium := isOnInChromium place viewing.properties viewing.occasion group
  let inFirefox := isOnInFirefox place viewing.properties viewing.occasion viewing.byHand group
  (group, match profile with
    | .chromium => inChromium
    | .firefox => inFirefox
    | .standard => if !viewing.isOfText && inChromium == inFirefox then inChromium else (viewing.states.lookup group).getD true)

end Pdf.OptionalContent
