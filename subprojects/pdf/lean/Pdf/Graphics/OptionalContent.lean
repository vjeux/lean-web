import Pdf.Document
import Pdf.Gen.Graphics
import Pdf.Reach

/-!
# Optional content (ISO 32000-2, 8.11)

Parts of a page can belong to groups that a reader switches on and off (8.1, 0x5b1835ac). Which of them are on when a document opens follows
from its default configuration, and from there on whoever looks at it decides.
-/

namespace Pdf

/-- A group by its object: nothing else says which one is meant (0xa44f45f1, 0xe899bee7). -/
abbrev Group := Nat × Nat

/-- The state of each group, on or off (0x793397ce). -/
abbrev GroupStates := List (Group × Bool)

namespace OptionalContent

/-- The groups that an array has. What is null, or leads nowhere, is none (table 97, 0xa8c70af4). -/
def groups (place : Place) (object : Option Object) : List Group :=
  match object.map place.follow with
  | some (.array items) => items.filterMap fun item => if place.follow item matches .dictionary _ then place.identifier? item else none
  | _ => []

def names (place : Place) (object : Option Object) : List String :=
  match object.map place.follow with
  | some (.name name) => [name]
  | some (.array items) => items.filterMap fun item => match place.follow item with | .name name => some name | _ => none
  | _ => []

/-- The dictionary with all groups of a document and its configurations (8.11.4.2, 0x8f2be78e). Without it nothing in the document is
optional (0x3a2e6ecb). -/
def properties? (place : Place) (catalog : Dictionary) : Option Dictionary :=
  ((place.find? catalog "OCProperties").map place.follow).map Object.entries

/-- All groups of a document (table 98, 0x4dd2f61d). -/
def all (place : Place) (properties : Dictionary) : List Group := groups place (place.find? properties "OCGs")

/-- The value of an entry of a configuration (8.11.4.3, 0xbf7e0631). Two of them hold for every configuration that lacks them (table 99:
0x1b332ea9, 0x61e9f35a). -/
def setting? (place : Place) (properties configuration : Dictionary) (entry : Pdf.Entry) : Option Object :=
  let own := entry.own? place configuration
  let isShared := [Gen.OptionalContentConfiguration.Order.key, Gen.OptionalContentConfiguration.RBGroups.key].contains entry.key
  match own, isShared with
  | none, true => (((place.find? properties "D").map place.follow).map Object.entries).bind (entry.own? place)
  | _, _ => Gen.OptionalContentConfiguration.get place configuration entry

/-- The states that a configuration gives to the groups (8.11.4.5: 0xed09881d, 0x758d487e, 0x3629c30a, 0x800813a6; 8.11.2.1, 0x770c6cfc):
first all on or all off, or as they were (table 99: 0xc474c723, 0x624c9a1b, 0x740411fc), and then those that it lists (0xd2626e8a,
0xe2804c9c, 0xc65535c0). In the default one all are on at first (0xfa00db24). -/
def applied (place : Place) (properties configuration : Dictionary) (before : GroupStates) : GroupStates :=
  let get := setting? place properties configuration
  let base := (names place (get Gen.OptionalContentConfiguration.BaseState)).headD "ON"
  let (on, off) := (groups place (get Gen.OptionalContentConfiguration.ON), groups place (get Gen.OptionalContentConfiguration.OFF))
  (all place properties).map fun group =>
    let first := if base == "OFF" then false else if base == "Unchanged" then (before.lookup group).getD true else true
    (group, if on.contains group then true else if off.contains group then false else first)

/-- The states when a document opens. Table 99, 0xdce0a0de. -/
def initial (place : Place) (properties : Dictionary) : GroupStates :=
  applied place properties (((place.find? properties "D").map place.follow).map Object.entries |>.getD []) []

/-! ## What the outside says (8.11.4.4) -/

/-- For what a page is shown (0x8a822616; table 101, 0x74281e3b). -/
inductive Occasion where
  | view
  | print
  | export
deriving Repr, DecidableEq

def Occasion.name : Occasion → String
  | .view => "View"
  | .print => "Print"
  | .export => "Export"

/-- What is known of whoever looks at the document. -/
structure Surroundings where
  /-- 1 where a point is a point. -/
  zoom : Rat := 1
  /-- The language of the program as a tag: `en-US`. -/
  language : String := ""
  /-- Names of the person, by the types of table 100: `Ind`, `Ttl` and `Org` (0xb8204840, 0xc6225a4d). -/
  user : List (String × String) := []

/-- The language of a tag without all else that it says, such as `en` of `en-US`. Tags are compared without regard to case (14.9.2.2). -/
def primaryOf (tag : String) : String := ((tag.splitOn "-").headD "").toLower

/-- What one category of a group's usage says of its state (0x4b4b4fc3, 0x57ddaa24; table 100), if it says something. `others` are the
groups of the same list with their usage: a language that fits only in part counts where none of them fits exactly, with all that its tag says. A
language counts here only where a group says it (14.9.2.2, 0x98b68eb9). -/
def recommended? (place : Place) (surroundings : Surroundings) (usage : Dictionary) (others : List Dictionary) (category : String)
    : Option Bool :=
  let entries (usage : Dictionary) (key : String) := ((place.find? usage key).map place.follow).map Object.entries
  let state (entries : Dictionary) (key : String) := match (place.find? entries key).map place.follow with
    | some (.name name) => some (name == "ON")
    | _ => none
  let string (entries : Dictionary) (key : String) := match (place.find? entries key).map place.follow with
    | some (.string bytes) => some (textOf bytes)
    | _ => none
  match category, entries usage category with
  | _, none => none
  -- 0xb3667b4b, 0x20c0b00d
  | "View", some own => state own "ViewState"
  -- 0xbc9235a0, 0xb970fc32, 0xed169016
  | "Print", some own => state own "PrintState"
  -- 0x55712e4f, 0xa043e514
  | "Export", some own => state own "ExportState"
  -- 0xb8acb74e; table 100: 0x0e819a87, 0x7fe07383, 0x14ac3802
  | "Zoom", some own =>
    let number (key : String) := ((place.find? own key).map place.follow).bind Object.number?
    some ((number "min").all (· ≤ surroundings.zoom) && (number "max").all (surroundings.zoom < ·))
  -- 0x34e5310d, 0x4e5acd01; table 100, 0x31d5221e
  | "User", some own =>
    let types := names place (place.find? own "Type")
    let wanted := match (place.find? own "Name").map place.follow with
      | some (.string bytes) => [textOf bytes]
      | some (.array items) => items.filterMap fun item => match place.follow item with | .string bytes => some (textOf bytes) | _ => none
      | _ => []
    some (surroundings.user.any fun (type, name) => types.contains type && wanted.contains name)
  -- 0xe688650a, 0x51b09443, 0x54784883, 0x81511775; table 100: 0x578f57dc, 0xdc7b8762, 0x403083ec
  | "Language", some own =>
    let of (usage : Dictionary) := (entries usage "Language").bind (string · "Lang")
    let isExact (usage : Dictionary) := (of usage).map String.toLower == some surroundings.language.toLower
    if others.any isExact then some (isExact usage)
    else some ((of usage).map primaryOf == some (primaryOf surroundings.language) && state own "Preferred" == some true)
  | _, _ => none

/-- The states after the usage of the groups is asked, for each dictionary of `AS` with this occasion (0x1ea3ef8b, 0xe239f9c0, 0xf4696bd0,
0x333255ee, 0xf0dae81c; table 99, 0x9fc8211f; 8.11.4.5: 0xb5bd66e5, 0xea5258b3, 0xb005689b, 0x29d870c2). A group of its list (0x14e9b580;
table 101: 0x1d3e3c7f, 0x6840f11f) is on if all of its categories say so (0x36f6447b, 0xb967695a; table 101, 0xac019d27), also where several
dictionaries have it (0xa4619d32, 0x77b7fa3e). A group about which nobody says anything stays as it is. Table 100: 0x2b9d97df, 0x31306c29,
0x4c7fedf8, 0x2ef7c4ca. -/
def adjusted (place : Place) (properties configuration : Dictionary) (occasion : Occasion) (surroundings : Surroundings)
    (before : GroupStates) : GroupStates :=
  let applications := match (setting? place properties configuration Gen.OptionalContentConfiguration.AS).map place.follow with
    | some (.array items) => items.map fun item => (place.follow item).entries
    | _ => []
  let usage (group : Group) : Dictionary :=
    (((Gen.OptionalContentGroup.get place (place.objects.getD group .null).entries Gen.OptionalContentGroup.Usage).map place.follow).map
        Object.entries).getD []
  let said := applications.flatMap fun application =>
    if names place (Gen.UsageApplication.get place application Gen.UsageApplication.Event) != [occasion.name] then []
    else
      let own := groups place (Gen.UsageApplication.get place application Gen.UsageApplication.OCGs)
      let categories := names place (Gen.UsageApplication.get place application Gen.UsageApplication.Category)
      own.flatMap fun group => categories.filterMap fun category =>
        (recommended? place surroundings (usage group) (own.map usage) category).map (group, ·)
  before.map fun (group, isOn) =>
    let own := (said.filter (·.1 == group)).map (·.2)
    (group, if own.isEmpty then isOn else own.all id)

/-- One group is switched by hand (0xb346c8bc). Of the groups of a list in `RBGroups` no two are on (table 99: 0xe321987c, 0xb4c1c0c1,
0x747a1162). -/
def switched (place : Place) (properties configuration : Dictionary) (group : Group) (isOn : Bool) (before : GroupStates) : GroupStates :=
  let lists := match (setting? place properties configuration Gen.OptionalContentConfiguration.RBGroups).map place.follow with
    | some (.array items) => items.map fun item => groups place (some item)
    | _ => []
  let others := if isOn then (lists.filter (·.contains group)).flatten.filter (· != group) else []
  before.map fun (one, was) => (one, if one == group then isOn else if others.contains one then false else was)

/-! ## What a user is shown (8.11.4.3) -/

/-- The list of groups for whoever switches them (table 99, `Order`). -/
inductive Entry where
  /-- A group by its name, and whether nobody can switch it (0xa6ee556f). -/
  | group (group : Group) (name : String) (isLocked : Bool)
  /-- Groups that belong together: under a text that is only one (0xe76a4903), or in the group before it (0x6e639319). -/
  | list (label : Option String) (entries : List Entry)

/-- The list that a configuration has, in its order (0xc64a101d, 0xd22ebcae): a group that is not in it is not shown (0x84ff6406).
`isLocked` and `isListed` are those of `presented`. -/
def listed (place : Place) (limits : Limits) (isLocked isListed : Group → Bool) (items : List Object) : Except Stop (List Entry) :=
  let step (_ : Unit) (item : Object) : Except Stop (Step Unit Entry) := .ok <| match place.follow item with
    | .array (first :: rest) => match place.follow first with
      | .string label => .around (rest.map ((), ·)) (.list (some (textOf label)))
      | _ => .around ((first :: rest).map ((), ·)) (.list none)
    | .dictionary entries => match (place.identifier? item).filter isListed with
      | some group =>
        let name := match Gen.OptionalContentGroup.get place entries Gen.OptionalContentGroup.Name with
          | some (.string bytes) => textOf bytes
          | _ => ""
        .single (.group group name (isLocked group))
      | none => .nothing
    | _ => .nothing
  place.nested limits "lists of groups" .copied step (items.map ((), ·))

/-- The groups that a configuration locks (table 99, 0xa6ee556f). -/
def locked (place : Place) (properties configuration : Dictionary) : List Group :=
  groups place (setting? place properties configuration Gen.OptionalContentConfiguration.Locked)

/-- What a user sees of a configuration (table 99, `Order`, `ListMode` and `Locked`): the groups in their order, all of them (0x9f56cfc4) or
only those that a page has which can be seen just now (0x06e3e8bd, 0x202b2c55), and which of them can't be switched. -/
def presented (place : Place) (properties configuration : Dictionary) (isOnVisiblePage : Group → Bool) (limits : Limits := {})
    : Except Stop (List Entry) :=
  let get := setting? place properties configuration
  let all := match get Gen.OptionalContentConfiguration.Order with | some (.array items) => items | _ => []
  let isListed := if names place (get Gen.OptionalContentConfiguration.ListMode) == ["VisiblePages"] then isOnVisiblePage else fun _ => true
  listed place limits (locked place properties configuration).contains isListed all

/-- A user switches a group: one that is locked stays as it is (0x046c5040). Scripts and actions can switch that, too (0x26ee7f9e), which
`switched` does. -/
def switchedByUser (place : Place) (properties configuration : Dictionary) (group : Group) (isOn : Bool) (before : GroupStates)
    : GroupStates :=
  if (locked place properties configuration).contains group then before else switched place properties configuration group isOn before

/-- What is known of a group beside its state (table 100): who made it and what kind of thing it has, with all else that they have left
there (`CreatorInfo`: 0xa1c1baa8, 0xe8255f5f, 0x6e4ee6a0, 0x2b889ef1), and which part of every page it is, such as `HF` for a line at the
head or the foot (0x64c638e9, 0x2ef7c4ca). None of it has to do with what is seen. -/
structure GroupFacts where
  creator : Option String
  subtype : String
  others : Dictionary
  pagePart : String

def factsOf (place : Place) (group : Group) : GroupFacts :=
  let entries := (place.objects.getD group .null).entries
  let usage := ((Gen.OptionalContentGroup.get place entries Gen.OptionalContentGroup.Usage).map Object.entries).getD []
  let part (entry : Pdf.Entry) : Dictionary := ((Gen.OptionalContentUsage.get place usage entry).map Object.entries).getD []
  let (info, element) := (part Gen.OptionalContentUsage.CreatorInfo, part Gen.OptionalContentUsage.PageElement)
  let name (own : Dictionary) : String := (names place (place.find? own "Subtype")).headD ""
  { creator := match (place.find? info "Creator").map place.follow with | some (.string bytes) => some (textOf bytes) | _ => none
    subtype := name info, others := info.filter fun (key, _) => !["Creator", "Subtype"].contains key, pagePart := name element }

/-- Which program has made a configuration (table 99, 0xf1664251). -/
def creatorOf? (place : Place) (configuration : Dictionary) : Option String :=
  match Gen.OptionalContentConfiguration.get place configuration Gen.OptionalContentConfiguration.Creator with
  | some (.string bytes) => some (textOf bytes)
  | _ => none

/-- All configurations of a document, each with its name (table 98: 0xab44d2cc, 0x544aebde; table 99, 0x089c9ddc): the one that it opens
with, and others that a user can choose. -/
def configurations (place : Place) (properties : Dictionary) : List (String × Dictionary) :=
  let get := Gen.OptionalContentProperties.get place properties
  let others := match get Gen.OptionalContentProperties.Configs with
    | some (.array items) => items.map fun item => (place.follow item).entries
    | _ => []
  (((get Gen.OptionalContentProperties.D).map Object.entries).getD [] :: others).map fun own =>
    (match Gen.OptionalContentConfiguration.get place own Gen.OptionalContentConfiguration.Name with
      | some (.string bytes) => textOf bytes
      | _ => "", own)

/-- The groups that an object names which makes content optional (8.11.2, 8.11.3): one itself, or those of a membership dictionary, in its
list and in its expression, whose first item is no group but an operator. -/
def namedIn (place : Place) (object : Object) : List Group :=
  let entries := (place.follow object).entries
  if (place.find? entries "Type").map place.follow == some (.name "OCMD") then
    let own := place.find? entries "OCGs"
    let single := match own.map place.follow with | some (.dictionary _) => (own.bind place.identifier?).toList | _ => groups place own
    -- A group is a dictionary, and nothing is looked for in it.
    let inExpression := (place.find? entries "VE").toList.flatMap fun object =>
      (place.visit (fun _ _ _ => none) [((), object)]).filterMap fun (_, one) => match place.follow one with
        | .dictionary _ => place.identifier? one
        | _ => none
    single ++ inExpression
  else (place.identifier? object).toList

/-! ## Whether something is seen (8.11.2, 8.11.3) -/

/-- A visibility expression without the groups that don't count (8.11.2.3: 0x6288f2f1, 0x8217b606): what is left of it, or nothing where no group is left.
An operator whose operands are all gone is gone itself. -/
def counting (place : Place) (counts : Group → Bool) : (depth : Nat) → Object → Except Stop (Option Object)
  | 0, _ => .error (.limit "visibility expressions in each other")
  | depth + 1, object =>
    match place.follow object with
    | .array (operator :: operands) => do
      if operands.isEmpty then return some object
      let left ← operands.filterMapM (counting place counts depth)
      return if left.isEmpty then none else some (.array (operator :: left))
    | .dictionary _ => match place.identifier? object with
      | some group => return if counts group then some object else none
      | none => return some object
    | _ => return some object

/-- A visibility expression (0xbc7cf49e, 0x8a94dc4a, 0x7da0a17c, 0xbcec1069, 0x8d9819c9): the groups that it names, by their states. -/
def expression (place : Place) (isOn : Group → Bool) : (depth : Nat) → Object → Except Stop Bool
  | 0, _ => .error (.limit "visibility expressions in each other")
  | depth + 1, object =>
    match place.follow object with
    | .array (operator :: operands) => do
      let values ← operands.mapM (expression place isOn depth)
      match place.follow operator, values with
      | .name "Not", [value] => return !value
      | .name "And", _ :: _ => return values.all id
      | .name "Or", _ :: _ => return values.any id
      | _, _ => .error (.wrong ⟨0, .optionalContent⟩)
    | .dictionary _ => match place.identifier? object with
      | some group => return isOn group
      | none => .error (.wrong ⟨0, .optionalContent⟩)
    | _ => .error (.wrong ⟨0, .optionalContent⟩)

/-- Whether a group counts for what is seen in a configuration (8.11.2.3: 0x3a495a4a, 0x6288f2f1, 0x8217b606; table 99: 0xddbf3d04, 0x3058737c): one of its
intents has to be one of the configuration's. -/
def countsIn (place : Place) (properties configuration : Dictionary) (group : Group) : Bool :=
  let wanted := names place (setting? place properties configuration Gen.OptionalContentConfiguration.Intent)
  let own := names place (Gen.OptionalContentGroup.get place (place.objects.getD group .null).entries Gen.OptionalContentGroup.Intent)
  wanted.contains "All" || own.any fun intent => wanted.contains intent || intent == "All" && !wanted.isEmpty

/-- Whether content that belongs to a group or to a membership dictionary is seen in a configuration (0x7dcff193, 0xac596e94; 8.11.3.2, 0x73bb827d;
8.11.3.3, 0x4ba568aa). `VE` comes before `OCGs` and `P` (0x3f63b434), and without any group that counts neither says anything (table 97: 0x976ec07e,
0x5817ab64). An annotation has to be allowed by its flags as well (8.11.3.3, 0x23004b9e). -/
def isVisible (place : Place) (properties configuration : Dictionary) (states : GroupStates) (object : Object) (limits : Limits := {})
    : Except Stop Bool := do
  let entries := (place.follow object).entries
  let counts := countsIn place properties configuration
  let isOn (group : Group) : Bool := !counts group || (states.lookup group).getD true
  match (place.find? entries "Type").map place.follow with
  | some (.name "OCMD") =>
    let get := Gen.OptionalContentMembership.get place entries
    match get Gen.OptionalContentMembership.VE with
    | some object => match ← counting place counts limits.depth object with
      | some left => expression place isOn limits.depth left
      | none => return true
    | none =>
      let own := match (place.find? entries "OCGs").map place.follow with
        | some (.dictionary _) => ((place.find? entries "OCGs").bind place.identifier?).toList
        | object => groups place object
      let own := (own.filter counts).map isOn
      if own.isEmpty then return true
      -- 0xcf56775f, 0xe5b060ed
      match names place (get Gen.OptionalContentMembership.P) with
      | ["AllOn"] => return own.all id
      | ["AnyOff"] => return own.any (!·)
      | ["AllOff"] => return own.all (!·)
      | _ => return own.any id
  | _ => match place.identifier? object with
    -- Only a group that the document lists makes anything optional (8.11.3.2).
    | some group => return !(all place properties).contains group || isOn group
    | none => return true

end OptionalContent

end Pdf
