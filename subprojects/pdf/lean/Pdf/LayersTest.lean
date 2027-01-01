import Pdf.EventsTest

/-!
# Which optional content is seen, by the text and by profile (ISO 32000-2, 8.11)
-/

namespace Pdf.LayersTest

open DocumentTest PageTest SessionTest

/-- A document with a page on which a row of squares can be seen or not, each by what one of these objects says, and with groups from the number 10 on. -/
def layers? (properties : Dictionary) (groups : List Dictionary) (content : List Object) : Option File :=
  let draws := String.join (content.mapIdx fun i _ => s!"/OC /O{i} BDC {10 * i} 0 10 10 re f EMC ")
  file? [("OCProperties", .dictionary ([("OCGs", .array ((List.range groups.length).map fun i => .reference (10 + i) 0))] ++ properties))]
    [("Resources", .dictionary [("Properties", .dictionary (content.mapIdx fun i object => (s!"O{i}", object)))])]
    (groups.map fun more => .dictionary ([("Type", name "OCG"), ("Name", DocumentTest.text "g")] ++ more)) ("1 0 0 rg " ++ draws)

/-- Which of the squares are seen while somebody has the document open. -/
def seenIn (session : Session) (count : Nat) (reading : Page.Reading) : Option (List Bool) :=
  (colorsAt session ((List.range count).map fun (i : Nat) => ((10 * i + 5 : Rat), 5)) reading).map (·.map (· == red))

/-- Which of the squares are seen, for a reading. -/
def seen (file : Option File) (count : Nat) (change : Page.Reading → Page.Reading := id) : Option (List Bool) :=
  file.bind fun file => seenIn { file } count (change SessionTest.viewer.reading)

def byProfile (file : Option File) (count : Nat) : Option (List (List Bool)) :=
  EventsTest.profiles.mapM fun profile => seen file count ({ · with profile })

def group (i : Nat) : Object := .reference (10 + i) 0
def says (operator : String) (operands : List Object) : Object := .array (name operator :: operands)
def membership (expression : Object) : Object := .dictionary [("Type", name "OCMD"), ("VE", expression)]
def design : Dictionary := [("Intent", name "Design")]
def off (groups : List Nat) : String × Object := ("OFF", .array (groups.map group))

/-- spec 070 FR12: a group whose intents are others than the configuration's has no effect (8.11.2.3), in an expression either, and where no group is left all
is seen. Of the groups `a` is off and for designing, and `b` off and for viewing. -/
def intents_leave_groups_out : Bool :=
  let all : List Object := [group 0, membership (says "Not" [group 0]), membership (says "Not" [group 1]),
    membership (says "Or" [group 0, group 1]), membership (says "And" [group 0, says "Not" [group 1]]),
    membership (says "Or" [group 1, says "Not" [says "And" [group 0, group 0]]])]
  -- Somebody says who looks at the page, so that only the text counts.
  let ofText (configuration : Dictionary) := seen (layers? [("D", .dictionary ([off [0, 1]] ++ configuration))] [design, []] all) 6
    ({ · with surroundings := some {} })
  ofText [] == some [true, true, true, false, true, false] && ofText [("Intent", .array [])] == some [true, true, true, true, true, true]
    && ofText [("Intent", name "All")] == some [false, true, true, false, false, true]

#guard intents_leave_groups_out

/-- spec 070 FR12: a language fits exactly with all that its tag says, whatever the case, and in part with its first part (8.11.4.4, 14.9.2.2). -/
def languages_fit_as_a_whole : Bool :=
  let of (tags : List String) (own : String) : Option (List Bool) :=
    let groups := tags.map fun tag => ([("Usage", .dictionary [("Language", .dictionary [("Lang", DocumentTest.text tag), ("Preferred", name "ON")])])] : Dictionary)
    let all := (List.range tags.length).map group
    let asks := ("AS", Object.array [.dictionary [("Event", name "View"), ("Category", .array [name "Language"]), ("OCGs", .array all)]])
    seen (layers? [("D", .dictionary [asks])] groups all) tags.length ({ · with surroundings := some { language := own } })
  of ["zh-Hant-TW", "zh-Hant-HK"] "zh-Hant-TW" == some [true, false] && of ["es-mx", "es"] "es-MX" == some [true, false]
    && of ["es-ES", "fr"] "es-MX" == some [true, false] && of ["zh-Hant-TW", "zh"] "ZH-hans" == some [true, true] && of ["fr"] "de" == some [false]

#guard languages_fit_as_a_whole

/-- spec 070 FR12, FR16: another configuration that a user chooses changes the states that it names, and leaves the others as they were where it says so; then its
locks count, and its intent (8.11.2.3, 8.11.4.2, table 99). -/
def configurations_can_be_chosen : Bool :=
  let others : Object := .array [.dictionary [("BaseState", name "Unchanged"), ("ON", .array [group 0])],
    .dictionary [("BaseState", name "OFF"), ("Locked", .array [group 0])], .dictionary [("Intent", name "Design"), off [2]]]
  let file := layers? [("D", .dictionary [off [0, 1]]), ("Configs", others)] [[], [], design] [group 0, group 1, group 2]
  let after (events : List Session.Event) : Option (List Bool) := do
    let step (used : Session.Used) (event : Session.Event) : Except Stop Session.Used := return (← used.after SessionTest.viewer event).1
    let used ← (events.foldlM step { session := { file := ← file } }).toOption
    seenIn used.session 3 (used.session.reading SessionTest.viewer)
  seen file 3 ({ · with configuration := 1 }) == some [true, false, true] && seen file 3 ({ · with configuration := 2 }) == some [false, false, true]
    && seen file 3 ({ · with configuration := 3 }) == some [true, true, false]
    && after [] == some [false, false, true] && after [.configure 1] == some [true, false, true]
    && after [.switch (10, 0) true] == some [true, false, true]
    -- It is locked in the second one of them.
    && after [.configure 2, .switch (10, 0) true] == some [false, false, true] && after [.configure 2, .switch (11, 0) true] == some [false, true, true]
    && after [.switch (11, 0) true, .configure 1] == some [true, false, true]

#guard configurations_can_be_chosen

/-- spec 070 FR12, FR17: what each viewer shows, and where both do the same everybody does: a usage counts without any `AS`, a language, a size and a person
don't count, Chromium's viewer takes the first of `Configs` that is for viewing, and Firefox's knows no intents. -/
def viewers_have_ways_of_their_own : Bool :=
  let usage (state : String) : Dictionary := [("Usage", .dictionary [("View", .dictionary [("ViewState", name state)])])]
  let single (own : Dictionary) (configuration : Dictionary) (more : Dictionary := []) :=
    (byProfile (layers? ([("D", .dictionary configuration)] ++ more) [own] [group 0]) 1).map (·.map (·.headD false))
  let view : Dictionary := [("Intent", name "View")]
  single [] [] == some [true, true, true] && single [] [off [0]] == some [false, false, false]
    && single (usage "OFF") [] == some [false, false, false] && single (usage "ON") [off [0]] == some [false, true, false]
    && single design [off [0]] == some [true, true, false] && single [] [off [0]] [("Configs", .array [.dictionary view])] == some [false, true, false]
    && single [] [off [0], ("ON", .array [group 0])] == some [false, false, false]
    && single [("Usage", .dictionary [("Zoom", .dictionary [("min", .integer 100)])])]
      [("AS", .array [.dictionary [("Event", name "View"), ("Category", .array [name "Zoom"]), ("OCGs", .array [group 0])]])] == some [true, true, true]

#guard viewers_have_ways_of_their_own

end Pdf.LayersTest
