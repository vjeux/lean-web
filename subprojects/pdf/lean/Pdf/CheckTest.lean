import Pdf.Check
import Pdf.Gen.Tables

/-!
# Dictionaries, checked by their tables
-/

namespace Pdf.CheckTest

def catalog : Dictionary := [("Type", .name "Catalog"), ("Pages", .reference 2 0)]

def box (width height : Int) : Object := .array [.integer 0, .integer 0, .integer width, .integer height]

def page : Dictionary :=
  [("Type", .name "Page"), ("Parent", .reference 2 0), ("Resources", .dictionary []), ("MediaBox", box 612 792)]

/-- A page with nothing of its own, below two nodes. -/
def bare : Dictionary := [("Type", .name "Page"), ("Parent", .reference 4 0)]

/-- A file whose page tree has two pages: one below the root, and the bare one below a node in between. -/
def place : Place where
  version := ⟨1, 7⟩
  objects := .of [
    (1, .dictionary catalog),
    (2, .dictionary [("Type", .name "Pages"), ("Kids", .array [.reference 3 0, .reference 4 0]), ("Count", .integer 2),
      ("MediaBox", box 595 842), ("Resources", .dictionary []), ("Rotate", .integer 180)]),
    (3, .dictionary page),
    (4, .dictionary [("Type", .name "Pages"), ("Parent", .reference 2 0), ("Kids", .array [.reference 5 0]), ("Count", .integer 1),
      ("Rotate", .integer 90)]),
    (5, .dictionary bare),
    -- Two that lead to each other, and one with a reference in place of an object.
    (6, .dictionary [("Parent", .reference 7 0)]), (7, .dictionary [("Parent", .reference 6 0)]),
    (8, .reference 9 0), (9, .reference 1 0), (10, .reference 10 0)]
  isSo
    | .documentIsEncrypted => some false
    | _ => none

/-- spec 070 FR3: a dictionary with what its table asks for is refused nothing. -/
theorem nothing_is_refused : Gen.Catalog.check place catalog = [] ∧ Gen.Page.check place page = [] := by decide +kernel

/-- spec 070 FR3: what has to be there and is not, what is of another type or has another value, and what stands in another place. -/
theorem what_is_wrong_is_named :
    Gen.Catalog.check place [("Type", .name "Catalog")] = [(.name "Pages", .missing)]
      ∧ Gen.Catalog.check place [("Type", .name "Pages"), ("Pages", .reference 2 0)] = [(.name "Type", .value)]
      ∧ Gen.Catalog.check place [("Type", .name "Catalog"), ("Pages", .dictionary [])] = [(.name "Pages", .place)]
      ∧ Gen.Page.check place (("Rotate", .name "R90") :: page) = [(.name "Rotate", .kind)] := by decide +kernel

/-- spec 070 FR3: what a page has not itself it has from the nearest node above that has it, and that counts as there (7.7.3.4). Where the
parents lead in a circle nothing is found. -/
theorem pages_inherit :
    Gen.Page.check place bare = []
      ∧ Gen.Page.get place bare Gen.Page.Rotate = some (.integer 90)
      ∧ Gen.Page.get place page Gen.Page.Rotate = some (.integer 180)
      ∧ Gen.Page.get place (("Rotate", .integer 0) :: bare) Gen.Page.Rotate = some (.integer 0)
      ∧ Gen.Page.get place bare Gen.Page.TrimBox = some (box 595 842)
      ∧ Gen.Page.get place bare Gen.Page.Type = some (.name "Page")
      ∧ Gen.Page.check place [("Type", .name "Page"), ("Parent", .reference 6 0)]
        = [(.name "Resources", .missing), (.name "MediaBox", .missing)] := by decide +kernel

/-- spec 070 FR3: a page that is only made when somebody asks for it is no child of the tree: it has neither a parent nor beads (table 31; 12.7.7). -/
theorem templates_are_in_no_tree :
    let template (more : Dictionary) := ("Type", .name "Template") :: ("Resources", .dictionary []) :: ("MediaBox", box 612 792) :: more
    Gen.Page.check place (template []) = []
      ∧ Gen.Page.check place (template [("Parent", .reference 2 0)]) = [(.name "Parent", .unwanted)]
      ∧ Gen.Page.check place (template [("B", .array [.reference 2 0])]) = [(.name "B", .unwanted)]
      ∧ Gen.Page.check place (page.filter (·.1 != "Parent")) = [(.name "Parent", .missing)]
      ∧ Gen.Page.check place (("B", .array [.reference 2 0]) :: page) = [] := by decide +kernel

/-- spec 070 FR3: an entry that is not inheritable is the dictionary's own or not there (7.7.3.3). -/
theorem others_are_not_inherited :
    Gen.Page.Metadata.find? { place with above := some [[("Metadata", .reference 1 0)]] } page = none
      ∧ Gen.Page.Rotate.find? { place with above := some [[], [("Rotate", .integer 270)]] } page = some (.integer 270) := by decide +kernel

/-- spec 070 FR3: a field's `DA` can be the form's (table 224), and an attribute that of the element around it (14.8.5.3), where whoever
reads the file says what is above. -/
theorem what_is_above_can_be_said :
    let form : Dictionary := [("Fields", .array []), ("DA", .string "/Helv 12 Tf".toUTF8)]
    Gen.VariableTextField.check place [] = [(.name "DA", .missing)]
      ∧ Gen.VariableTextField.check { place with above := some [form] } [] = []
      ∧ Gen.BlockLayoutAttributes.get { place with above := some [[("TextAlign", .name "End")]] } [] Gen.BlockLayoutAttributes.TextAlign
        = some (.name "End")
      ∧ Gen.BlockLayoutAttributes.get { place with above := some [[]] } [] Gen.BlockLayoutAttributes.TextAlign
        = some (.name "Start") := by decide +kernel

/-- spec 070 FR3: a reference can lead to another one (7.3.10), and to nothing where they lead in a circle. -/
theorem references_lead_to_an_object :
    place.follow (.reference 8 0) = .dictionary catalog ∧ place.follow (.reference 10 0) = .null
      ∧ place.follow (.reference 8 1) = .null := by decide +kernel

/-- spec 070 FR3: a list of values is about objects of their types: names that an entry can have say nothing of a dictionary that it can
have too, and in an array they are about each element. -/
theorem values_are_of_their_type :
    let entry : Entry :=
      { key := .name "S", kinds := [.name, .dictionary, .array], values := [{ object := .name "A" }], isClosed := true }
    let pair : Entry := { key := .name "P", kinds := [.array], values := [{ object := .array [.integer 0, .integer 1] }], isClosed := true }
    entry.isAllowed place (.dictionary []) ∧ entry.isAllowed place (.name "A") ∧ !entry.isAllowed place (.name "B")
      ∧ entry.isAllowed place (.array [.name "A", .integer 1]) ∧ !entry.isAllowed place (.array [.name "A", .name "B"])
      ∧ pair.isAllowed place (.array [.integer 0, .real 1.0]) ∧ !pair.isAllowed place (.array [.integer 0])
      ∧ !pair.isAllowed place (.array [.integer 0, .integer 1, .integer 1])
      ∧ Gen.LayoutAttributes.check place [("BorderStyle", .array [.name "Solid", .name "None", .name "Solid", .name "Wavy"])]
        = [(.name "BorderStyle", .value)] := by decide +kernel

/-- spec 070 FR3: null is no value, also at the end of a reference. -/
theorem null_is_not_there :
    Gen.Catalog.check place [("Type", .null), ("Pages", .reference 11 0)] = [(.name "Type", .missing), (.name "Pages", .missing)] := by
  decide +kernel

/-- spec 070 FR3: an array has as many elements as its entry says, each between the numbers that it names. -/
theorem arrays_have_a_shape :
    Gen.CalGray.check place [("WhitePoint", .array [.real 0.95, .integer 1])] = [(.name "WhitePoint", .items)]
      ∧ Gen.Background3D.check place [("C", .array [.integer 0, .integer 1, .integer 2])] = [(.name "C", .items)]
      ∧ Gen.Background3D.check place [("C", .array [.integer 0, .integer 1, .real 0.5])] = [] := by decide +kernel

/-- spec 070 FR3: what an entry excludes must not be there with it. -/
theorem entries_exclude_others :
    Gen.OutlineItem.check place [("Title", .string "One".toUTF8), ("Parent", .reference 2 0), ("Dest", .name "a"),
      ("A", .dictionary [("S", .name "GoTo")])] = [(.name "Dest", .unwanted), (.name "A", .unwanted)] := by decide +kernel

/-- spec 070 FR3: `ID` has to be there in a file of PDF 2.0, and in an older one only when it is encrypted; what is optional under a
condition that nobody can answer is not asked for. -/
theorem versions_and_conditions :
    let trailer : Dictionary := [("Size", .integer 4), ("Root", .reference 1 0)]
    let encrypted : Dictionary := ("Encrypt", .dictionary []) :: trailer
    Gen.Trailer.check place trailer = []
      ∧ Gen.Trailer.check { place with version := ⟨2, 0⟩ } trailer = [(.name "ID", .missing)]
      ∧ Gen.Trailer.check place encrypted = [(.name "ID", .missing)]
      ∧ Gen.Type1Font.isRequired { place with version := ⟨2, 0⟩ } [] Gen.Type1Font.FirstChar = true
      ∧ Gen.Type1Font.isRequired place [] Gen.Type1Font.FirstChar = false := by decide +kernel

/-- spec 070 FR3: a condition about the value of an entry is also about the one that it has when it is not there. -/
theorem conditions_know_what_is_not_there :
    let is (key : String) (value : Object) : Condition := .is key [value]
    (is "T" (.boolean true)).holds Gen.FloatingWindowParameters place [] = some true
      ∧ (is "T" (.boolean true)).holds Gen.FloatingWindowParameters place [("T", .boolean false)] = some false
      ∧ (is "S" (.name "Fly")).holds Gen.Transition place [] = some false
      ∧ (Condition.has "T").holds Gen.FloatingWindowParameters place [] = some false
      ∧ (Condition.above "Predictor" 1).holds Gen.FlateLzwParameters place [] = some false := by decide +kernel

/-- spec 070 FR3: an element whose content has a number in it, among other things or alone, needs the page that it is on (table 355). -/
theorem numbers_need_a_page :
    let element (content : Object) : Dictionary := [("S", .name "P"), ("P", .reference 1 0), ("K", content)]
    let needs (content : Object) := Gen.StructureElement.isRequired place (element content) Gen.StructureElement.Pg
    needs (.integer 0) ∧ needs (.array [.reference 5 0, .integer 1]) ∧ !needs (.array [.reference 5 0]) ∧ !needs (.array [])
      ∧ !needs (.reference 5 0) := by decide +kernel

/-- spec 070 FR3: a row about many keys is about all that no other row names, and one that has to be there is any of them (table 48). -/
theorem rows_are_about_many_keys :
    let extension : Object := .dictionary [("BaseVersion", .name "1.7"), ("ExtensionLevel", .integer 8)]
    Gen.Extensions.check place [("Type", .name "Extensions"), ("ADBE", extension)] = []
      ∧ Gen.Extensions.check place [("Type", .name "Extensions")] = [(.every .developerPrefixes, .missing)]
      ∧ Gen.Extensions.check place [("ADBE", extension), ("GLGR", .integer 1)] = [(.name "GLGR", .kind)]
      ∧ Gen.PagePiece.check place [("Word", .dictionary []), ("Name", .integer 5)] = [(.name "Name", .kind)] := by decide +kernel

/-- spec 070 FR3: what holds when an entry is not there, also when that is the value of another one that is not there either. -/
theorem values_that_are_not_there :
    Gen.Catalog.get place catalog Gen.Catalog.PageLayout = some (.name "SinglePage")
      ∧ Gen.Page.get { place with above := some [] } page Gen.Page.Rotate = some (.integer 0)
      ∧ Gen.Page.get place page Gen.Page.BleedBox = page.lookup "MediaBox"
      ∧ Gen.Page.get place (("CropBox", .array []) :: page) Gen.Page.BleedBox = some (.array [])
      ∧ Gen.Page.get place page Gen.Page.Metadata = none
      ∧ Gen.CrossReferenceStream.get place [("Size", .integer 9)] Gen.CrossReferenceStream.Index
        = some (.array [.integer 0, .integer 9])
      ∧ Gen.SampledFunction.get place [("Range", .array [.integer 0, .integer 1])] Gen.SampledFunction.Decode
        = some (.array [.integer 0, .integer 1]) := by decide +kernel

/-- spec 070 FR3: an entry that the text has only for some dictionaries says nothing in others, whatever stands there: the scale of a
transition is for one that flies (table 164), and the near plane for a projection that says that it has one (table 316). What a dictionary
does not show counts until somebody says that it is not so. -/
theorem entries_count_only_where_they_say :
    let transition (style : String) : Dictionary := [("S", .name style), ("SS", .integer 2)]
    let caption : Dictionary := [("RC", .string "a".toUTF8)]
    let rollover (place : Place) := Gen.AppearanceCharacteristics.get place caption Gen.AppearanceCharacteristics.RC
    Gen.Transition.get place (transition "Fly") Gen.Transition.SS = some (.integer 2)
      ∧ Gen.Transition.get place (transition "Wipe") Gen.Transition.SS = none
      ∧ Gen.Transition.get place [("S", .name "Fly")] Gen.Transition.SS = some (.real 1.0)
      ∧ Gen.Projection3D.get place [("CS", .name "XNF"), ("N", .integer 3)] Gen.Projection3D.N = some (.integer 3)
      ∧ Gen.Projection3D.get place [("N", .integer 3)] Gen.Projection3D.N = none
      ∧ rollover place = some (.string "a".toUTF8) ∧ rollover { place with isSo := fun _ => some false } = none := by decide +kernel

/-- The keys that a condition is about. -/
def keys : Condition → List String
  | .has key | .lacks key | .is key _ | .above key _ | .hasKind key _ | .hasItem key _ => [key]
  | .hasAny all | .hasAll all | .lacksAll all => all
  | .not condition => keys condition
  | .and a b | .or a b => keys a ++ keys b
  | .from _ | .versions .. | .fact _ => []

/-- The conditions under which an entry has to be there or must not be. -/
def conditions (entry : Entry) : List Condition :=
  entry.needs.filterMap fun
    | .requiredIf condition | .optionalIf condition | .absentIf condition | .onlyIf condition | .mayBeRequired condition => some condition
    | .recommendedIf condition | .discouragedIf condition | .sinceIf _ condition => some condition
    | _ => none

/-- spec 070 FR3: a condition is about entries of its own table that are not inheritable, or about one of the table that its table adds to:
20 and 273. Whether an entry is there is no condition for itself. -/
theorem conditions_are_about_entries :
    ∀ table ∈ Gen.tables, ∀ entry ∈ table.entries, ∀ condition ∈ conditions entry,
      (∀ key ∈ keys condition, (match table.entry? key with
        | some other => other.needs.all fun need => !(need matches .inheritable)
        | none => (table.number, key) ∈ [("21", "V"), ("23", "SubFilter"), ("274", "S")]) = true)
      ∧ !(match condition with
        | .has key | .lacks key => entry.key == .name key
        | _ => false) := by decide +kernel

/-- Whether an object has one of the types of an entry, or is one of the elements of an array that it can be. -/
def has (entry : Entry) (object : Object) : Bool :=
  entry.kinds.any (·.has { version := ⟨2, 0⟩ } object) || entry.kinds.any (· == .array) && !(object matches .array _)

/-- spec 070 FR3: every value that an entry can have, and the one that it has when it is not there, is of one of its types. -/
theorem values_have_a_type :
    ∀ table ∈ Gen.tables, ∀ entry ∈ table.entries,
      entry.values.all (has entry ·.object) ∧ (match entry.default with
        | some (.value object) => has entry object
        | _ => true) = true := by decide +kernel

/-- spec 070 FR3: every table of entries is there, with every entry, and none has a key twice. -/
theorem every_table_is_there :
    Gen.tables.length = 306 ∧ (Gen.tables.map (·.entries.length)).sum = 1712
      ∧ ∀ table ∈ Gen.tables, (table.entries.map (·.key)).Nodup := by decide +kernel

end Pdf.CheckTest
