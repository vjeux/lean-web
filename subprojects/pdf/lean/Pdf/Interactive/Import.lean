import Pdf.Interactive.Document
import Pdf.Interactive.Fdf

/-!
# What comes into a document with the data of a form (ISO 32000-2, 12.7.7 and 12.7.8.3)

Beside values such data can have annotations, scripts and new pages. A new page is made of one or more that have a name, in the document
itself or in another one, and a push button can look like such a page.
-/

namespace Pdf

/-! ## Parts of a document -/

namespace File

/-- The document with other entries of its catalog, and of its form. -/
def withCatalog (file : File) (entries : Dictionary) : File :=
  match (file.trailer.lookup "Root").bind file.place.identifier? with
  | some root => file.withEntries root (entries ++ file.catalog.filter fun (key, _) => (entries.lookup key).isNone)
  | none => file

def withFormEntries (file : File) (entries : Dictionary) : File :=
  let object := file.catalog.lookup "AcroForm"
  let before := ((object.map file.place.follow).map Object.entries).getD []
  let all := entries ++ before.filter fun (key, _) => (entries.lookup key).isNone
  match object.bind file.place.identifier? with
  | some identifier => file.withEntries identifier all
  | none => file.withCatalog [("AcroForm", .dictionary all)]

/-- The document with more pairs in one of its trees of names (7.9.6), which is a single node then. A name that is there already has the new
object. -/
def withNames (file : File) (key : String) (pairs : List (ByteArray × Object)) : Except Fault File := do
  if pairs.isEmpty then return file
  let all := ((← file.namesOf key).filter fun (name, _) => (pairs.lookup name).isNone) ++ pairs
  let sorted := all.mergeSort fun a b => (TreeKind.names.compare a.1 b.1).isLE
  let tree : Object := .dictionary [("Names", .array (sorted.flatMap fun (name, object) => [.string name, object]))]
  let names := ((Gen.Catalog.get file.place file.catalog Gen.Catalog.Names).map Object.entries).getD []
  return file.withCatalog [("Names", .dictionary ((key, tree) :: names.filter (·.1 != key)))]

/-- The document with one more page behind all others, and the number of its object. -/
def withPage (file : File) (page : Dictionary) : File × Nat :=
  let number := file.firstFree
  match (file.catalog.lookup "Pages").bind file.place.identifier? with
  | none => (file, number)
  | some root =>
    let entries := (file.objects.getD root .null).entries
    let get (key : String) : Option Object := (file.place.find? entries key).map file.place.follow
    let kids := match get "Kids" with | some (.array kids) => kids | _ => []
    let count := match get "Count" with | some (.integer n) => n | _ => 0
    let file := file.withObjects [(number, .dictionary ([("Type", .name "Page"), ("Parent", .reference root.1 root.2)] ++ page))]
    (file.withEntries root ([("Kids", .array (kids ++ [.reference number 0])), ("Count", .integer (count + 1))]
      ++ entries.filter fun (key, _) => !["Kids", "Count"].contains key), number)

/-- How many parts some names have, and how many names there are, together. -/
def partsOf (all : List (List String × Nat)) : Nat := (all.map fun (parts, _) => parts.length + 1).sum

/-- Whether a name begins with a part and goes on behind it. -/
def isBelow (name : String) (one : List String × Nat) : Bool := 1 < one.1.length && one.1.head? == some name

/-- The names that are below a part, without it, and the others. -/
def below (name : String) (all : List (List String × Nat)) : List (List String × Nat) :=
  (all.filter (isBelow name)).map fun (parts, number) => (parts.drop 1, number)

def beside (name : String) (all : List (List String × Nat)) : List (List String × Nat) := all.filter (!isBelow name ·)

theorem partsOf_filter_le (is : List String × Nat → Bool) (all : List (List String × Nat)) : partsOf (all.filter is) ≤ partsOf all := by
  induction all with
  | nil => simp
  | cons one rest again =>
    rw [List.filter_cons]
    split <;> simp only [partsOf, List.map_cons, List.sum_cons] at again ⊢ <;> omega

theorem partsOf_below_le (name : String) (all : List (List String × Nat)) : partsOf (below name all) ≤ partsOf all := by
  refine Nat.le_trans ?_ (partsOf_filter_le (isBelow name) all)
  unfold below
  induction all.filter (isBelow name) with
  | nil => simp
  | cons one rest again => simp only [partsOf, List.map_cons, List.sum_cons, List.length_drop] at again ⊢; omega

/-- Objects that are fields, in the tree that their names say (12.7.4.2: 0xa9f96b68, 0x0bacb3be): each part of a name in front of the last
one is a field of its own, which is made for all that have it. What comes out are those without a parent. -/
def withFieldTree (parent : Option Nat) (all : List (List String × Nat)) (file : File) : File × List Object :=
  match all with
  | [] => (file, [])
  | (parts, number) :: rest =>
    let above : Dictionary := (parent.map fun parent => ("Parent", Object.reference parent 0)).toList
    match parts with
    | name :: next :: more =>
      let own := file.firstFree
      let (file, kids) := withFieldTree (some own) ((next :: more, number) :: below name rest) (file.withObjects [(own, .null)])
      let file := file.withObjects [(own, .dictionary ([("T", Write.text name)] ++ above ++ [("Kids", .array kids)]))]
      let (file, roots) := withFieldTree parent (beside name rest) file
      (file, .reference own 0 :: roots)
    | _ =>
      let entries := (file.objects.getD (number, 0) .null).entries
      let file := file.withEntries (number, 0) ([("T", Write.text (parts.headD ""))] ++ above ++ entries)
      let (file, roots) := withFieldTree parent rest file
      (file, .reference number 0 :: roots)
termination_by partsOf all
decreasing_by
  · have := partsOf_below_le name rest
    simp only [partsOf, List.map_cons, List.sum_cons, List.length_cons] at *; omega
  · have : partsOf (beside name rest) ≤ partsOf rest := partsOf_filter_le _ rest
    simp only [partsOf, List.map_cons, List.sum_cons] at *; omega
  · simp only [partsOf, List.map_cons, List.sum_cons]; omega

end File

/-! ## Pages with names (12.7.7) -/

/-- A page that has a name, whether it is seen or only there to be copied (0xdd1112b6, 0xf757beb4, 0xa4957f03), with the document that it is
in: this one, or the one that `find` has for the file that is named (table 253: 0xf727358c, 0x47538d31, 0x434fbd66). -/
def Fdf.NamedPage.page? (named : Fdf.NamedPage) (file : File) (find : FileSpecification → Option File) : Except Fault (Option (File × Page)) := do
  let some source := (match named.file with | none => some file | some other => find other) | return none
  let (seen, hidden) ← source.namedPages
  return do
    let identifier ← ((seen ++ hidden).lookup named.name).bind source.place.identifier?
    let entries := (source.objects.getD identifier .null).entries
    return (source, { identifier, entries, above := source.place.parents entries })

/-- A page as a form in its own space, so many quarters turned against the clock: what its content draws in the box that is shown. -/
def Page.asForm? (page : Page) (file : File) (limits : Limits) (turns : Nat := 0) : Except Stop (Option Object) := do
  let some box := page.shownBox? file | return none
  let (made, content) := madeForm (page.resources file) box.width box.height turns (← page.content file limits)
  let entries := ("BBox", .array ([box.left, box.bottom, box.right, box.top].map .real)) :: made.filter (·.1 != "BBox")
  return some (.stream (entries ++ ((page.get file Gen.Page.Group).map fun group => ("Group", group)).toList) content)

/-- A field that lies on a page: its name, all that it has itself and from above, and which annotations of the page are its widgets. -/
structure FieldOnPage where
  name : String
  entries : Dictionary
  widgets : List Nat

def Page.fieldsOn (page : Page) (file : File) (limits : Limits) : Except Stop (List FieldOnPage) := do
  let place := file.place
  let annotations := (page.annotations file).map (·.identifier)
  return ((← file.form? limits).map (·.fields)).getD [] |>.filterMap fun field =>
    let widgets := field.widgets.filterMap fun (identifier, _) => identifier.bind fun own => annotations.findIdx? (· = some own)
    let own := Gen.Field.entries ++ Gen.VariableTextField.entries ++ Gen.TextField.entries ++ Gen.ChoiceField.entries
      ++ Gen.CheckBoxRadioButtonField.entries
    let inherited := own.filterMap fun entry =>
      (entry.find? (field.place place) field.entries).map fun value => (entry.key.names.headD "", value)
    let entries := inherited.filter fun (key, _) => !["Parent", "Kids", "T"].contains key
    if widgets.isEmpty then none else some { name := field.name, entries, widgets }

/-- What a new page has of a page that it is made of (0x16f17a71, 0x32a4eda3): its boxes and its look, but not what is only true of that
one: its place in the tree, in an article (0xa0295a51) and in the structure. -/
def Page.entriesOfCopy (page : Page) (file : File) : Dictionary :=
  let leftOut := ["Type", "Parent", "B", "StructParents", "Annots", "ID", "DPart", "TemplateInstantiated"]
  let inherited := [Gen.Page.Resources, Gen.Page.MediaBox, Gen.Page.CropBox, Gen.Page.Rotate].filterMap fun entry =>
    (entry.find? (page.place file) page.entries).map fun value => (entry.key.names.headD "", value)
  inherited ++ page.entries.filter fun (key, _) => !leftOut.contains key && (inherited.lookup key).isNone

/-! ## New pages (12.7.8.3.3) -/

/-- What an annotation leaves behind when its page is copied: its page and its place in the structure, and a widget what it has as a field or
of one. For any other one `T` is its author (table 172, 0x5af951ab), and the `Parent` of a popup is what it belongs to (table 186,
0xe3296eb9). -/
def Annotation.entriesOfCopy (annotation : Annotation) : Dictionary :=
  let leftOut := ["P", "StructParent"] ++ if annotation.type == "Widget" then ["Parent", "Kids", "T"] else []
  annotation.entries.filter fun (key, _) => !leftOut.contains key

/-- The annotations of a page of another file, or of this one, put on a page here with the fields that they belong to, whose names are
changed by `rename`. -/
def File.withPageAnnotations (file : File) (number : Nat) (source : File) (page : Page) (limits : Limits) (rename : String → String)
    : Except Stop File := do
  let annotations := page.annotations source
  let fields ← page.fieldsOn source limits
  -- All go at once, so that what refers to another annotation of the page, such as a window for its text, still does.
  let plain := annotations.foldl (init := source) fun source annotation => match annotation.identifier with
    | some identifier => source.withEntries identifier annotation.entriesOfCopy
    | none => source
  let own (annotation : Annotation) : Object := match annotation.identifier with
    | some (number, generation) => .reference number generation
    | none => .dictionary annotation.entriesOfCopy
  let (copied, others) := plain.place.copied file.firstFree (.array [.array (annotations.map own), .array (fields.map (.dictionary ·.entries))])
  let (items, entries) := match copied with
    | .array [.array items, .array fields] => (items, fields.map Object.entries)
    | _ => ([], [])
  let file := file.withObjects others
  -- Each annotation is an object, with the page that it is on.
  let (file, numbers) := items.foldl (init := (file, [])) fun (file, numbers) item =>
    let own := match item with | .reference own _ => own | _ => file.firstFree
    (file.withObjects [(own, .dictionary (("P", .reference number 0) :: (file.place.follow item).entries))], numbers ++ [own])
  let (file, roots) := (fields.zip entries).foldl (init := (file, [])) fun (file, roots) (field, entries) =>
    let widgets := field.widgets.filterMap (numbers[·]?)
    let parts := (rename field.name).splitOn "."
    match widgets with
    | [widget] =>
      let before := (file.objects.getD (widget, 0) .null).entries
      let all := before ++ entries.filter fun (key, _) => (before.lookup key).isNone
      (file.withObjects [(widget, .dictionary all)], roots ++ [(parts, widget)])
    | _ =>
      let field := file.firstFree
      let file := file.withObjects [(field, .dictionary (entries ++ [("Kids", .array (widgets.map fun own => .reference own 0))]))]
      let file := widgets.foldl (init := file) fun file own =>
        file.withObjects [(own, .dictionary (("Parent", .reference field 0) :: (file.objects.getD (own, 0) .null).entries))]
      (file, roots ++ [(parts, field)])
  let (file, tree) := File.withFieldTree none roots file
  let form := ((Gen.Catalog.get file.place file.catalog Gen.Catalog.AcroForm).map Object.entries).getD []
  let before := match Gen.InteractiveForm.get file.place form Gen.InteractiveForm.Fields with | some (.array items) => items | _ => []
  let file := if tree.isEmpty then file else file.withFormEntries [("Fields", .array (before ++ tree))]
  let entries := (file.objects.getD (number, 0) .null).entries
  let lying := match (file.place.find? entries "Annots").map file.place.follow with | some (.array items) => items | _ => []
  return if numbers.isEmpty then file
  else file.withEntries (number, 0)
    (("Annots", .array (lying ++ numbers.map fun own => .reference own 0)) :: entries.filter (·.1 != "Annots"))

/-- A page more that is made of one or more others (table 251, 0xcd68d337; 0x18d9e698), and what the data have for its fields, by the names
that these have now (table 252: 0x13857810, 0x5292953e). One is copied as it is; of several each is painted on top of the one before it, and
the first says how large the page is. A field whose name is there already gets another one, or stays with it where the data say so: then all
fields with this name get what comes for it (0x0b605e0a, 0x045c8f76, 0xa8990049, 0x1bc12544). -/
def File.withTemplates (file : File) (templates : List Fdf.Template) (find : FileSpecification → Option File) (limits : Limits)
    : Except Stop (File × List FdfField) := do
  let found ← templates.filterMapM fun template => do
    return (← ({ name := template.name, file := template.file } : Fdf.NamedPage).page? file find).map ((template, ·))
  let some (first, source, page) := found.head? | return (file, [])
  let index := (← file.pages).length
  let copiedInto (file source : File) (object : Object) : Object × File :=
    let (object, others) := source.place.copied file.firstFree object
    (object, file.withObjects others)
  let (entries, file) := copiedInto file source (.dictionary (page.entriesOfCopy source))
  let (entries, file) ← if found.length = 1 then pure (entries.entries, file) else do
    let (forms, file) ← found.foldlM (init := (([] : List Object), file)) fun (forms, file) (_, source, page) => do
      let some form ← page.asForm? source limits | return (forms, file)
      let (form, file) := copiedInto file source form
      let number := file.firstFree
      return (forms ++ [.reference number 0], file.withObjects [(number, form)])
    let names := (List.range forms.length).map fun i => s!"T{i}"
    let content := (" ".intercalate (names.map fun name => s!"/{name} Do")).toUTF8
    let number := file.firstFree
    let file := file.withObjects [(number, .stream [("Length", .integer content.size)] content)]
    pure ([("Contents", .reference number 0), ("Resources", .dictionary [("XObject", .dictionary (names.zip forms))])]
      ++ entries.entries.filter fun (key, _) => !["Contents", "Resources", "Group"].contains key, file)
  -- Table 31: 0xa3fc6493, 0xdf54efaa, 0xb41d3ed3.
  let (file, number) := file.withPage (entries ++ [("TemplateInstantiated", .name (textOf first.name))])
  found.foldlM (init := (file, [])) fun (file, fields) (template, source, page) => do
    let taken := ((← file.form? limits).map fun form => form.fields.map (·.name)).getD []
    let rename (name : String) : String :=
      if template.renames && taken.contains name then Fdf.renamed (index + 1) (textOf template.name) name taken else name
    return (← file.withPageAnnotations number source page limits rename,
      fields ++ template.fields.map fun one => { one with name := rename one.name })

/-! ## All that an FDF file brings -/

namespace Fdf

/-- The data with a form for each page that a button is to look like (`appearancePages`), and the document that has these forms. -/
def withForms (fdf : Fdf) (file : File) (find : FileSpecification → Option File) (limits : Limits) : Except Stop (Fdf × File) := do
  let (fields, file) ← fdf.fields.foldlM (init := (([] : List FdfField), file)) fun (done, file) own => do
    let (looks, file) ← (fdf.appearancePages own).foldlM (init := (([] : Dictionary), file)) fun (looks, file) (key, named) => do
      let some (source, page) ← named.page? file find | return (looks, file)
      let some form ← page.asForm? source limits (4 - page.quarters source .standard) | return (looks, file)
      let (form, others) := source.place.copied file.firstFree form
      let file := file.withObjects others
      let number := file.firstFree
      return (looks ++ [(key, .reference number 0)], file.withObjects [(number, form)])
    return (done ++ [if looks.isEmpty then own else { own with entries := ("AP", .dictionary looks) :: own.entries }], file)
  return ({ fdf with fields }, file)

/-- The document with the annotations of the data on their pages (12.7.8.3.4, 0xb0c625a9; table 254, 0x0efbbe7d): one that is an answer says
in the file only what the other one is called, and here which one it is (table 172: 0x86e33802, 0x4ca54050). A name is there once on a page
(table 166, 0x6edafad9), so an annotation takes the place of one that is called the same. Of the types that such a file can't have none
comes in (table 246, 0xb0bd7012). -/
def withAnnotations (fdf : Fdf) (file : File) : Except Fault File := do
  let pages ← file.pages
  let nameOf (entries : Dictionary) : Option ByteArray := match (file.place.find? entries "NM").map file.place.follow with
    | some (.string name) => some name
    | _ => none
  -- First each gets its number, and then those that answer another one know it.
  let (file, all) := fdf.annotations.foldl (init := (file, ([] : List (Page × Nat × Dictionary)))) fun (file, all) (index, identifier, entries) =>
    match pages[index]? with
    | some page =>
      if notInData.contains (nameIn ((file.place.find? entries "Subtype").map file.place.follow)) then (file, all)
      else
        let number := (identifier.map (·.1)).getD file.firstFree
        (file.withObjects [(number, .dictionary entries)], all ++ [(page, number, entries)])
    | none => (file, all)
  return pages.foldl (init := file) fun file page =>
    let own := all.filter (·.1.identifier = page.identifier)
    if own.isEmpty then file
    else
      let names := own.filterMap fun (_, number, entries) => (nameOf entries).map ((·, Object.reference number 0))
      let isReplaced (item : Object) : Bool := (nameOf (file.place.follow item).entries).any fun name => (names.lookup name).isSome
      let before := (match page.get file Gen.Page.Annots with | some (.array items) => items | _ => []).filter (!isReplaced ·)
      let named (name : ByteArray) : Option Object := names.lookup name
        <|> before.find? fun item => nameOf (file.place.follow item).entries == some name
      let file := own.foldl (init := file) fun file (_, number, entries) =>
        let answered := match (file.place.find? entries "IRT").map file.place.follow with | some (.string name) => named name | _ => none
        file.withObjects [(number, .dictionary ([("P", .reference page.identifier.1 page.identifier.2)]
          ++ (answered.map fun other => ("IRT", other)).toList ++ entries.filter fun (key, _) => !["P", "Page", "IRT"].contains key))]
      let entries := (file.objects.getD page.identifier .null).entries
      let items := before ++ own.map fun (_, number, _) => .reference number 0
      file.withEntries page.identifier (("Annots", .array items) :: entries.filter (·.1 != "Annots"))

/-- The document with all that comes with the data but the values: scripts, new pages, and annotations; and the data with what they have for
the fields of these pages, by the names that those have there. -/
def broughtInto (fdf : Fdf) (file : File) (find : FileSpecification → Option File) (limits : Limits) : Except Stop (Fdf × File) := do
  let scripts ← fdf.scripts limits
  let bytesOf (name : String) : ByteArray := match Write.text name with | .string bytes => bytes | _ => .empty
  let file ← file.withNames "JavaScript" (scripts.forDocument.map fun (name, text) =>
    (bytesOf name, .dictionary [("S", .name "JavaScript"), ("JS", Write.text text)]))
  let (data, file) ← fdf.within file limits
  let (fields, file) ← (← data.pages limits).foldlM (init := (data.fields, file)) fun (fields, file) templates => do
    let (file, more) ← file.withTemplates templates find limits
    return (fields ++ more, file)
  let (data, file) ← { data with fields }.withForms file find limits
  return (data, ← data.withAnnotations file)

end Fdf

end Pdf
