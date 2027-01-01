import Pdf.Interactive.Form

/-!
# A document that is changed while it is open (ISO 32000-2, 7.5.6, 12.6 and 12.7)

What a user or an action changes are objects of the document: the value of a field, a flag of an annotation. Here the document gets other
objects in their places, so that whoever reads it sees the change. How it is written is for `Pdf.Write.update?`.
-/

namespace Pdf

namespace File

/-- The least number from which on a file has no objects. -/
def firstFree (file : File) : Nat := file.objects.foldl (init := 1) fun next (number, _) _ => max next (number + 1)

/-- A file with other or more objects, all of the generation 0. -/
def withObjects (file : File) (objects : List (Nat × Object)) : File :=
  { file with objects := objects.foldl (init := file.objects) fun all (number, object) => all.insert (number, 0) object }

/-- A file whose object with an identifier has other entries. -/
def withEntries (file : File) (identifier : Nat × Nat) (entries : Dictionary) : File :=
  { file with objects := file.objects.insert identifier (.dictionary entries) }

/-- The document with the fields of a form as they are now, each in its object, and its widgets in theirs (12.7.4.1, 0xbf883584). One that
is its only widget as well has the entries of both. -/
def withForm (file : File) (form : Form) : File :=
  form.fields.foldl (init := file) fun file field =>
    let ofWidget := ["AS", "AP", "MK", "F", "A", "AA"]
    let file := match field.identifier with
      | some identifier => file.withEntries identifier field.entries
      | none => file
    field.widgets.foldl (init := file) fun file (identifier, widget) => match identifier with
      | some identifier =>
        if some identifier = field.identifier then file.withEntries identifier
          (field.entries.filter (fun (key, _) => !ofWidget.contains key) ++ widget.filter fun (key, _) => ofWidget.contains key)
        else file.withEntries identifier widget
      | none => file

/-- The document with a flag of an annotation set or cleared, by its place in table 167. -/
def withFlag (file : File) (identifier : Nat × Nat) (bit : Nat) (isSet : Bool) : File :=
  match file.objects[identifier]? with
  | some object =>
    let entries := object.entries
    let flags := (((file.place.find? entries "F").map file.place.follow).bind Object.flags?).getD 0
    let others := if flags.testBit (bit - 1) then flags - 2 ^ (bit - 1) else flags
    file.withEntries identifier (("F", .integer (if isSet then others + 2 ^ (bit - 1) else others : Nat)) :: entries.filter (·.1 != "F"))
  | none => file

/-- The document without an annotation of a page, and without its window (12.5.6.14). Its object stays, since something else can refer to it. -/
def withoutAnnotation (file : File) (page : Page) (identifier : Nat × Nat) : File :=
  let place := file.place
  let popup := (place.find? (file.objects.getD identifier .null).entries "Popup").bind place.identifier?
  let items := match page.get file Gen.Page.Annots with | some (.array items) => items | _ => []
  let left := items.filter fun item => match place.identifier? item with
    | some own => own ≠ identifier && some own ≠ popup
    | none => true
  let entries := (file.objects.getD page.identifier (.dictionary page.entries)).entries
  file.withEntries page.identifier (("Annots", .array left) :: entries.filter (·.1 != "Annots"))

/-- The document with some more annotations on a page, the last ones on top. -/
def withAnnotations (file : File) (page : Page) (annotations : List Object) : File :=
  let before := match page.get file Gen.Page.Annots with | some (.array items) => items | _ => []
  let entries := (file.objects.getD page.identifier (.dictionary page.entries)).entries
  file.withEntries page.identifier (("Annots", .array (before ++ annotations)) :: entries.filter (·.1 != "Annots"))

end File

end Pdf
