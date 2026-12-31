import Pdf.DocumentTest
import Pdf.Interactive.Fragment

/-!
# What somebody sees of a document for a URL (ISO 32000-2, annex O; RFC 8118, §3)
-/

namespace Pdf.FragmentTest

open DocumentTest PageTest Fragment

def text (value : String) : Object := DocumentTest.text value

/-- An answer of the network: a file for the form at `data.fdf`, whichever base there is, and XFDF at `data.xfdf`. -/
def fetch (_ : Option String) (uri : String) : Option (ByteArray × Bool) := match uri with
  | "data.fdf" => some ("%FDF-1.2\n1 0 obj\n<</FDF <</Fields [<</T (who) /V (Eve)>>]>>>>\nendobj\ntrailer\n<</Root 1 0 R>>\n%%EOF\n".toUTF8, false)
  | "data.xfdf" => some (.empty, true)
  | _ => none

def viewer : Viewer := { reading := DocumentTest.reading, width := 200, height := 100, resolution := 72, fetch, unicode := Unicode.reference }

/-- Two pages: the first one says `ab a` in two lines and has two comments, and the second one, which is turned by a quarter, one of the same
name as the first of these. Beside them are named destinations in the tree and in the dictionary of older versions, an element with a name
on the second page, a file, and a form. -/
def document? (catalog : Dictionary := []) (second : Dictionary := []) : Option File :=
  let note (more : Dictionary) : Object :=
    .dictionary ([("Type", name "Annot"), ("Subtype", name "Text"), ("Rect", integers [0, 0, 10, 10])] ++ more)
  file? ([("Names", .dictionary [
        ("Dests", .dictionary [("Names", .array [text "a b", .array [.reference 4 0, name "FitH", .integer 50]])]),
        ("EmbeddedFiles", .dictionary [("Names", .array [text "x.html", .dictionary [("Type", name "Filespec"), ("F", text "x.html")]])])]),
      ("Dests", .dictionary [("Old", .array [.reference 4 0, name "FitB"])]),
      ("StructTreeRoot", .reference 13 0),
      ("AcroForm", .dictionary [("Fields", .array [.reference 15 0])])] ++ catalog)
    ([("Annots", .array [.reference 10 0, .reference 11 0])] ++ second)
    [note [("NM", text "one")], note [("NM", text "two")], .null,
      .dictionary [("Type", name "StructTreeRoot"), ("K", .reference 14 0),
        ("IDTree", .dictionary [("Names", .array [text "e", .reference 14 0])])],
      .dictionary [("Type", name "StructElem"), ("S", name "P"), ("P", .reference 13 0), ("ID", text "e"), ("Pg", .reference 4 0),
        ("K", .integer 0)],
      .dictionary [("T", text "who"), ("FT", name "Tx"), ("V", text "Ada")]]
    "BT /F 10 Tf 10 50 Td (ab) Tj 0 -20 Td (a) Tj ET"

/-- What is seen for a fragment. -/
def seen (fragment : String) (file : Option File := document?) : Option Session :=
  do ((opened (← file) viewer fragment).toOption).map (·.1)

def window (fragment : String) (file : Option File := document?) : Option (Nat × Option Window) :=
  (seen fragment file).map fun state => (state.page, state.window)

/-- spec 070 FR18: the parameters are done from left to right, so the last of two that say the same counts, and the size stays when a
window of a page is moved without one. -/
def parameters_are_done_in_their_order : Bool :=
  window "zoom=50&view=Fit" == some (0, some ⟨-50, 100, 1⟩) && window "view=Fit&zoom=50" == some (0, some ⟨-50, 100, 1 / 2⟩)
    && window "view=Fit&view=Nothing" == some (0, some ⟨-50, 100, 1⟩)
    && window "zoom=300&view=XYZ,20,null,null" == some (0, some ⟨20, 100, 3⟩)
    && window "zoom=300&view=XYZ,20,null,0" == some (0, some ⟨20, 100, 3⟩)
    && window "zoom=50&page=2" == some (1, none) && window "page=2&zoom=50" == some (1, some ⟨0, 100, 1 / 2⟩)
    && window "zoom=50&page=1" == some (0, some ⟨0, 100, 1 / 2⟩) && window "page=9" == some (0, none) && window "" == some (0, none)

#guard parameters_are_done_in_their_order

/-- spec 070 FR18, FR16: what a window shows: by a size with a corner, by a rectangle, both counted from the upper left corner of the page,
and by the forms of table 149. The page is 100 wide and high, and the window 200 wide and 100 high. -/
def windows_show_a_part_of_a_page : Bool :=
  window "zoom=200,10,20" == some (0, some ⟨10, 80, 2⟩) && window "viewrect=10,20,40,20" == some (0, some ⟨10, 80, 5⟩)
    -- Another shape than the window's is in its middle.
    && window "viewrect=10,20,20,20" == some (0, some ⟨0, 80, 5⟩)
    && window "view=FitH,90" == some (0, some ⟨0, 90, 2⟩) && window "view=FitV,30" == some (0, some ⟨30, 100, 1⟩)
    && window "view=FitR,10,60,50,80" == some (0, some ⟨10, 80, 5⟩)
    -- `a` is in `[10 50 20 60]` and `[10 30 20 40]`, and `b` in `[20 50 25 55]`.
    && window "view=FitBV" == some (0, some ⟨0, 60, 10 / 3⟩) && window "view=FitBH,70" == some (0, some ⟨10, 70, 40 / 3⟩)
    && window "view=FitB" == some (0, some ⟨-25 / 2, 60, 10 / 3⟩)

#guard windows_show_a_part_of_a_page

/-- spec 070 FR18: destinations by their names, of the tree and of the dictionary of older versions; an element of the structure; and the
first page for one that the structure does not have, but none for a destination that nobody knows. -/
def fragments_lead_to_pages : Bool :=
  window "nameddest=a%20b" == some (1, some ⟨0, 50, 2⟩) && (window "nameddest=Old").map (·.1) == some 1
    && (window "structelem=e").map (·.1) == some 1 && (window "page=2&structelem=f").map (·.1) == some 0
    && (window "page=2&nameddest=none").map (·.1) == some 1

#guard fragments_lead_to_pages

/-- spec 070 FR18: a comment is one of the page that is there when it is asked for; a rectangle to mark belongs to that page; a file gets
what stands behind it as it stands there. -/
def fragments_select_and_mark : Bool :=
  let comment (fragment : String) := (seen fragment).map (·.comment)
  comment "comment=two" == some (some (0, 1)) && comment "comment=two&page=2" == some (some (0, 1))
    && comment "page=2&comment=two" == some none && comment "comment=three" == some none
    && (seen "highlight=10,30,20,50&page=2&highlight=0,1,2,3").map (·.highlights) == some [(0, ⟨10, 50, 30, 80⟩), (1, ⟨0, 97, 1, 98⟩)]
    && (seen "page=2&ef=x.html&a=1&page=1").map (fun state => (state.page, state.embedded.map (·.2))) == some (1, some "a=1&page=1")
    && (seen "ef=y.html").map (·.embedded.isSome) == some false

#guard fragments_select_and_mark

/-- spec 070 FR18: the first whole word that is one of the list, with the place where it stands; large and small letters are the same. -/
def words_are_found : Bool :=
  let found (fragment : String) := (seen fragment).map (·.found)
  found "search=\"AB\"" == some (some (0, [⟨10, 50, 25, 60⟩])) && found "search=\"a\"" == some (some (0, [⟨10, 30, 20, 40⟩]))
    && found "search=\"x a ab\"" == some (some (0, [⟨10, 50, 25, 60⟩])) && found "search=\"b\"" == some none && found "search=ab" == some none

#guard words_are_found

/-- spec 070 FR18, FR16: the form has the data of a file in FDF, and one in XFDF stops with its name. -/
def fragments_bring_data : Bool :=
  let value (fragment : String) : Option (Option String) := do
    let file := (← seen fragment).file
    return (file.form?).toOption.join.bind fun form => (form.field? "who").bind fun field => (field.text? file.place).toOption.join
  value "fdf=data.fdf" == some (some "Eve") && value "fdf=none.fdf" == some (some "Ada")
    && (do return (opened (← document?) viewer "fdf=data.xfdf") matches .error (.unsupported _)) == some true

#guard fragments_bring_data

/-- spec 070 FR18, FR16: a document begins as it says itself, and then the fragment counts; and what fits a page that is turned by a quarter
fits it as it is seen. -/
def documents_begin_as_they_say : Bool :=
  let begins := document? [("OpenAction", .array [.reference 4 0, name "FitH", .integer 50])]
  let turned := file? [] [("Rotate", .integer 90), ("CropBox", integers [0, 0, 50, 100])]
  window "" begins == some (1, some ⟨0, 50, 2⟩) && window "zoom=100" begins == some (1, some ⟨0, 50, 1⟩)
    && window "page=1" begins == some (0, none)
    -- It is 100 wide and 50 high then, and its lower left corner is above on the left.
    && window "view=Fit" turned == some (0, some ⟨0, 0, 2⟩) && window "zoom=100,10,20" turned == some (0, some ⟨20, 10, 1⟩)
    && window "view=FitV,30" turned == some (0, some ⟨0, 0, 2⟩)

#guard documents_begin_as_they_say

end Pdf.FragmentTest
