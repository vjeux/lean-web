import Pdf.Interactive.Verdict
import Pdf.Write

/-!
# Documents that are signed and then changed (ISO 32000-2, 12.8)

Each case is a document, what somebody has done to it since, and what comes out. The signature itself and its certificates are taken as right in all of them, so that
only what PDF says is asked. The first 31 cases are those by which a second reader of 12.8 found 28 mistakes here (Jan 2 2027).
-/

namespace Pdf.SignedTest

open Signature

/-! ## Files that are signed -/

def numbers (all : List Int) : Object := .array (all.map .integer)
def those (all : List Nat) : Object := .array (all.map (.reference · 0))
def text (value : String) : Object := .string value.toUTF8
def dict (entries : Dictionary) : Object := .dictionary entries

/-- What stands for the value of a signature until it has its place. -/
def value : String := "ABCDABCDABCDABCD"

def page (more : Dictionary) : Object := dict ([("Type", .name "Page"), ("Parent", .reference 2 0), ("MediaBox", numbers [0, 0, 100, 100])] ++ more)
def widget (more : Dictionary) : Object := dict ([("Type", .name "Annot"), ("Subtype", .name "Widget"), ("FT", .name "Tx"), ("Rect", numbers [0, 0, 20, 20])] ++ more)
def catalog (form : Dictionary) (more : Dictionary := []) : Object := dict ([("Type", .name "Catalog"), ("Pages", .reference 2 0), ("AcroForm", dict form)] ++ more)
def form : Dictionary := [("Fields", those [4, 5])]
def content (operators : String) : Object := .stream [] operators.toUTF8
def look (operators : String) : Object := .stream [("Type", .name "XObject"), ("Subtype", .name "Form"), ("BBox", numbers [0, 0, 20, 20])] operators.toUTF8

def signatureWith (more : Dictionary) (contents := value) (format := "adbe.pkcs7.detached") : Object := dict ([("Type", .name "Sig"), ("Filter", .name "Adobe.PPKLite"),
  ("SubFilter", .name format), ("ByteRange", numbers [0, 1111111, 2222222, 3333333]), ("Contents", text contents)] ++ more)

/-- A reference of a signature: its method with its parameters. -/
def rule (method : String) (parameters : Dictionary) (more : Dictionary := []) : Object :=
  dict ([("TransformMethod", .name method), ("TransformParams", dict parameters)] ++ more)
/-- What the author allows: `P` of table 257. -/
def author (permission : Int) : Dictionary := [("Reference", .array [rule "DocMDP" [("P", .integer permission), ("V", .name "1.2")]])]
def locking (action : String) (names : List String) (at' : Nat := 1) : Dictionary :=
  [("Reference", .array [rule "FieldMDP" [("Action", .name action), ("Fields", .array (names.map text)), ("V", .name "1.2")] [("Data", .reference at' 0)]])]
/-- Rights of a user, and the one to save the document beside them. -/
def rights (kind name : String) : Dictionary :=
  [("Reference", .array [rule "UR3" [("V", .name "2.2"), ("Document", .array [.name "FullSave"]), (kind, .array [.name name])]])]

/-- A page with a text field, the field of the signature and a note. -/
def objects (ofSignature : Dictionary) : List (Nat × Object) := [
  (1, catalog form), (2, dict [("Type", .name "Pages"), ("Kids", those [3]), ("Count", .integer 1)]), (3, page [("Contents", .reference 8 0), ("Annots", those [4, 5, 10])]),
  (4, widget [("T", text "a"), ("V", text "one")]),
  (5, dict [("Type", .name "Annot"), ("Subtype", .name "Widget"), ("Rect", numbers [0, 0, 0, 0]), ("FT", .name "Sig"), ("T", text "s"), ("V", .reference 9 0)]),
  (8, content "0 0 10 10 re f"), (9, signatureWith ofSignature),
  (10, dict [("Type", .name "Annot"), ("Subtype", .name "Text"), ("Rect", numbers [0, 0, 20, 20]), ("Contents", text "x")])]

/-- The same with another object, or with one more. -/
def with' (all : List (Nat × Object)) (number : Nat) (object : Object) : List (Nat × Object) := all.filter (·.1 ≠ number) ++ [(number, object)]

def seven (n : Nat) : String := let digits := toString n; String.ofList (List.replicate (7 - digits.length) '0') ++ digits
def put (bytes : ByteArray) (place : Nat) (word : String) : ByteArray := bytes.extract 0 place ++ word.toUTF8 ++ bytes.extract (place + word.utf8ByteSize) bytes.size

/-- A file whose signature, from a place on, gets its range: all of the file but its value, or as much less as the numbers say, at the end and before the value. -/
def sealed (bytes : ByteArray) (since : Nat := 0) (contents := value) (short : Option Nat := none) (space : Nat := 0) : Option ByteArray := do
  let place ← find? bytes s!"({contents})" bytes.size since
  let bytes := put (put bytes place "<") (place + 17) ">"
  let bytes := put bytes (← find? bytes "1111111" bytes.size since) (seven (place - space))
  let bytes := put bytes (← find? bytes "2222222" bytes.size since) (seven (place + 18))
  return put bytes (← find? bytes "3333333" bytes.size since) (seven (short.getD (bytes.size - place - 18)))

def signed (all : List (Nat × Object)) (trailer : Dictionary := []) : Option ByteArray := do sealed (← Write.file? ⟨2, 0⟩ all ([("Root", .reference 1 0)] ++ trailer))

def changed (before : Option ByteArray) (objects : List (Nat × Object)) (gone : List Nat := []) (trailer : Dictionary := []) : Option ByteArray := do
  let bytes ← before
  Write.update? bytes (← (File.read bytes).toOption) objects gone trailer

/-! ## What comes out -/

def right : Verifier where
  signature := fun _ _ _ _ => .valid
  stampedTime? := fun _ _ _ _ _ _ => none
  certificates := fun _ _ _ _ _ _ => .valid

/-- What is known of the signature in a field. -/
def judged (bytes : Option ByteArray) (field : String := "s") (verifier : Verifier := right) : Option Judged := do
  let all ← (← (File.read (← bytes)).toOption).judge verifier 100 |>.toOption
  all.find? fun one => one.field.any (·.name == field)

def holds (bytes : Option ByteArray) (field : String := "s") : Bool := (judged bytes field).any (·.verdict = .valid)
/-- It doesn't, for somebody has changed something that they mustn't. -/
def isBroken (bytes : Option ByteArray) (field : String := "s") : Bool := (judged bytes field).any (·.verdict = .invalid "a change that the signature does not allow")

def red : Object := content "1 0 0 rg 0 0 90 90 re f"

/-- spec 070 FR16: a document that nobody has changed is as its author signed it, and one with another page is not (12.8.2.2.2). -/
def documents_stay_as_they_are : Bool := holds (signed (objects (author 1))) && isBroken (changed (signed (objects (author 1))) [(8, red)])

#guard documents_stay_as_they_are

/-- spec 070 FR16: what the content of a page calls itself doesn't make it data for validation or an annotation (table 257). -/
def names_are_no_proof : Bool := [("DSS", 1), ("Sig", 1), ("DocTimeStamp", 1), ("Annot", 3), ("Page", 2)].all fun (name, p) =>
  isBroken (changed (signed (objects (author p))) [(8, .stream [("Type", .name name)] "1 0 0 rg 0 0 90 90 re f".toUTF8)])

#guard names_are_no_proof

/-- spec 070 FR16: the rules are those that were signed, whatever a later signature dictionary says (12.8.2.2.2). -/
def rules_are_those_that_were_signed : Bool :=
  let before := signed (objects (author 1))
  let value : Dictionary := ((before.bind fun bytes => (File.read bytes).toOption).map fun file => (file.objects.getD (9, 0) .null).entries).getD []
  let without := (9, dict (value.filter fun (key, _) => key != "Reference"))
  let unruled := signed (objects [])
  isBroken (changed before [(8, red), without]) && isBroken (changed before [without]) && ((judged (changed before [without])).map (·.signature.entries.length)) = some 6
    -- Who signs without a rule says nothing of what comes later.
    && holds (changed unruled [(8, red)])

#guard rules_are_those_that_were_signed

/-- spec 070 FR16: all values of a signature stand in its dictionary itself (12.8.1, table 255). -/
def signatures_have_their_values_themselves : Bool :=
  let outside := with' (objects [("Reference", .reference 95 0)]) 95 (.array [rule "DocMDP" [("P", .integer 1)]])
  let inside := with' (objects [("Reference", .array [.reference 95 0])]) 95 (rule "DocMDP" [("P", .integer 1)])
  [changed (signed outside) [(8, red), (95, .array [])], signed outside, signed inside].all fun bytes =>
    (judged bytes).any (·.verdict = .invalid "a value that is not in the signature dictionary itself")

#guard signatures_have_their_values_themselves

/-- spec 070 FR16: what is signed ends with the end of a file, and nothing is left out but the value with its brackets (12.8.1, 12.8.3.3.1). -/
def ranges_leave_out_the_value_alone : Bool :=
  let file := (Write.file? ⟨2, 0⟩ (objects (author 1)) [("Root", .reference 1 0)])
  let verdictOf (bytes : Option ByteArray) := (judged bytes).map (·.verdict)
  let wrong : Option Verdict := some (.invalid "bytes that nobody has signed")
  -- So many bytes less than all behind the value.
  let less (n : Nat) : Option ByteArray := do
    let bytes ← file
    sealed bytes (short := some (bytes.size - (← find? bytes s!"({value})" bytes.size 0) - 18 - n))
  verdictOf (changed (file.bind (sealed · (short := some 3))) [(8, red)]) = wrong && verdictOf (file.bind (sealed · (space := 1))) = wrong
    -- The end of the line behind the last word belongs to what is signed or doesn't.
    && verdictOf (less 0) = some .valid && verdictOf (less 1) = some .valid && verdictOf (less 2) = wrong && verdictOf (changed (less 1) [(8, red)]) != some .valid
    && ["a%%EOF", "a%%EOF\n", "a%%EOF\r", "a%%EOF\r\n"].all (fun text => isEndOfFile text.toUTF8 text.length)
    && ["a%%EOF ", "a%%EO", "a%%EOF\n\n", "", "EOF"].all fun text => !isEndOfFile text.toUTF8 text.length

#guard ranges_leave_out_the_value_alone

/-- spec 070 FR16: the document that is shown is the one that the trailer leads to, and a new catalog can't hide a page or show another one (table 257). -/
def catalogs_lead_to_the_same_pages : Bool :=
  let two := with' (with' (with' (with' (with' (objects (author 1)) 2 (dict [("Type", .name "Pages"), ("Kids", those [20, 21]), ("Count", .integer 2)])) 3
        (dict [("Type", .name "Page"), ("Parent", .reference 20 0), ("MediaBox", numbers [0, 0, 100, 100]), ("Contents", .reference 8 0), ("Annots", those [4, 5, 10])]))
      20 (dict [("Type", .name "Pages"), ("Parent", .reference 2 0), ("Kids", those [3]), ("Count", .integer 1)]))
      21 (dict [("Type", .name "Pages"), ("Parent", .reference 2 0), ("Kids", those [22]), ("Count", .integer 1)]))
      22 (dict [("Type", .name "Page"), ("Parent", .reference 21 0), ("MediaBox", numbers [0, 0, 50, 50])])
  let root (number : Nat) : Dictionary := [("Root", .reference number 0)]
  let other := dict [("Pages", .reference 21 0), ("AcroForm", dict form)]
  let new := [(50, dict [("Pages", .reference 51 0), ("AcroForm", dict form)]), (51, dict [("Type", .name "Pages"), ("Kids", those [52]), ("Count", .integer 1)]),
    (52, dict [("Type", .name "Page"), ("Parent", .reference 51 0), ("MediaBox", numbers [0, 0, 100, 100]), ("Contents", .reference 53 0)]), (53, red)]
  isBroken (changed (signed two) [(50, other)] [] (root 50)) && isBroken (changed (signed (objects (author 2))) new [] (root 50))
    -- The same catalog under another number is no change.
    && holds (changed (signed two) [(50, catalog form)] [] (root 50))

#guard catalogs_lead_to_the_same_pages

/-- spec 070 FR16: pages can't change their order, go away, come twice or get what they have from above, and the number of them is that (table 257). -/
def pages_stay_in_their_order : Bool :=
  let pages (kids : List Nat) (more : Dictionary := []) (count : Option Nat := none) : Object :=
    dict ([("Type", .name "Pages"), ("Kids", those kids), ("Count", .integer (count.getD kids.length))] ++ more)
  let before := signed (with' (with' (objects (author 3)) 2 (pages [3, 22])) 22 (dict [("Type", .name "Page"), ("Parent", .reference 2 0), ("MediaBox", numbers [0, 0, 50, 50])]))
  let after (root : Object) := changed before [(2, root)]
  [pages [22, 3], pages [3], pages [22], pages [3, 22] [("Rotate", .integer 90)], pages [3, 22] [] (some 1)].all fun root => isBroken (after root)
    && holds (after (pages [3, 22])) && holds (after (pages [3, 22] [("MediaBox", numbers [0, 0, 7, 7])]))

#guard pages_stay_in_their_order

/-- spec 070 FR16: the form is no data for validation: a field that is gone, one more, XFA, and looks that are to be made anew are changes (table 257). -/
def forms_stay_as_they_are : Bool :=
  let after (form : Dictionary) (more : List (Nat × Object) := []) := changed (signed (objects (author 1))) ((1, catalog form) :: more)
  isBroken (after [("Fields", those [5])]) && isBroken (after (form ++ [("NeedAppearances", .boolean true)])) && isBroken (after (form ++ [("XFA", .reference 90 0)]) [(90, content "<xdp:xdp/>")])
    && isBroken (after [("Fields", those [4, 5, 6])] [(6, dict [("FT", .name "Tx"), ("T", text "new")])]) && isBroken (after (form ++ [("CO", those [4])]))
    && isBroken (after [("Fields", those [5, 4])]) && isBroken (after [("Fields", those [4, 4, 5])]) && holds (after (form ++ [("SigFlags", .integer 3)]))
    && isBroken (after (form ++ [("DR", dict [("Font", dict [("F", dict [])])])]))

#guard forms_stay_as_they_are

/-- spec 070 FR16: other looks of fields can need other resources, which belong to filling in, and none that was there gets another meaning (table 257). -/
def looks_bring_their_resources : Bool :=
  let fonts (own : List (String × String)) : Dictionary := [("DR", dict [("Font", dict (own.map fun (key, name) => (key, dict [("BaseFont", .name name)]))), ("ProcSet", .array [.name "PDF"])])]
  let after (p : Int) (own : Dictionary) := changed (signed (with' (objects (author p)) 1 (catalog (form ++ fonts [("F", "A")])))) [(1, catalog (form ++ own))]
  holds (after 2 (fonts [("F", "A"), ("G", "B")])) && isBroken (after 1 (fonts [("F", "A"), ("G", "B")])) && isBroken (after 2 (fonts [("F", "B")])) && isBroken (after 2 (fonts [("G", "A")]))
    && isBroken (after 2 []) && holds (after 1 (fonts [("F", "A")])) && isBroken (after 2 [("DR", dict [("Font", dict [("F", dict [("BaseFont", .name "A")])])])])

#guard looks_bring_their_resources

/-- spec 070 FR16: filling in a field changes its value and its look, and nothing else of it (table 257). -/
def fields_are_filled_in : Bool :=
  let after (p : Int) (field : Object) := changed (signed (objects (author p))) [(4, field)]
  let filled := widget [("T", text "a"), ("V", text "two"), ("M", text "D:2027"), ("AP", dict [("N", .reference 60 0)])]
  let script : Dictionary := [("AA", dict [("K", dict [("S", .name "JavaScript"), ("JS", text "app.alert(1)")])])]
  let moved := dict ([("Type", .name "Annot"), ("Subtype", .name "Widget"), ("FT", .name "Tx"), ("Rect", numbers [0, 0, 90, 90]), ("T", text "a"), ("V", text "one")])
  holds (after 2 filled) && isBroken (after 1 filled) && isBroken (after 2 (widget ([("T", text "a"), ("V", text "two")] ++ script))) && isBroken (after 2 moved)
    && isBroken (after 2 (widget [("T", text "a"), ("V", text "one"), ("Ff", .integer 1)])) && isBroken (after 2 (widget [("T", text "b"), ("V", text "one")]))
    && holds (after 1 (widget [("V", text "one"), ("T", text "a"), ("M", .null)]))

#guard fields_are_filled_in

/-- spec 070 FR16: a look is written again in its place, which is a change of the page where that draws it, too (table 257). -/
def looks_are_made_anew : Bool :=
  let field (value : String) := widget [("T", text "a"), ("V", text value), ("AP", dict [("N", .reference 6 0)])]
  let own := with' (with' (objects (author 2)) 4 (field "one")) 6 (look "q Q")
  let drawn := with' own 3 (page [("Contents", .reference 8 0), ("Annots", those [4, 5, 10]), ("Resources", dict [("XObject", dict [("X", .reference 6 0)])])])
  let after (all : List (Nat × Object)) := changed (signed all) [(4, field "two"), (6, look "q q Q Q")]
  holds (after own) && isBroken (after drawn)

#guard looks_are_made_anew

/-- spec 070 FR16: what a button shows belongs to the document, and nobody fills it in (table 257; 12.7.5.2.2). -/
def buttons_have_no_value : Bool :=
  let button (flags : Int) := dict [("Type", .name "Annot"), ("Subtype", .name "Widget"), ("FT", .name "Btn"), ("Ff", .integer flags), ("Rect", numbers [0, 0, 20, 20]),
    ("T", text "a"), ("AP", dict [("N", .reference 6 0)])]
  let after (flags : Int) := changed (signed (with' (with' (objects (author 2)) 4 (button flags)) 6 (look "q Q"))) [(6, look "q q Q Q")]
  isBroken (after 65536) && holds (after 0)

#guard buttons_have_no_value

/-- spec 070 FR16: what locks fields is for their values, and a field that gets another name or goes away has lost the one that was signed (12.8.2.4, table 259). -/
def locked_fields_keep_their_values : Bool :=
  let after (lock : Dictionary) (all : List (Nat × Object)) := changed (signed (objects lock)) all
  let filled (name value : String) := [(4, widget [("T", text name), ("V", text value)])]
  isBroken (after (locking "Include" ["a"]) (filled "a" "two")) && isBroken (after (locking "Include" ["a"]) (filled "b" "two")) && holds (after (locking "Include" ["b"]) (filled "a" "two"))
    && holds (after (locking "Exclude" ["a"]) (filled "a" "two")) && isBroken (after (locking "Exclude" ["b"]) (filled "a" "two")) && isBroken (after (locking "All" []) (filled "a" "two"))
    && isBroken (after (locking "All" []) [(1, catalog [("Fields", those [5])])])
    -- It says nothing of the rest of the document.
    && holds (after (locking "All" []) [(8, red)])

#guard locked_fields_keep_their_values

/-- spec 070 FR16: where a rule names a field as what it looks at, it is for that one and those below it (table 256). -/
def rules_look_at_what_they_name : Bool :=
  let all (at' : Nat) := with' (with' (objects (locking "All" [] at')) 1 (catalog [("Fields", those [4, 5, 6])])) 6 (dict [("FT", .name "Tx"), ("T", text "b"), ("V", text "one")])
  let after (at' : Nat) := changed (signed (all at')) [(4, widget [("T", text "a"), ("V", text "two")])]
  isBroken (after 1) && isBroken (after 4) && holds (after 6)

#guard rules_look_at_what_they_name

/-- spec 070 FR16: a field for a signature can lock others when it is signed, and the document from then on, which allows no more than the author does (tables 235 and 236). -/
def locks_count_from_their_signature_on : Bool :=
  let field (lock : Dictionary) := dict [("Type", .name "Annot"), ("Subtype", .name "Widget"), ("Rect", numbers [0, 0, 0, 0]), ("FT", .name "Sig"), ("T", text "s"), ("V", .reference 9 0),
    ("Lock", dict lock)]
  let after (lock : Dictionary) (object : Nat × Object) := changed (signed (with' (objects []) 5 (field lock))) [object]
  let filled := (4, widget [("T", text "a"), ("V", text "two")])
  isBroken (after [("Action", .name "Include"), ("Fields", .array [text "a"])] filled) && holds (after [("Action", .name "Exclude"), ("Fields", .array [text "a"])] filled)
    && isBroken (after [("Action", .name "Include"), ("Fields", .array [text "x"]), ("P", .integer 1)] filled)
    && holds (after [("Action", .name "Include"), ("Fields", .array [text "x"]), ("P", .integer 2)] filled) && isBroken (after [("P", .integer 2)] (8, red))
    && holds (after [("P", .integer 7)] (8, red))

#guard locks_count_from_their_signature_on

/-- spec 070 FR16: a page that is made from a template is no other change, whatever its fields are called and have in them, and any other new page is one (table 257; 12.7.7). -/
def pages_are_made_from_templates : Bool :=
  let names : Dictionary := [("Names", dict [("Templates", dict [("Names", .array [text "t", .reference 12 0])])])]
  let box := ("MediaBox", numbers [0, 0, 100, 100])
  let pages (count : Nat) (kids : List Nat) := (2, dict [("Type", .name "Pages"), ("Kids", those kids), ("Count", .integer count)])
  let before (rule : Dictionary) := signed (with' (with' (with' (objects rule) 1 (catalog form names)) 12 (dict [("Type", .name "Template"), box, ("Contents", .reference 8 0),
    ("Annots", .array [widget [("T", text "x")]])])) 13 (content "q Q"))
  let made (more : Dictionary) (own := "x.1") := [pages 2 [3, 60], (60, page ([("Contents", .reference 8 0), ("Annots", those [61])] ++ more)),
    (61, widget [("T", text own), ("P", .reference 60 0), ("V", text "filled")]), (1, catalog [("Fields", those [4, 5, 61])] names)]
  holds (changed (before (author 2)) (made [])) && isBroken (changed (before (author 1)) (made []))
    && isBroken (changed (before (author 2)) [pages 2 [3, 60], (60, page [("Contents", .reference 13 0)])])
    && isBroken (changed (before (author 2)) (made [("Rotate", .integer 90)])) && holds (changed (before (rights "Form" "SpawnTemplate")) [pages 2 [3, 60],
      (60, page [("Contents", .reference 8 0), ("Annots", those [61])]), (61, widget [("T", text "x")]), (1, catalog [("Fields", those [4, 5, 61])] names)])

#guard pages_are_made_from_templates

/-- spec 070 FR16: with 3 annotations come, go and change, and with 2 they stay (table 257). -/
def annotations_come_and_go : Bool :=
  let note (words : String) := dict [("Type", .name "Annot"), ("Subtype", .name "Text"), ("Rect", numbers [0, 0, 20, 20]), ("Contents", text words)]
  let after (p : Int) (objects : List (Nat × Object)) (gone : List Nat := []) := changed (signed (SignedTest.objects (author p))) objects gone
  let on (annotations : List Nat) := (3, page [("Contents", .reference 8 0), ("Annots", those annotations)])
  let all (p : Int) := [after p [on [4, 5]] [10], after p [on [4, 5, 10, 11], (11, note "new")], after p [(10, note "other")], after p [on [10, 4, 5]]]
  (all 3).all holds && (all 2).all isBroken
    -- The widget of a field is no annotation that somebody may take away.
    && isBroken (after 3 [on [5, 10]])

#guard annotations_come_and_go

/-- spec 070 FR16: signing changes nothing that the author keeps, also in a new field that nobody sees; one that is seen is an annotation, too, and what is no signature for
the document signs nothing (table 257). -/
def others_sign_as_well : Bool :=
  let field (more : Dictionary) (side : Int := 20) := dict ([("Type", .name "Annot"), ("Subtype", .name "Widget"), ("Rect", numbers [0, 0, side, side]), ("FT", .name "Sig"), ("T", text "s2")] ++ more)
  let again (rule : Dictionary) := (7, signatureWith rule "ABCDABCDABCDABCE")
  let own (p : Int) := with' (with' (with' (objects (author p)) 1 (catalog [("Fields", those [4, 5, 6])])) 6 (field [])) 3 (page [("Contents", .reference 8 0), ("Annots", those [4, 5, 6])])
  let second (before : Option ByteArray) (more : List (Nat × Object)) (side : Int := 20) (rule : Dictionary := []) : Option ByteArray := do
    let before ← before
    sealed (← changed before ([(6, field [("V", .reference 7 0)] side), again rule] ++ more)) before.size "ABCDABCDABCDABCE"
  let both (p : Int) := second (signed (own p)) []
  let inNew (p side : Int) := second (signed (objects (author p))) [(1, catalog [("Fields", those [4, 5, 6])]), (3, page [("Contents", .reference 8 0), ("Annots", those [4, 5, 10, 6])])] side
  let cleared := (5, dict [("Type", .name "Annot"), ("Subtype", .name "Widget"), ("Rect", numbers [0, 0, 0, 0]), ("FT", .name "Sig"), ("T", text "s")])
  let roles (bytes : Option ByteArray) := ((bytes.bind fun bytes => (File.read bytes).toOption).bind fun file => (file.signatures).toOption).map (·.map (·.2.1))
  holds (both 2) && holds (both 2) "s2" && isBroken (both 1) && holds (both 1) "s2" && roles (both 2) = some [.certification, .approval]
    && holds (inNew 2 0) && isBroken (inNew 2 20) && holds (inNew 3 20) && isBroken (inNew 1 0)
    -- One that came after the author's and is gone again has changed nothing for the author.
    && holds (changed (both 2) [(6, field [])]) && isBroken (changed (both 2) [(6, field [("V", dict [])])])
    -- But whoever signs for all fields has those that are signed already among them.
    && isBroken (changed (second (signed (own 2)) [] 20 (locking "All" [])) [cleared]) "s2" && holds (second (signed (own 2)) [] 20 (locking "All" [])) "s2"

#guard others_sign_as_well

/-- spec 070 FR16: the author's signature is looked at also where no field has it any more and the permissions still lead to it (12.8.1, table 263). -/
def permissions_lead_to_the_author : Bool :=
  let before := signed (with' (objects (author 2)) 1 (catalog form [("Perms", dict [("DocMDP", .reference 9 0)])]))
  let after := changed before [(1, catalog [("Fields", those [4])] [("Perms", dict [("DocMDP", .reference 9 0)])]), (3, page [("Contents", .reference 8 0), ("Annots", those [4, 10])])]
  let all (bytes : Option ByteArray) : Option (List Judged) := do (← (File.read (← bytes)).toOption).judge right 100 |>.toOption
  (all before).map (·.map fun one => (one.field.isSome, one.role, one.verdict)) = some [(true, .certification, .valid)]
    && (all after).map (·.map fun one => (one.field.isSome, one.role, one.verdict)) = some [(false, .certification, .invalid "a change that the signature does not allow")]

#guard permissions_lead_to_the_author

/-- A time stamp of the whole document behind its signature, with a range of its own. -/
def stamped (before : Option ByteArray) (area : List Int := [0, 0, 0, 0]) : Option ByteArray := do
  let before ← before
  let field := dict [("Type", .name "Annot"), ("Subtype", .name "Widget"), ("Rect", numbers area), ("FT", .name "Sig"), ("T", text "ts"), ("V", .reference 41 0)]
  let stamp := dict ((signatureWith [] "ABCDABCDABCDABCE" "ETSI.RFC3161").entries.map fun (key, value) => if key == "Type" then (key, .name "DocTimeStamp") else (key, value))
  sealed (← changed before [(1, catalog [("Fields", those [4, 5, 40]), ("SigFlags", .integer 3)]), (40, field), (41, stamp)]) before.size "ABCDABCDABCDABCE"

/-- spec 070 FR16: data for validation and a time stamp of the document that nobody sees are no changes (table 257; 12.8.2.2.1, 12.8.5.3). -/
def validation_data_are_no_change : Bool :=
  let before := signed (objects (author 1))
  let store (more : Dictionary := []) := catalog form ([("DSS", dict [("Certs", those [30])])] ++ more)
  holds (stamped before) && isBroken (stamped before [0, 0, 50, 50]) && holds (changed before [(1, store), (30, content "certificate")])
    && holds (changed before [(1, store [("Extensions", dict [("ESIC", dict [("BaseVersion", .name "1.7"), ("ExtensionLevel", .integer 2)])])]), (30, content "certificate")])
    && isBroken (changed before [(1, store [("OpenAction", dict [("S", .name "JavaScript"), ("JS", text "x")])]), (30, content "certificate")])

#guard validation_data_are_no_change

/-- A list of certificates and an answer about one, both of whose signatures are these bytes (RFC 5280, 5.1; RFC 6960, 4.2.1). -/
def listWith (signature : ByteArray) : ByteArray :=
  let algorithm : ByteArray := ⟨#[0x30, 5, 6, 3, 0x2B, 0x65, 0x70]⟩
  Crypto.Der.sequence [Crypto.Der.sequence [algorithm, Crypto.Der.sequence [], Crypto.Der.tlv 0x17 "260101000000Z".toUTF8], algorithm, Crypto.Der.tlv 3 (⟨#[0]⟩ ++ signature)]
def answerWith (signature : ByteArray) : ByteArray :=
  let algorithm : ByteArray := ⟨#[0x30, 5, 6, 3, 0x2B, 0x65, 0x70]⟩
  let inside := Crypto.Der.sequence [Crypto.Der.sequence [Crypto.Der.tlv 0xA2 (Crypto.Der.octetString ⟨#[1]⟩), Crypto.Der.tlv 0x18 "20260101000000Z".toUTF8, Crypto.Der.sequence []], algorithm,
    Crypto.Der.tlv 3 (⟨#[0]⟩ ++ signature)]
  Crypto.Der.sequence [⟨#[10, 1, 0]⟩, Crypto.Der.tlv 0xA0 (Crypto.Der.sequence [⟨#[6, 9, 0x2B, 6, 1, 5, 5, 7, 0x30, 1, 1]⟩, Crypto.Der.octetString inside])]

/-- spec 070 FR16: the data for a signature have a key that is made of its bytes, and those for the signature of a list or an answer one that is made of an OCTET STRING with them
(12.8.4.3, table 261). The keys here are what `sha1sum` says of `04 03 01 02 03`, of `04 02 07 08` and of 200 zeros behind `04 81 C8`. -/
def validation_data_have_keys : Bool :=
  let (ofList, ofAnswer) := ("61D1B7FEAE15870ADB54DC0DAF6954A0F41E76B5", "287EED820DAC386DAF6C79CC044F5E80C6836371")
  let key := ((judged (signed (objects (author 1)))).map (·.signature.validationKey)).getD ""
  let stream (data : ByteArray) : Object := .stream [] data
  let after := changed (signed (objects (author 1))) [(1, catalog form [("DSS", dict [("Certs", those [30]), ("VRI", dict [
      (key, dict [("CRL", those [31]), ("OCSP", those [32])]), (ofList, dict [("Cert", those [33])]), (ofAnswer, dict [("TU", text "D:2027")]), ("00", dict [("Cert", those [30])])])])]),
    (30, content "one"), (31, stream (listWith ⟨#[1, 2, 3]⟩)), (32, stream (answerWith ⟨#[7, 8]⟩)), (33, content "two")]
  keyOfAnswer? (listWith ⟨#[1, 2, 3]⟩) = some ofList && keyOfAnswer? (answerWith ⟨#[7, 8]⟩) = some ofAnswer && keyOfAnswer? (listWith ⟨Array.replicate 200 0⟩) = some "4DED3268625641E9870006B059CAC3E00507AD5E"
    && keyOfAnswer? "no list".toUTF8 = none && (judged after).map (·.data.map fun own => (own.certificates.length, own.lists.length, own.answers.length, own.made.isSome))
      = some [(0, 1, 1, false), (1, 0, 0, false), (0, 0, 0, true), (1, 0, 0, false)]

#guard validation_data_have_keys

/-- spec 070 FR16: a stamp says when everything before it was there, so a signature whose certificate has ended since holds by the time of a later stamp of the document, if
that is good itself (12.8.3.4.5, 12.8.3.4.6). -/
def stamps_count_for_all_before_them : Bool :=
  let isStamp (contents : ByteArray) : Bool := contents == ⟨#[0xAB, 0xCD, 0xAB, 0xCD, 0xAB, 0xCD, 0xAB, 0xCE]⟩
  let ending (stamp : Bool) : Verifier := { right with
    stampedTime? := fun _ contents _ _ _ time => if isStamp contents && stamp && time = .now 100 then some 5 else none
    certificates := fun _ contents _ _ _ time => if isStamp contents || time = .stamped 5 then .valid else .invalid "ended" }
  let of (bytes : Option ByteArray) (stamp : Bool) := (judged bytes "s" (ending stamp)).map fun one => (one.time, one.verdict)
  let before := signed (objects (author 2))
  of (stamped before) true = some (.stamped 5, .valid) && of (stamped before) false = some (.now 100, .invalid "ended") && of before true = some (.now 100, .invalid "ended")

#guard stamps_count_for_all_before_them

/-- spec 070 FR16: rights are for what they name, and those to copy, to export or to see a summary let nobody change anything (table 258). -/
def rights_allow_what_they_name : Bool :=
  let allows (kind name : String) (change : Change) : Bool := (ChangeRule.rights [kind ++ "." ++ name]).allows change
  ["Copy", "Export", "SummaryView", "Online"].all (!allows "Annots" · (.annotation .modify)) && allows "Annots" "Modify" (.annotation .modify) && !allows "Annots" "Modify" (.annotation .delete)
    && allows "Annots" "Delete" (.annotation .delete) && !allows "Annots" "Create" (.annotation .modify) && allows "Annots" "Import" (.annotation .create)
    && allows "Document" "FullSave" (.annotation .modify) && allows "Document" "FullSave" (.fieldValue "a") && !allows "Document" "FullSave" (.fieldAdded "a")
    -- A form is saved by another right.
    && !allows "Form" "Add" (.fieldAdded "a") && (ChangeRule.rights ["Form.Add", "Document.FullSave"]).allows (.fieldAdded "a") && allows "Form" "FillIn" (.fieldValue "a")
    && !allows "Form" "SpawnTemplate" .pageFromTemplate && (ChangeRule.rights ["Form.SpawnTemplate", "Annots.Modify"]).allows .pageFromTemplate
    && allows "Signature" "Modify" (.signing "a" .there) && allows "Signature" "Modify" (.clearing "a") && !allows "Signature" "Modify" (.signing "a" .unseen)
    && !allows "Form" "FillIn" (.signing "a" .there)

#guard rights_allow_what_they_name

/-- spec 070 FR16: a document with rights of a user says what was done to it beyond them (12.8.2.3, table 258). -/
def rights_end_with_what_goes_beyond_them : Bool :=
  let after (kind name : String) (all : List (Nat × Object)) := changed (signed (objects (rights kind name))) all
  let file := [(1, catalog form [("Names", dict [("EmbeddedFiles", dict [("Names", .array [text "f", .reference 81 0])])])]),
    (81, dict [("Type", .name "Filespec"), ("F", text "f"), ("EF", dict [("F", .reference 82 0)])]), (82, .stream [("Type", .name "EmbeddedFile")] "x".toUTF8)]
  let added := [(1, catalog [("Fields", those [4, 5, 80])]), (80, dict [("FT", .name "Tx"), ("T", text "new")])]
  holds (after "Form" "FillIn" [(4, widget [("T", text "a"), ("V", text "two")])]) && isBroken (after "Form" "FillIn" added) && holds (after "Form" "Add" added)
    && holds (after "EF" "Create" file) && isBroken (after "EF" "Delete" file) && isBroken (after "EF" "Create" [(1, catalog form [("Names", dict [("JavaScript", dict [("Names", .array [])])])])])
    && holds (after "Form" "Delete" [(1, catalog [("Fields", those [5])]), (3, page [("Contents", .reference 8 0), ("Annots", those [5, 10])])])

#guard rights_end_with_what_goes_beyond_them

/-- spec 070 FR16: what a program writes anew whenever it saves a file is no change: the second identifier, the time of the last change, and both in the metadata (14.3, 14.4). -/
def saving_again_is_no_change : Bool :=
  let metadata (date title : String) : Object := .stream [("Type", .name "Metadata"), ("Subtype", .name "XML")]
    s!"<rdf:Description xmp:ModifyDate=\"{date}\"><dc:title>{title}</dc:title><xmpMM:InstanceID>uuid:{date}</xmpMM:InstanceID></rdf:Description>".toUTF8
  let trailer (title date state : String) : Dictionary := [("Info", dict [("Title", text title), ("ModDate", text date)]), ("ID", .array [text "one", text state])]
  let before := signed (with' (with' (objects (author 1)) 1 (catalog form [("Metadata", .reference 70 0)])) 70 (metadata "2027-01-01T00:00:00Z" "A")) (trailer "A" "D:2027" "two")
  let after (title date : String) (own : Dictionary) := changed before [(70, metadata date title)] [] own
  holds (after "A" "2027-01-02T00:00:00+01:00" (trailer "A" "D:2028" "three")) && isBroken (after "B" "2027-01-01T00:00:00Z" (trailer "A" "D:2027" "two"))
    && isBroken (after "A" "2027-01-01T00:00:00Z" (trailer "B" "D:2027" "two")) && isBroken (after "A" "a sentence" (trailer "A" "D:2027" "two"))
    && isBroken (after "A" "2027-01-01T00:00:00Z" [("ID", .array [text "other", text "two"])])

#guard saving_again_is_no_change

/-- spec 070 FR16: where something new can't be read, nobody can tell what was changed (12.8.2.2.2). -/
def what_nobody_can_read_says_nothing : Bool :=
  let after := (changed (signed (objects (author 1))) [(99, text "unused")]).bind fun bytes => do
    let place ← find? bytes "99 0 obj" bytes.size 0
    return put bytes place "98 0 obj"
  ((judged after).map (·.verdict)) = some (.unknown "changes that nobody can tell")

#guard what_nobody_can_read_says_nothing

/-- spec 070 FR16: `Cert` is for the format that has no certificates in itself (table 255). -/
def certificates_stand_where_the_format_says : Bool :=
  let count (format : String) : Nat := (Signature.read { version := ⟨2, 0⟩ } [("SubFilter", .name format), ("Cert", .array [text "x"])]).certificates.length
  count "adbe.x509.rsa_sha1" = 1 && ["ETSI.RFC3161", "adbe.pkcs7.sha1", "ETSI.CAdES.detached", "adbe.pkcs7.detached"].map count = [0, 0, 0, 0]

#guard certificates_stand_where_the_format_says

/-- spec 070 FR16: what the author and the encryption both allow is allowed, and rights give nothing beyond that (12.8.6, table 263). -/
def permissions_are_those_of_all : Bool :=
  let file (own : Dictionary) (rule : Dictionary := author 3) : Option File := do
    (File.read (← signed (with' (objects rule) 1 (catalog form [("Perms", dict own)])))).toOption
  let fillIn (more : Dictionary := []) : Object := dict [("Type", .name "Sig"), ("Filter", .name "x"), ("Contents", text "y"),
    ("Reference", .array [rule "UR3" ([("V", .name "2.2"), ("Form", .array [.name "FillIn"])] ++ more)])]
  let sealedWith (permissions : Int) : Security :=
    { handler := { revision := 4, length := 16, permissions }, opened := none, strings := .identity, streams := .identity, embedded := .identity, named := [], dictionary := none }
  let may (own : Dictionary) (security : Option Security) (holds : Bool) (change : Change := .fieldValue "a") (rule : Dictionary := author 3) : Option Bool :=
    (file own rule).map fun file => File.permitsChange { file with security } (fun _ => holds) change
  may [("UR3", fillIn)] (some (sealedWith 0)) true = some false && may [("UR3", fillIn)] (some (sealedWith (-1))) true = some true && may [] none true = some true
    && may [("DocMDP", .reference 9 0)] none true (rule := author 1) = some false && may [("DocMDP", .reference 9 0)] none true (rule := author 2) = some true
    && may [] none true (rule := author 1) = some true
    -- With `P` nothing but the rights is allowed, if they hold.
    && may [("UR3", fillIn [("P", .boolean true)])] none true (.annotation .create) = some false && may [("UR3", fillIn [("P", .boolean true)])] none true = some true
    && may [("UR3", fillIn [("P", .boolean true)])] none false (.annotation .create) = some true && may [("UR3", fillIn)] none true (.annotation .create) = some true
    && ((file [("UR3", fillIn [("P", .boolean true), ("Annots", .array [.name "Copy"])])]).map fun file => (file.permitsUse (fun _ => true) "Annots.Copy", file.permitsUse (fun _ => true) "Annots.Export",
      file.permitsUse (fun _ => false) "Annots.Export")) = some (true, false, true)

#guard permissions_are_those_of_all

end Pdf.SignedTest
