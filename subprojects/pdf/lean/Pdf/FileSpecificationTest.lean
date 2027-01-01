import Pdf.FileSpecification
import Pdf.FileTest

/-! Cases for the files that a file refers to (spec 070 FR2). -/

namespace Pdf.FileSpecificationTest

def names (name : FileName) : List String := name.components.map fun bytes => (String.fromUTF8? bytes).getD "?"

def name (text : String) : FileName := .of text.toUTF8

/-- spec 070 FR2: the components of a name, any of which can be empty, and a `/` that is part of one (7.11.2.1). -/
theorem names_have_components :
    names (name "/HardDisk/a/b.pdf") = ["HardDisk", "a", "b.pdf"] ∧ (name "/a").isAbsolute = true ∧ (name "a/b").isAbsolute = false
      ∧ names (name "in\\/out") = ["in/out"] ∧ names (name "a//b/") = ["a", "", "b", ""] ∧ names (name "a\\b\\\\/c") = ["a\\b\\/c"]
      ∧ names (name "") = [""] := by decide +kernel

/-- spec 070 FR2: a relative name from the file that has it, with `..` for a level up (7.11.2.2). -/
theorem relative_names_begin_at_the_file :
    let own := name "/Disk/Documents/Report/Summary.pdf"
    let of (text : String) := names ((name text).from' own)
    of "Files/1.pdf" = ["Disk", "Documents", "Report", "Files", "1.pdf"] ∧ of "../../Files/1.pdf" = ["Disk", "Files", "1.pdf"]
      ∧ of "/Files/1.pdf" = ["Files", "1.pdf"] ∧ of "a/../../../../../x" = ["..", "x"] ∧ of "" = ["Disk", "Documents", "Report", ""]
      ∧ ((name "a").from' own).isAbsolute = true ∧ ((name "a").from' (name "b/c")).isAbsolute = false := by decide +kernel

/-- spec 070 FR2: a name as a reference that a URL is worked out from has nothing in it but a path (7.11.2.2). -/
theorem names_are_paths_of_urls :
    (name "a b/50%.pdf").url = "a%20b/50%25.pdf" ∧ (name "/x:y?z#1/é").url = "/x%3Ay%3Fz%231/%C3%A9" ∧ (name "../a-b._~").url = "../a-b._~"
      ∧ (name "//host/x").url = "/.//host/x" ∧ (name "in\\/out").url = "in%2Fout" ∧ (name "http://a").url = "http%3A//a"
      ∧ (name "/").url = "/" := by decide +kernel

/-- A file with two files in it, one of which has another one beside it. -/
def withFiles : FileTest.Draft :=
  let draft := ({} : FileTest.Draft).object 1 "<</Type/Catalog/Names 2 0 R/Extensions 8 0 R>>"
  let draft := draft.object 2 "<</EmbeddedFiles<</Names[(one) 3 0 R(two) 4 0 R(three)(outside.txt)]>>>>"
  let within := "/EF<</F 5 0 R/UF 6 0 R>>/RF<</UF[(a.txt)6 0 R(b.txt)5 0 R]>>"
  let draft := draft.object 3 s!"<</Type/Filespec/F(a.txt)/UF<FEFF00E9002E007400780074>{within}>>"
  let draft := draft.object 4 "<</Type/Filespec/DOS(B.TXT)/EF<</DOS 5 0 R>>>>"
  let draft := draft.object 5 "<</Type/EmbeddedFile/Length 3>>stream\ntwo\nendstream"
  let about := "/Subtype/text#2Fplain/Params<</CheckSum<900150983cd24fb0d6963f7d28e17f72>>>/Filter/ASCIIHexDecode"
  let draft := draft.object 6 s!"<</Type/EmbeddedFile{about}/Length 7>>stream\n616263>\nendstream"
  let draft := draft.object 7 "<</ExtensionLevel 5/URL(http://a.example/5)/BaseVersion/1.7>>"
  let level (n : Nat) := s!"<</ExtensionLevel {n}/BaseVersion/2.0>>"
  let draft := draft.object 8 s!"<</Type/Extensions/ADBE 7 0 R/ISO_[{level 24064}{level 24654}]/X 5>>"
  draft.table "/Size 9/Root 1 0 R"

/-- spec 070 FR2: a name in the tree of files that leads to none in the document is said (table 32): the third is only a name, and the second has its file
under a key that older systems had. -/
def names_without_a_file_are_said : Bool :=
  (FileTest.file? withFiles).any fun file => file.attachmentsWithoutFile.toOption == some ["two".toUTF8, "three".toUTF8]

#guard names_without_a_file_are_said

/-- spec 070 FR2: the files that a document carries, with their names, their types and their checksums (7.11.3, 7.11.4; tables 43 to 45). -/
def files_inside_are_found : Bool :=
  (FileTest.file? withFiles).any fun file =>
    let contents (one : EmbeddedFile) := ((one.contents file.place).toOption.bind String.fromUTF8?).getD "?"
    match file.attachments with
    | .ok [(one, first), (two, second), (three, third)] =>
      [one, two, three] = ["one".toUTF8, "two".toUTF8, "three".toUTF8]
        && first.target = .name { isAbsolute := false, components := ["é.txt".toUTF8], isText := true }
        && first.embedded.map contents = some "abc" && first.embedded.bind (·.mediaType? file.place) = some "text/plain"
        && first.embedded.bind (·.isWhole? file.place "abc".toUTF8) = some true
        && first.embedded.bind (·.isWhole? file.place "abd".toUTF8) = some false
        && first.related.map (fun (name, own) => (name, contents own)) = [("a.txt".toUTF8, "abc"), ("b.txt".toUTF8, "two")]
        && second.target = .name (name "B.TXT") && second.embedded.map contents = some "two"
        && second.embedded.bind (·.isWhole? file.place "two".toUTF8) = none
        && third.target = .name (name "outside.txt") && third.embedded.isNone
    | _ => false
#guard files_inside_are_found

/-- spec 070 FR2: a URL and another file system in the place of a name (7.11.5; table 43). -/
def specifications_name_a_system : Bool :=
  let place : Place := { version := ⟨1, 7⟩ }
  let of (entries : Dictionary) := (place.fileSpecification? (.dictionary entries)).map (·.target)
  let string (text : String) : Object := .string text.toUTF8
  of [("FS", .name "URL"), ("F", string "ftp://a.example/b.mov"), ("UF", string "b")] = some (.url "ftp://a.example/b.mov")
    && of [("FS", .name "Mine"), ("F", string "b")] = some (.other "Mine") && of [("F", string "b/c")] = some (.name (name "b/c"))
    && of [("Desc", string "b")] = none && (place.fileSpecification? (.integer 1)).isNone
#guard specifications_name_a_system

/-- spec 070 FR2: the extensions of developers that a file says it uses, one or several of each (7.12). -/
def extensions_are_read : Bool :=
  (FileTest.file? withFiles).any fun file =>
    file.extensions = [{ developer := "ADBE", version := ⟨1, 7⟩, level := 5, url := some "http://a.example/5" },
      { developer := "ISO_", version := ⟨2, 0⟩, level := 24064 }, { developer := "ISO_", version := ⟨2, 0⟩, level := 24654 }]
#guard extensions_are_read

end Pdf.FileSpecificationTest
