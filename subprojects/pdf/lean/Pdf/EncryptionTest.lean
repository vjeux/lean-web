import Pdf.Encrypt
import Pdf.WriteTest

/-!
# Cases of encryption (ISO 32000-2, 7.6)

Files are encrypted in every revision, and read again with each of their passwords.
-/

namespace Pdf.EncryptionTest

open Pdf.WriteTest (someBytes next)

/-- What looks like chance here, and is the same every time. -/
def chance : Encrypt.Chance := fun number use => .read (someBytes 16 (next (977 * (100 * number + use) + 5))) 0

/-- A text, which the encryption has to hide, wherever it stands. -/
def secret : String := "a secret"

def text (text : String) : Object := .string text.toUTF8

/-- Strings in every kind of object, a stream, the metadata of the document (5), embedded files (7 and 10), a signature, and a form that a
page's resources call `EF` (8). -/
def objects : List (Nat × Object) := [
  (1, .dictionary [("Type", .name "Catalog"), ("Metadata", .reference 5 0),
    ("A", .array [text secret, .integer 7, .dictionary [("B", text "")]])]),
  (2, .stream [("Own", text secret)] (secret ++ " in a stream").toUTF8),
  (3, text secret),
  (4, .dictionary [("Type", .name "Sig"), ("ByteRange", .array [.integer 0]), ("Contents", text "signed"), ("Name", text secret)]),
  (5, .stream [("Type", .name "Metadata")] "<x/>".toUTF8),
  (6, .dictionary [("Type", .name "Filespec"), ("EF", .dictionary [("F", .reference 7 0)]), ("RF", .reference 9 0)]),
  (7, .stream [("Type", .name "EmbeddedFile")] (secret ++ " in a file").toUTF8),
  (8, .stream [("Resources", .dictionary [("XObject", .dictionary [("EF", .reference 8 0)])])] (secret ++ " in a form").toUTF8),
  (9, .dictionary [("F", .array [text "more", .reference 10 0])]),
  (10, .stream [("Type", .name "EmbeddedFile")] (secret ++ " in a file beside it").toUTF8),
  (12, .integer 9)]

/-- Revision 4 with AES. -/
def withAes : Encrypt.Choice := { revision := 4, length := 16, permissions := -1340, method := .aes128 }

/-- Every older revision with each of its methods and lengths of a key. -/
def older : List Encrypt.Choice := [
  { revision := 2, length := 5, permissions := -4, method := .rc4 }, { revision := 3, length := 5, permissions := -44, method := .rc4 },
  { revision := 3, length := 16, permissions := -44, method := .rc4 }, { withAes with method := .rc4 }, withAes]

/-- Those with crypt filters. -/
def withFilters : List Encrypt.Choice := older.drop 3

def trailer : Dictionary :=
  let identifier := Object.string "0123456789abcdef".toUTF8
  [("Root", .reference 1 0), ("ID", .array [identifier, identifier])]

/-- A file with these passwords. Its objects can be in streams. -/
def file? (choice : Encrypt.Choice) (passwords : Encrypt.Passwords) (isCompressed : Bool := false) (objects := objects) :
    Option ByteArray :=
  (Encrypt.file ⟨2, 0⟩ objects trailer choice passwords chance isCompressed).toOption

/-- Whether a file has these objects for whoever gives a password, and who that is then. -/
def opens (bytes : Option ByteArray) (password : Option String) (access : Access) (objects := objects) : Bool :=
  match bytes.map (File.read · (password := password)) with
  | some (.ok file) =>
    let same (own object : Object) := match own, object with
      | .stream entries data, .stream entries' data' => (entries.filter (·.1 != "Length") : List _) = entries' && data == data'
      | own, object => own = object
    file.faults.isEmpty && (file.security.bind (·.opened)).any (·.1 = access)
      && objects.all fun (number, object) => (file.objects[(number, 0)]? : Option Object).any (same · object)
  | _ => false

def isClosed (bytes : Option ByteArray) (password : Option String) : Bool := match bytes.map (File.read · (password := password)) with
  | some (.error .password) => true
  | _ => false

/-- Whether some bytes stand in others. -/
def stands (bytes : ByteArray) (text : String) : Bool := (find? bytes text bytes.size 0).isSome

/-- spec 070 FR8, FR22: in the revisions 2 to 4 a file opens with its owner's password and with its user's, each by its name, and not with
another one or none. No secret stands in it, and what is not encrypted does: the value of a signature. -/
def security_handler_revisions : Bool :=
  older.all fun choice =>
    let bytes := file? choice { owner := some "Ownér", user := "me" }
    opens bytes (some "Ownér") .owner && opens bytes (some "me") .user && [some "Me", some "", none].all (isClosed bytes)
      && bytes.any fun bytes => !stands bytes secret && stands bytes "signed"
#guard security_handler_revisions

/-- spec 070 FR8: a file without a password for its users opens by itself, and with the one of its owner for that. One with a single
password has the same for both. -/
def files_without_a_password : Bool :=
  older.all fun choice =>
    let open' := file? choice { owner := some "o" }
    let one := file? choice { user := "u" }
    opens open' none .user && opens open' (some "") .user && opens open' (some "o") .owner
      && opens one (some "u") .owner && isClosed one none
#guard files_without_a_password

/-- spec 070 FR8, FR22: revision 6 with both passwords and another one, once, for its digest takes a second here. The compiled program does
the rest (`pdf/encryption`). Of a password only 127 bytes count (algorithm 2.A, step b), for who writes a file as for who reads it. -/
def revision_six : Bool :=
  let long := "".pushn 'o' 127
  let bytes := file? {} { owner := some (long ++ "wner"), user := "me" }
  opens bytes (some long) .owner && opens bytes (some "me") .user && isClosed bytes (some "Me") && bytes.any (!stands · secret)
#guard revision_six

/-- spec 070 FR8: what `EncryptMetadata` and `EFF` say (tables 20 and 21): the metadata of the document stand in the file as they are, also
where the catalog that leads to them is in a stream, and embedded files have a filter of their own. -/
def parts_with_their_own_filters : Bool :=
  (withFilters.all fun choice => [false, true].all fun isCompressed =>
    let embedded := if choice.method = .rc4 then .aes128 else .rc4
    let bytes := file? { choice with encryptsMetadata := false, embedded := some embedded } { user := "u" } isCompressed
    opens bytes (some "u") .owner && bytes.any fun bytes => stands bytes "<x/>" && !stands bytes secret)
    && !(file? withAes { user := "u" }).any (stands · "<x/>")
#guard parts_with_their_own_filters

/-- spec 070 FR8: embedded files are those that a file specification leads to, and not what else has the name `EF` (table 43). -/
def embedded_files_are_found : Bool :=
  (File.embeddedFiles { version := ⟨2, 0⟩, objects := Objects.of objects }).toList = [7, 10]
#guard embedded_files_are_found

/-- spec 070 FR8, FR22: a file can encrypt its embedded files alone (table 20, `EFF`). It opens without a password then, but for these, if
its filter says so; without `EFOpen` it asks for one as every other file (table 25). -/
def only_embedded_files : Bool :=
  let choice := { withAes with method := .identity, embedded := some .aes128 }
  let bytes := file? choice { user := "u" }
  let asking := bytes.bind fun bytes => (find? bytes "EFOpen" bytes.size 0).map fun place =>
    bytes.extract 0 place ++ "Other ".toUTF8 ++ bytes.extract (place + 6) bytes.size
  let others := objects.filter fun (number, _) => number ≠ 7 && number ≠ 10
  let isOpen := match bytes.map (File.read ·) with
    | some (.ok file) => file.faults = [⟨0, .inStream 10 .encryption⟩, ⟨0, .inStream 7 .encryption⟩]
      && others.all fun (number, _) => file.objects.contains (number, 0)
    | _ => false
  opens bytes (some "u") .owner && isOpen && isClosed asking none && opens asking (some "u") .owner
    && (file? choice { owner := some "o", user := "u" }).isNone
    && bytes.any fun bytes => stands bytes "a secret in a stream" && !stands bytes "a secret in a file"
#guard only_embedded_files

/-- spec 070 FR8: objects in streams are encrypted with the stream alone (7.5.7, 7.6.2). -/
def object_streams_are_encrypted_once : Bool :=
  withFilters.all fun choice =>
    let bytes := file? choice { user := "u" } (isCompressed := true)
    opens bytes (some "u") .owner && isClosed bytes none && bytes.any (!stands · secret)
#guard object_streams_are_encrypted_once

/-- spec 070 FR8: in an encrypted file the catalog and the encryption dictionary stand in no object stream (7.5.7, 7.7.2), and all others that can do. Without
encryption the catalog can, too. -/
def catalogs_of_encrypted_files_stand_outside : Bool :=
  let inside (bytes : Option ByteArray) (password : Option String) : Option (List Nat) := do
    let file ← (File.read (← bytes) (password := password)).toOption
    let own ← file.sections.head?
    return ((own.locations.toList.filter fun (_, place) => place matches .inStream ..).map (·.1)).mergeSort
  let values := (objects.filter fun (_, value) => !(value matches .stream ..)).map (·.1)
  (inside (file? withAes { user := "u" } (isCompressed := true)) (some "u")).any fun own =>
    values.contains 1 && own == (values.filter (· ≠ 1)).mergeSort
      && inside (Write.compressedFile? ⟨2, 0⟩ objects trailer) none == some values.mergeSort
#guard catalogs_of_encrypted_files_stand_outside

/-- spec 070 FR8, FR22: a stream that names the filter `Identity` is not encrypted, one that names another filter of the file has the key of
the file itself, and one that names none of them is not written. `Crypt` has to be the first of the filters (7.4.10). -/
def streams_have_their_own_filters : Bool :=
  let stream (filters : List String) (data : String) (name : Option String := none) : Object :=
    let parameters := name.map fun name => ("DecodeParms", .array [.dictionary [("Name", .name name)], .null])
    .stream ([("Filter", .array (filters.map .name))] ++ parameters.toList) data.toUTF8
  let with' (name : Option String) :=
    [(1, Object.dictionary [("Type", .name "Catalog")]), (2, stream ["Crypt", "ASCIIHexDecode"] "4142434445>" name)]
  let bytes (name : Option String) := file? withAes { user := "u" } (objects := with' name)
  opens (bytes none) (some "u") .owner (with' none) && (bytes none).any (stands · "4142434445>")
    && opens (bytes (some "StdCF")) (some "u") .owner (with' (some "StdCF")) && !(bytes (some "StdCF")).any (stands · "4142434445>")
    && (bytes (some "Other")).isNone
    && (decoded { version := ⟨2, 0⟩ } [("Filter", .array [.name "Crypt", .name "ASCIIHexDecode"])] "41>".toUTF8).toOption = some "A".toUTF8
    && !(decoded { version := ⟨2, 0⟩ } [("Filter", .array [.name "ASCIIHexDecode", .name "Crypt"])] "41>".toUTF8).isOk
#guard streams_have_their_own_filters

/-- spec 070 FR8: an update of a file that is open is encrypted like the rest of it (7.6.2). -/
def updates_are_encrypted : Bool :=
  withFilters.all fun choice =>
    -- The number 13 has the encryption dictionary.
    let changed := [(3, text (secret ++ " more")), (14, Object.stream [] secret.toUTF8)]
    let bytes := do
      let bytes ← file? choice { user := "u" }
      let file ← (File.read bytes (password := some "u")).toOption
      let place := { file.place with objects := changed.foldl (fun all (number, value) => all.insert (number, 0) value) file.objects }
      -- What is drawn for an update is another chance than that of the file.
      let encrypt := Encrypt.encrypted (← file.security) place (File.embeddedFiles place) fun number use => chance number (use + 50)
      Write.update? bytes file changed [12] (encrypt := encrypt)
    let after := objects.filter (fun (number, _) => number ≠ 3 && number ≠ 12) ++ changed
    opens bytes (some "u") .owner after && isClosed bytes none && bytes.any (!stands · secret)
#guard updates_are_encrypted

/-- spec 070 FR8: what an encryption dictionary can't say is not written, and neither is a file without its identifier. -/
def impossible_choices_are_refused : Bool :=
  let possible (choice : Encrypt.Choice) (trailer := trailer) : Bool :=
    (Encrypt.file ⟨2, 0⟩ objects trailer choice {} chance).isOk
  let third : Encrypt.Choice := { revision := 3, length := 16, method := .rc4 }
  possible third && possible withAes && [{ third with method := .aes128 }, { third with embedded := some .aes128 },
    { third with encryptsMetadata := false }, { third with length := 17 }, { third with revision := 2 }, { withAes with method := .aes256 },
    { withAes with length := 32 }, { withAes with revision := 6 }, { withAes with revision := 5 }].all (!possible ·)
    && !possible withAes [("Root", .reference 1 0)] && (file? withAes { user := "\u4e2d" }).isNone
#guard impossible_choices_are_refused

/-- spec 070 FR8: `Perms` says whether `P` was changed (algorithms 10 and 13). A file that was opened with it all the same has a fault, and
what a user may do is what `Perms` says. -/
def permissions_are_confirmed : Bool :=
  let handler : Handler := { revision := 6, length := 32, permissions := -44 }
  let key := someBytes 32 1
  match handler.sealPermissions key (someBytes 4 2) with
  | some sealed =>
    let handler := { handler with sealed }
    let security (handler : Handler) (access : Access) : Security :=
      { handler, opened := some (access, key), strings := .aes256, streams := .aes256, embedded := .aes256, named := []
        dictionary := none }
    let changed := { handler with permissions := -4 }
    handler.confirms key && !changed.confirms key && !{ handler with encryptsMetadata := false }.confirms key
      && !handler.confirms (Crypto.zeros 32) && (security handler .user).faults.isEmpty
      && (security changed .user).faults = [⟨0, .permissions⟩] && changed.permits .modify && !(security changed .user).permits .modify
      && (security changed .user).permits .print && (security changed .owner).permits .modify
  | none => false
#guard permissions_are_confirmed

/-- spec 070 FR8: what a user may do, by the bits of `P` (table 22): with the bits 4 and 6 at 0, forms can be filled in and pages moved from
revision 3 on, if 9 and 11 allow it. -/
theorem permissions_are_bits :
    let may (revision : Nat) (permissions : Int) := [.print, .printFaithfully, .modify, .copy, .annotate, .fillForms, .assemble].map
      ({ revision, length := 5, permissions } : Handler).permits
    may 2 (-44) = [true, true, false, true, false, false, false] ∧ may 3 (-44) = [true, true, false, true, false, true, true]
      ∧ may 3 (-44 - 2 ^ 11) = [true, false, false, true, false, true, true]
      ∧ may 3 (-44 - 2 ^ 8 - 2 ^ 10) = [true, true, false, true, false, false, false]
      ∧ may 3 (-4) = List.replicate 7 true := by decide +kernel

/-- spec 070 FR8: what is encrypted in a way that nobody has built stops by its name, and a dictionary that is none is refused. -/
def other_encryption_stops : Bool :=
  let read (entries : Dictionary) := match (Write.file? ⟨2, 0⟩ [(1, .dictionary [("Type", .name "Catalog")])]
      [("Root", .reference 1 0), ("Encrypt", .dictionary entries)]).map (File.read ·) with
    | some (.error (.unsupported _)) => 1
    | some (.error (.wrong ⟨_, .encryption⟩)) => 2
    | _ => 0
  let standard (version revision : Int) (more : Dictionary := []) : Dictionary :=
    [("Filter", .name "Standard"), ("V", .integer version), ("R", .integer revision), ("O", .string (Crypto.zeros 32)),
      ("U", .string (Crypto.zeros 32)), ("P", .integer 0)] ++ more
  let withFilter (method : String) : Dictionary :=
    [("StmF", .name "A"), ("CF", .dictionary [("A", .dictionary [("CFM", .name method), ("Length", .integer 16)])])]
  read [("Filter", .name "Adobe.PubSec"), ("V", .integer 4)] = 1 && read (standard 5 5) = 1 && read (standard 6 7) = 1 && read [] = 2
    && read (standard 1 4) = 2 && read (standard 3 3) = 2 && read (standard 2 3 [("Length", .integer 41)]) = 2 && read (standard 5 6) = 2
    && read (standard 4 4 [("StmF", .name "StdCF")]) = 2
    && read (standard 4 4 (withFilter "None")) = 1 && read (standard 4 4 (withFilter "AESV3")) = 2
#guard other_encryption_stops

end Pdf.EncryptionTest
