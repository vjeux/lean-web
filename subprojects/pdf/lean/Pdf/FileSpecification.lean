import Pdf.Document

/-!
# Other files that a file refers to (ISO 32000-2, 7.11)

A file specification says where another file is: outside, by a name, or inside the file itself, in a stream (0xbc07b09b). It is a string, or
a dictionary that can say more (0x95a0c36b, 0x1019eed5, 0x3ae00dad, 0xc2e0cc6b, 0x06e75a15). Whether anything is opened is for whoever shows
the file.

Said for whoever writes files: 0xe2c12159, 0xf0a7fbf0, 0xd93e14ef, 0x4b22def8, 0x5a1b640b, 0xd917be38, 0xcf3be948, 0x76ceb2b3, 0x2f610370,
0xf94ce8f9; and table 43: 0x148bb28a, 0xdedd84d9, 0xebbd19a3, 0xaa18c4c8, 0xd39b8c43, 0xbab03b67.
-/

namespace Pdf

/-! ## Names (7.11.2) -/

/-- The name of a file with the folders above it (7.11.2.1). `/` stands between two components, on every system, and each can be empty
(0x364c5afe, 0x559526be). They are bytes that nobody converts (0xdc71dfa3). -/
structure FileName where
  /-- Whether it begins with `/` (7.11.2.2: 0x36957438). Otherwise it is meant from where the PDF file is (0xb1573014). -/
  isAbsolute : Bool
  /-- The last one is the name of the file, and the others are its folders (0xffdc0d81). -/
  components : List ByteArray
  /-- Whether they are UTF-8. Otherwise the file does not say what they are. -/
  isText : Bool := false
deriving DecidableEq, Inhabited

namespace FileName

/-- The components of a name. A `/` that is part of one has a `\` before it, which goes (0x218c9edb, 0x669a73ce). `own` has the bytes of
the one that has begun, the last first. -/
def split : List UInt8 → (own : List UInt8) → List ByteArray
  | 0x5c :: 0x2f :: rest, own => split rest (0x2f :: own)
  | 0x2f :: rest, own => ended own :: split rest []
  | c :: rest, own => split rest (c :: own)
  | [], own => [ended own]
where
  ended (own : List UInt8) : ByteArray := ⟨own.reverse.toArray⟩

/-- A name from the string that a file has for it. -/
def of (bytes : ByteArray) (isText : Bool := false) : FileName :=
  match bytes.toList with
  | 0x2f :: rest => { isAbsolute := true, components := split rest [], isText }
  | all => { isAbsolute := false, components := split all [], isText }

/-- Take out each `..` with the component before it, unless that is another `..` (0x07da0c07, 0xbc89105b, 0x6d7fbbf7, 0xcd839071). `before`
has what is left so far, the last first. -/
def withoutParents : List ByteArray → (before : List ByteArray) → List ByteArray
  | [], before => before.reverse
  | component :: rest, before =>
    match before with
    | last :: others =>
      if component = "..".toUTF8 && last ≠ "..".toUTF8 then withoutParents rest others else withoutParents rest (component :: before)
    | [] => withoutParents rest [component]

/-- The name from the root on, for a file whose own name is known (0xaaa270e4): its folders are the first ones. -/
def from' (name own : FileName) : FileName :=
  if name.isAbsolute then name
  else { name with isAbsolute := own.isAbsolute, components := withoutParents (own.components.dropLast ++ name.components) [] }

/-- A name as a relative reference of RFC 3986, for a file that came from a URL (0xd5131b52, 0xdef4df3a). It is a path and has neither a
scheme nor an authority, a query or a fragment (0xb3041e23, 0x302faf63), so every byte is escaped that is none of the unreserved characters
(RFC 3986 §2.2, §2.3), and `/.` stands before a path that would begin with `//` (§3.3). -/
def url (name : FileName) : String :=
  let component (bytes : ByteArray) := String.join (bytes.toList.map fun c =>
    let isPlain := isDigit c || 'a'.toUInt8 ≤ c && c ≤ 'z'.toUInt8 || 'A'.toUInt8 ≤ c && c ≤ 'Z'.toUInt8 || "-._~".toUTF8.toList.contains c
    if isPlain then String.singleton (Char.ofNat c.toNat) else "%" ++ hexadecimal c)
  let start := if !name.isAbsolute then "" else if name.components.length > 1 && name.components.head? = some .empty then "/./" else "/"
  start ++ "/".intercalate (name.components.map component)
where
  hexadecimal (c : UInt8) : String := .ofList [Nat.digitChar (c.toNat / 16) |>.toUpper, Nat.digitChar (c.toNat % 16) |>.toUpper]

end FileName

/-! ## File specifications (7.11.3 to 7.11.5) -/

/-- What a file specification says of where the file is. -/
inductive FileTarget where
  | name (name : FileName)
  /-- A URL, as it stands there (0x72feece3, 0x73ad48c2, 0x33223da3). -/
  | url (text : String)
  /-- What only the file system with that name understands (table 43, 0xede4ba4b, 0x853beb27, 0xa0347741, 0xe611e150). -/
  | other (system : String)
deriving DecidableEq, Inhabited

/-- A file that is inside another one (7.11.4). -/
structure EmbeddedFile where
  entries : Dictionary
  /-- Before its filters are undone. -/
  data : ByteArray

/-- A file specification. -/
structure FileSpecification where
  target : FileTarget
  /-- The file itself, where it is inside. -/
  embedded : Option EmbeddedFile := none
  /-- The files that belong to it, each by its name (7.11.4.2: 0x4a43239f, 0x54463d61). -/
  related : List (ByteArray × EmbeddedFile) := []
  /-- All that a dictionary says of it (table 43). -/
  entries : Dictionary := []

namespace Place

def embeddedFile? (place : Place) (object : Object) : Option EmbeddedFile :=
  match place.follow object with
  | .stream entries data => some ⟨entries, data⟩
  | _ => none

/-- Where a dictionary says that a file is. The name for people is taken before the other one (table 43, 0x663e4bb1), and the names for one
system only, which are deprecated, after them. -/
def fileTarget? (place : Place) (entries : Dictionary) : Option FileTarget :=
  let string (entry : Entry) :=
    match Gen.FileSpecification.get place entries entry with
    | some (.string bytes) => some bytes
    | _ => none
  let plain (entry : Entry) := (string entry).map fun bytes => FileTarget.name (.of bytes)
  match Gen.FileSpecification.get place entries Gen.FileSpecification.FS with
  | some (.name "URL") => (string Gen.FileSpecification.F).map fun bytes => .url (textOf bytes)
  | some (.name system) => some (.other system)
  | _ =>
    ((string Gen.FileSpecification.UF).map fun bytes => .name (.of (textOf bytes).toUTF8 true)) <|> plain Gen.FileSpecification.F
      <|> plain Gen.FileSpecification.DOS <|> plain Gen.FileSpecification.Mac <|> plain Gen.FileSpecification.Unix

/-- What is for the name that counts, in `EF` or `RF`: these have the keys that the specification itself has (table 43, 0x0b221ba6,
0x2cb08cd3, 0x19b44664, 0xfbaa91c7). -/
def ofName (place : Place) (entries : Dictionary) (entry : Entry) : Option Object :=
  let own := ((Gen.FileSpecification.get place entries entry).map Object.entries).getD []
  ["UF", "F", "DOS", "Mac", "Unix"].findSome? (place.find? own)

/-- A file specification: a string, or a dictionary (0x95a0c36b). -/
def fileSpecification? (place : Place) (object : Object) : Option FileSpecification :=
  match place.follow object with
  | .string bytes => some { target := .name (.of bytes) }
  | .dictionary entries => do
    let related := match (place.ofName entries Gen.FileSpecification.RF).map place.follow with
      | some (.array items) => (turns items).filterMap fun (name, file) =>
        match place.follow name, place.embeddedFile? file with
        | .string name, some file => some (name, file)
        | _, _ => none
      | _ => []
    return {
      target := ← place.fileTarget? entries
      embedded := (place.ofName entries Gen.FileSpecification.EF).bind place.embeddedFile?
      related, entries }
  | _ => none

end Place

namespace EmbeddedFile

/-- What the file has inside (0x8fc3cc53). -/
def contents (file : EmbeddedFile) (place : Place) (limits : Limits := {}) : Except Stop ByteArray :=
  decoded place file.entries file.data limits

/-- The type of its content, such as `text/plain` (table 44, 0xdd15f81a, 0xdf281209, 0x0d9b459a). -/
def mediaType? (file : EmbeddedFile) (place : Place) : Option String :=
  match Gen.EmbeddedFile.get place file.entries Gen.EmbeddedFile.Subtype with
  | some (.name name) => some name
  | _ => none

/-- What a file system of Mac OS has of it beside its bytes (table 45, 0xe5d0d59e; table 45a): its type, who made it, and its resource fork,
each as it stands there. -/
def macOs (file : EmbeddedFile) (place : Place) : Dictionary :=
  let parameters := ((Gen.EmbeddedFile.get place file.entries Gen.EmbeddedFile.Params).map Object.entries).getD []
  ((Gen.EmbeddedFileParameters.get place parameters Gen.EmbeddedFileParameters.Mac).map Object.entries).getD []

/-- Whether its content is the one that its checksum was made of (table 45, 0xc3add28d; table 44, 0xca5f4ab9); nothing where it has none. -/
def isWhole? (file : EmbeddedFile) (place : Place) (contents : ByteArray) : Option Bool := do
  let parameters := ((Gen.EmbeddedFile.get place file.entries Gen.EmbeddedFile.Params).map Object.entries).getD []
  let .string sum ← Gen.EmbeddedFileParameters.get place parameters Gen.EmbeddedFileParameters.CheckSum | none
  some (sum = Crypto.Md5.digest { bytes := contents })

end EmbeddedFile

/-- The type of every PDF, whichever version it has (RFC 8118, §4, §5 and §8), and the end of the names of such files (§8). -/
def mediaType : String := "application/pdf"
def fileExtension : String := ".pdf"

/-- Whether a file is a PDF: by the type that it has inside of the document (table 44, 0xdd15f81a), or otherwise by the end of its name, in
large letters or small ones. Nobody knows it here (`none`) of a name that has no such end, nor of a file at a URL: whoever gets that gets
its type too. -/
def FileSpecification.isPdf? (file : FileSpecification) (place : Place) : Option Bool :=
  match file.embedded.bind (·.mediaType? place), file.target with
  | some type, _ => some (type.toLower == mediaType)
  | none, .name name => name.components.getLast?.bind fun last =>
    let last := (textOf last).toLower
    if last.endsWith fileExtension then some true else if last.toList.contains '.' then some false else none
  | none, _ => none

/-- The files that a document carries as a whole, by their names in the tree of the catalog (table 32, 0x8dc1726a). -/
def File.attachments (file : File) : Except Fault (List (ByteArray × FileSpecification)) := do
  return (← file.namesOf "EmbeddedFiles").filterMap fun (name, object) => (file.place.fileSpecification? object).map (name, ·)

/-- The names of this tree that lead to no file inside of the document: each of them has to have `EF` with the stream of a file for `F` or
`UF` (0x8380c754). -/
def File.attachmentsWithoutFile (file : File) : Except Fault (List ByteArray) := do
  let place := file.place
  return (← file.namesOf "EmbeddedFiles").filterMap fun (name, object) =>
    let files := ((Gen.FileSpecification.get place (place.follow object).entries Gen.FileSpecification.EF).map Object.entries).getD []
    if ["F", "UF"].any fun key => ((place.find? files key).map place.follow).any (· matches .stream ..) then none else some name

/-! ## What developers add (7.12) -/

/-- What a file uses that is in no version of PDF: the extensions of a developer to one of them (7.12.1: 0x1b30af3b; table 49). -/
structure Extension where
  /-- The developer's prefix, which is registered (0x788e1ca3; table 48, 0x70cecb7f). -/
  developer : String
  /-- The version that is extended (7.12.4: 0x66f07d24; table 49, 0x4ad509b3). -/
  version : Version
  /-- It says which extension of that version it is, and is greater for a later one (7.12.5: 0xd355fcfd, 0xf8d3a16a; table 49,
  0xebc1d343). -/
  level : Int
  /-- Where one can read about it (7.12.6: 0x4e6fcaa1; table 49, 0x4cea79b6). -/
  url : Option String := none
  /-- What else the developer says of this level (table 49, 0xb56a1b65). -/
  revision : Option String := none
deriving DecidableEq, Repr

/-- The extensions that the catalog says (0xdb35e80a, 0x3d2b44f6): of each developer one, or an array of them (7.5.2, 0x44ccd9e6; table 29,
0x7d3a2c08). None should be to a version after the file's own (0xc53a2503), and one that is stands here all the same. -/
def File.extensions (file : File) : List Extension :=
  let place := file.place
  let all := ((Gen.Catalog.get place file.catalog Gen.Catalog.Extensions).map Object.entries).getD []
  (all.filter (·.1 != "Type")).flatMap fun (developer, value) =>
    let each := match place.follow value with
      | .array items => items.map fun item => (place.follow item).entries
      | value => [value.entries]
    each.filterMap fun entries => do
      let version ← (Gen.DeveloperExtensions.get place entries Gen.DeveloperExtensions.BaseVersion).bind File.place.later?
      let .integer level ← Gen.DeveloperExtensions.get place entries Gen.DeveloperExtensions.ExtensionLevel | none
      let text (entry : Entry) : Option String := match Gen.DeveloperExtensions.get place entries entry with
        | some (.string bytes) => some (textOf bytes)
        | _ => none
      return { developer, version, level, url := text Gen.DeveloperExtensions.URL
               revision := text Gen.DeveloperExtensions.ExtensionRevision }

end Pdf
