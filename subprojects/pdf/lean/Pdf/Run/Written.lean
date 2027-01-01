import Pdf.Compare
import Pdf.Encrypt
import Pdf.Filter.Encode
import Pdf.Interactive.Redaction
import Pdf.Interactive.Session
import Pdf.Interchange.WebCapture
import Pdf.Linearized
import Pdf.Run.Files

/-!
# Files as their bytes stand, and what is written (spec 070 FR1, FR5, FR8, FR16, FR25, FR26)

`{"bytes": {"file": "<path>"}}` asks how a file lies in its bytes: whether it is made for a slow way and which bytes each page needs, and
which of its objects are the same. `{"write": {"file": "<path>", "as": …}}` writes it again, all of it as a new file, `plain` or
`compressed`, or only what is changed behind it, `update`, and answers with the bytes. `"encrypt"` encrypts it, and `"filter"` puts the data
of its streams into another filter. `"redact"` has the places of the pages whose redactions are applied first (12.5.6.23), and such a file
can only be written as a whole, since an update keeps what was there. Then `"look"` names where else the document can say what stood there,
which nothing connects with a place of a page. `{"send": …}` says what a form of it sends.
-/

namespace Pdf.Run.Written

open Protocol (Json)

def ofRanges (ranges : List (Nat × Nat)) : Json := .arr (ranges.map fun (start, length) => .arr [.num start, .num length])

/-! ## A file for a slow way (annexes F and G) -/

def ofGroup (one : Linearized.Group) : Json := .arr [.num one.number, .num one.place, .num one.objects, .num one.length]

def ofHint (one : Linearized.GenericHint) : Json :=
  .arr [.num one.number, .num one.place, .num one.objects, .num one.length, .num one.shared.length]

/-- What the tables of a file say, and what follows of them for each of its pages, if the file is in such an order. -/
def linearized (file : File) (changed : List Nat) : Json := match Linearized.parameters? file.bytes with
  | none => .null
  | some parameters =>
    let problems := orFault words (file.linearizationProblems parameters)
    let own : List (String × Json) := [("first", .num parameters.firstIndex), ("end", .num parameters.firstPageEnd),
      ("pages", .num parameters.pages),
      ("problems", problems)]
    let hints : List (String × Json) := match Linearized.hints? file.bytes (limits := limits) with
      | none => []
      | some hints => [
        ("needs", .arr ((List.range parameters.pages).map fun i => ofRanges (Linearized.rangesFor hints i))),
        ("shared", .arr (hints.shared.map ofGroup)),
        ("thumbnails", orNull (fun (all, _) => .arr (all.map fun (one : Linearized.ThumbnailHint) =>
          .arr [.num one.page, .num one.number, .num one.place,
          .num one.objects, .num one.length])) hints.thumbnails),
        ("others", .obj (hints.others.map fun (key, one) => (key, ofHint one))),
        ("files", .arr (hints.files.map fun (stream, one) => .arr [.num stream, ofHint one])),
        -- Which pages the tables still count for when these objects are others.
        ("unchanged", .arr ((Linearized.unchanged hints changed).map fun (i : Nat) => .num i))]
    -- In which steps a page is shown while it comes.
    let place := file.place
    let steps (page : Page) : Json :=
      let resources := place.allResources (.dictionary (page.resources file))
      let isImage : String × Object → Bool := fun (category, object) =>
        category == "XObject" && nameIn ((place.find? (place.follow object).entries "Subtype").map place.follow) == "Image"
      words ((Linearized.steps (page.get file Gen.Page.Contents).isSome (resources.any isImage) (resources.any (·.1 == "Font"))).map wordOf)
    .obj (own ++ hints ++ [("steps", orFault (fun pages => .arr (pages.map steps)) file.pages)])

/-! ## Which objects are the same (annex J) -/

/-- The objects of a file that are the same as one before them, each with that one's number: they need not be there twice. -/
def copies (file : File) : Json := orStop id do
  let place := file.place
  let all := file.objects.toList.filter fun (_, object) => (object matches .dictionary _ | .stream .. | .array _)
  let (_, same) ← all.foldlM (init := (([] : List ((Nat × Nat) × Object)), ([] : List Json))) fun (seen, same) (key, object) => do
    let own ← seen.findM? fun (other, _) => place.areEqual limits (.reference key.1 key.2) (.reference other.1 other.2)
    return match own with
      | some (other, _) => (seen, .arr [.num key.1, .num other.1] :: same)
      | none => (seen ++ [(key, object)], same)
  return .arr same.reverse

/-- The streams whose data are in another file (7.3.8.1), each with the length of what its own filters make of that, where somebody has the
file by its name or its address. -/
def elsewhere (file : File) (others : List (String × ByteArray)) : Json := .arr (file.objects.toList.filterMap fun ((number, _), object) =>
  match object with
  | .stream entries _ =>
    if !Filter.isElsewhere file.place entries then none
    else
      let target := ((Gen.Stream.get file.place entries Gen.Stream.F).bind file.place.fileSpecification?).map (·.target)
      let contents := match target with
        | some (.name name) => others.lookup name.url
        | some (.url url) => others.lookup url
        | _ => none
      some (.arr [.num number, orNull (fun contents => orStop (fun (data : ByteArray) => .num data.size)
        (decodedElsewhere file.place entries contents limits)) contents])
  | _ => none)

def bytes (request : Json) (file : File) (others : List (String × ByteArray) := []) : Json :=
  let changed := (((request.field? "changed").bind Json.arr?).getD []).filterMap Json.nat?
  let classes := ((file.catalog.map (·.1)).filterMap fun name => match classOf name with
    | .first => none
    | .second developer => some (Json.arr [.str name, .str developer])
    | .third => some (.arr [.str name, .null]))
  let isSame := has request "same"
  .obj [("identifiers", orNull (fun (first, second) => .arr [.str (digits first), .str (digits second)]) file.identifiers?),
    ("linearized", linearized file changed),
    ("private", .arr classes), ("copies", if isSame then copies file else .null), ("elsewhere", elsewhere file others)]

/-- Whether another file is this one, another state of it, or none of both (14.4). -/
def matchOf (file other : File) : Json := match file.identifiers?, other.identifiers? with
  | some own, some found => .str (wordOf (matching own found))
  | _, _ => .null

/-! ## Writing it (7.5, 7.6) -/

/-- The data of a stream in another filter, if they can be decoded (7.4). -/
def refiltered (place : Place) (filter : String) (object : Object) : Object := match object with
  | .stream entries data =>
    match decoded place entries data limits with
    | .error _ => object
    | .ok plain =>
      let rest := entries.filter fun (key, _) => !["Filter", "DecodeParms", "Length"].contains key
      -- Rows as wide as 16 bytes, for whatever they are.
      let layout : Filter.Predictor.Layout := { columns := 16 }
      let (data, more) : ByteArray × Dictionary := match filter with
        | "ASCIIHexDecode" => (Filter.Encode.asciiHex plain, [])
        | "ASCII85Decode" => (⟨(Filter.Encode.ascii85 plain.toList).toArray⟩, [])
        | "RunLengthDecode" => (⟨(Filter.Encode.runLength (plain.size + 1) plain.toList []).toArray⟩, [])
        | "LZWDecode" => (Filter.Encode.lzw plain, [])
        | "LZWDecode with rows of PNG" => (Filter.Encode.lzw (Filter.Encode.png layout (fun _ => .up) plain),
            [("DecodeParms", .dictionary [("Predictor", .integer 12), ("Columns", .integer 16)])])
        | "LZWDecode with rows of TIFF" => (Filter.Encode.lzw (Filter.Encode.tiff layout plain),
            [("DecodeParms", .dictionary [("Predictor", .integer 2), ("Columns", .integer 16)])])
        | _ => (plain, [])
      let name := (filter.splitOn " ").headD ""
      -- What has another predictor than none is in whole rows.
      if !more.isEmpty && plain.size % 16 != 0 then object
      else .stream (rest ++ (if filter == "none" then [] else [("Filter", .name name)]) ++ more) data
  | object => object

/-- What a request wants to have changed: objects by their numbers, each as a file would have it, and `null` for one that is to go. -/
def changesOf (json : Option Json) : Except String (List (Nat × Object) × List Nat) := match json with
  | some (.obj fields) => fields.foldlM (init := (([] : List (Nat × Object)), ([] : List Nat))) fun (changed, gone) (number, value) => do
    let some number := number.toNat? | throw s!"`{number}` is no number of an object"
    match value with
    | .null => return (changed, gone ++ [number])
    | .str text =>
      let bytes := text.toUTF8
      match (objectsAt bytes 0 (atMost := limits.depth)).toOption with
      | some (([object], _), _) => return (changed ++ [(number, object)], gone)
      | _ => throw s!"the change for object {number} is not one object as a file has it"
    | _ => throw "a change is an object as a file has it, or `null`"
  | none => .ok ([], [])
  | _ => .error "`change` has numbers of objects"

/-- How a request wants a file to be encrypted. -/
def choiceOf (json : Json) : Encrypt.Choice × Encrypt.Passwords :=
  let nat (name : String) (default : Nat) : Nat := ((json.field? name).bind Json.nat?).getD default
  let method (name : String) : Option Method := match json.field? name with
    | some (.str "RC4") => some .rc4
    | some (.str "AES-128") => some .aes128
    | some (.str "AES-256") => some .aes256
    | some (.str "none") => some .identity
    | _ => none
  let text (name : String) : Option String := (json.field? name).bind Json.str?
  ({ revision := nat "revision" 6, length := nat "length" 32, permissions := ((json.field? "permissions").bind Json.int?).getD (-4)
     encryptsMetadata := json.field? "metadata" != some (.bool false), method := (method "method").getD .aes256, embedded :=
       method "embedded" },
    { owner := text "owner", user := (text "user").getD "" })

/-- What is drawn for an encrypted file: the same for the same request, so that whoever asks again gets the same bytes. A file for somebody
else needs what nobody can know. -/
def chanceOf (seed : ByteArray) : Encrypt.Chance := fun object use =>
  .read (Crypto.Md5.digest { bytes := seed ++ s!"{object} {use}".toUTF8 }) 0

/-- The document with the redactions of some pages applied, each by its place. Where a glyph is follows from the widths in the file, also
for a font whose outlines nobody has here. -/
def redactedOn (pages : List Nat) (file : File) : Except Stop File :=
  let reading := { reading with program := fun font => match reading.program font with
    | .ok program => .ok program
    | .error _ => Program.forText font (cutsMaps := true) }
  pages.foldlM (init := file) fun file index => do match (← file.pages)[index]? with
    | some page => file.redacted page reading
    | none => throw (.wrong ⟨0, .node⟩)

/-- A file as it is written again. -/
def written (request : Json) (file : File) : Except String (Except Stop Json) := do
  let (changed, gone) ← changesOf (request.field? "change")
  let as := ((request.field? "as").bind Json.str?).getD "plain"
  let filter := ((request.field? "filter").bind Json.str?).getD ""
  let place := file.place
  let known := ["ASCIIHexDecode", "ASCII85Decode", "RunLengthDecode", "LZWDecode", "LZWDecode with rows of PNG",
    "LZWDecode with rows of TIFF", "none", ""]
  if !known.contains filter then throw s!"no filter `{filter}` is written here"
  let pages := match request.field? "redact" with | some (.arr pages) => pages.filterMap Json.nat? | _ => []
  if !pages.isEmpty && as == "update" then throw "an update keeps what was there, so redactions need a file that is written as a whole"
  let file ← match if pages.isEmpty then Except.ok file else redactedOn pages file with
    | .ok file => pure file
    | .error stop => return .error stop
  let version := versionAfter place.version (if as == "compressed" then ⟨1, 5⟩ else ⟨1, 0⟩)
  let isOld (number : Nat) : Bool := !changed.any (·.1 = number) && !gone.contains number
  let all : List (Nat × Object) := (file.objects.toList.filterMap fun ((number, _), object) =>
    if isOld number then some (number, object) else none) ++ changed
  let all := all.map fun (number, object) => (number, if filter == "" then object else refiltered place filter object)
  -- What only an old section says does not go into a new one.
  let trailer := file.trailer.filter fun (key, _) => ["Root", "Info", "ID"].contains key
  let out : Except Stop ByteArray := match as, request.field? "encrypt" with
    | "update", _ => match Write.update? file.bytes file changed gone with
      | some bytes => .ok bytes
      | none => .error (.wrong ⟨0, .object⟩)
    | _, some own =>
      let (choice, passwords) := choiceOf own
      let identifier := match file.identifiers? with
        | some (first, _) => if 16 ≤ first.size then first else Crypto.Md5.digest { bytes := file.bytes }
        | none => Crypto.Md5.digest { bytes := file.bytes }
      let trailer := Write.set trailer [("ID", .array [.string identifier, .string (Crypto.Md5.digest { bytes := file.bytes })])]
      Encrypt.file (versionAfter version (if choice.revision = 6 then ⟨2, 0⟩ else ⟨1,
        5⟩)) all trailer choice passwords (chanceOf identifier) (as == "compressed")
    | "compressed", none => match Write.compressedFile? version all trailer with
      | some bytes => .ok bytes
      | none => .error (.wrong ⟨0, .object⟩)
    | _, none => match Write.file? version all trailer with
      | some bytes => .ok bytes
      | none => .error (.wrong ⟨0, .object⟩)
  let others := if pages.isEmpty then [] else [("look", Json.arr ((Redaction.otherPlaces file).map .str))]
  return out.map fun bytes => .obj ([("size", .num bytes.size), ("bytes", .str (digits bytes))] ++ others)

/-! ## What a form sends (12.7.6.2, 12.7.8) -/

/-- What goes to a server when somebody presses a button whose action submits the form: `"click"` is a point of a page in hundredths of a
point. -/
def sent (request : Json) (file : File) (viewer : Viewer) : Except Stop Json := do
  let nat (name : String) : Nat := ((request.field? name).bind Json.nat?).getD 0
  let click : Raster.Point := match request.field? "click" with
    | some (.arr [.num x, .num y]) => ⟨(x : Rat) / 100, (y : Rat) / 100⟩
    | _ => ⟨0, 0⟩
  let session : Session := { file, page := nat "page" }
  let (after, effects) ← session.clicked viewer click
  let some submission := effects.findSome? (fun | .submit own => some own | _ => none) | return .null
  let place := after.file.place
  let pages ← after.file.pages
  let annotations := (pages.zipIdx).flatMap fun (page, i) => (page.annotations after.file).map (i, ·)
  let button := ((← after.hit? viewer click).bind fun one => textOf? ((place.find? one.entries "T").map place.follow)).getD " "
  let identifier := after.file.identifiers?.map fun (first, second) => Object.array [.string first, .string second]
  let own ← match submission.format with
    | .html _ => do
      let text ← Fdf.urlencoded submission button
      pure (Json.str text)
    | .fdf => match Fdf.file? place submission { annotations, user := ((request.field? "user").bind Json.str?).getD "", identifier } with
      | some bytes => do
        -- What is written is read again, as a server would.
        let back ← Fdf.read bytes limits
        pure (Json.obj [("size", .num bytes.size), ("fields", words (back.fields.map (·.name))),
          ("annotations", .num back.annotations.length),
          ("files", .num back.embedded.length)])
      | none => throw (.wrong ⟨0, .object⟩)
    | .pdf _ => pure (.num after.file.bytes.size)
    | .xfdf => throw (.unsupported "data of a form in XFDF (ISO 19444-1)")
  return .obj [("type", orStop (orNull .str) submission.contentType?), ("sends", own)]

/-- The files with data that are in another such file, each with what is in it: `"password"` opens those that are encrypted (12.7.8.3.1). -/
def dataIn (bytes : ByteArray) (password : Option String) : Except Stop Json := do
  let read ← Fdf.read bytes limits
  let ofEmbedded (one : FileSpecification) : Json := match one.embedded with
    | none => .null
    | some own => orStop (fun data => orStop (fun (inner : Fdf) => .arr (inner.fields.map (.str ·.name))) (Fdf.read data limits))
      (read.embeddedData own (password.map String.toUTF8) limits)
  return .obj [("version", ofVersion read.version), ("fields", words (read.fields.map (·.name))),
    ("inside", .arr (read.embedded.map ofEmbedded))]

/-! ## What was made of pages of the web (14.10) -/

def ofSource (source : WebCapture.Source) : Json :=
  .obj [("url", .str source.url), ("ways", .arr (source.chains.map words)), ("checked", orNull ofDate source.checked),
    ("expires", orNull ofDate source.expires),
    ("form", .num source.submission), ("again", orNull (fun (command : WebCapture.Command) => .str command.url) source.command)]

def ofSet (set : WebCapture.ContentSet) : Json :=
  -- The same after its first page or image is gone.
  let left := set.after (set.objects.take 1) false
  .obj [("images", .bool set.isImages), ("identifier", .str (digits set.identifier)),
    ("objects", .arr (set.objects.map fun (n, _) => .num n)),
    ("counts", .arr (set.counts.map fun (n : Nat) => .num n)), ("left", .num left.objects.length),
    ("sources", .arr (set.sources.map ofSource)),
    ("type", orNull .str set.contentType), ("created", orNull ofDate set.created), ("title", orNull .str set.title),
    ("text", orNull (fun bytes => .str (digits bytes)) set.textIdentifier)]

/-- What a document says of the pages of the web that it was made of. `"url"` is one that the document knows as it is written in its tree,
and `"links"` are followed or not by its commands. A name of a destination or a field gets the identifier of its set behind it. -/
def captured (request : Json) (file : File) : Json :=
  let text (name : String) : Option String := (request.field? name).bind Json.str?
  let links := (((request.field? "links").bind Json.arr?).getD []).filterMap Json.str?
  let engine := (((request.field? "engine").bind Json.arr?).getD []).filterMap Json.str?
  let ofCommand (command : WebCapture.Command) : Json :=
    let (general, own) := match engine with
      | [company, product, version, type] => command.settingsFor file.place company product version type
      | _ => command.settingsFor file.place "" "" "" ""
    .obj [("url", .str command.url), ("levels", .num command.levels), ("method", .str command.method),
      ("type", orNull .str command.contentType),
      ("headers", .str command.headers), ("follows", .arr (links.map fun link => .bool (command.follows link))),
      ("settings", .arr [.num general.length, .num own.length])]
  let ofPage (page : Page) : Json := orFault (orNull fun set => .arr [ofSet set, .str (near (page.preferredZoom file)),
    .str (digits (WebCapture.uniqueName "top".toUTF8 set.identifier false)), .str
      (textOf (WebCapture.uniqueName "top".toUTF8 set.identifier true))])
    (file.contentSetOf? page.identifier)
  .obj [("commands", .arr (file.captureCommands.map ofCommand)), ("pages", orFault (fun pages => .arr (pages.map ofPage)) file.pages),
    ("known", orNull (fun url =>
      -- An address without a scheme is one of the first document that was captured.
      let resolve (url : String) : String := if url.toList.contains ':' then url else ((file.captureCommands.head?.map (·.url)).getD "") ++ url
      let key := WebCapture.canonical resolve url
      .arr [.str key, orFault (fun sets => .arr (sets.map ofSet)) (file.contentSets "URLS" key.toUTF8)]) (text "url")),
    ("identifier", orNull (fun (data : String) => .str (digits (WebCapture.identifierOf data.toUTF8 []))) (text "data"))]

end Pdf.Run.Written
