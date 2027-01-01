import Compression.Adler32
import Compression.Brotli.Compress
import Compression.Crc32
import Compression.Deflate.Search
import Fonts.Run.Metrics
import Fonts.Woff.Metadata
import Fonts.Woff.One
import Fonts.Woff.Two

/-!
# Fonts in the files that pages bring

`{"unpacked": 1, "of": "<path>", "languages": ["en-US"]}`, or the file itself in hexadecimal digits as `file`: the font in a file of WOFF 1.0 or 2.0: how many bytes it has and their CRC-32, whether the font itself and each of its tables can be read, and what its metadata
says, or that it has none that counts. `{"packed": 2, "of": "<path>"}` goes the other way round: a font becomes a file, with the compressors of `Compression`, and that file a font again; the answer says which tables the file
names, which of them are transformed, and whether the font that comes back is the same, bit by bit. A `font` in the answer to the first one, in hexadecimal digits, is there if the request has `bytes`. In the place of a version there can be the type
of media that a server says, `"font/woff2"`, or what a page writes in `format()`, `"woff2"`.
-/

namespace Fonts.Run

open Protocol

/-- A stream of zlib (RFC 1950 §2.2): its two bytes in front, the data as Deflate has them, and their sum. -/
private def zlib (data : ByteArray) : ByteArray := Woff.put32 (⟨#[0x78, 0x9C]⟩ ++ Compression.Deflate.compress data) (Compression.Adler32.of data).toNat

private def crcOf (data : ByteArray) : Int := (Compression.Crc32.of data).toNat

/-- Whether every table of a font is one that the library reads: `ok`, or why it is not. A collection has several fonts. -/
private def readable (font : ByteArray) : Json :=
  let one : Read Unit := do
    for k in [0 : (← Font.directories (.ofFile font)).size] do
      let f ← Font.ofFile font k
      let _ ← f.head
      let _ ← f.numGlyphs
      for r in f.tables do let _ ← f.table r.tableTag
  match one with
  | .ok _ => .str "ok"
  | .error fault => .str (words fault)

/-- What the metadata of a file tells somebody who prefers some languages (WOFF 1.0 §7, WOFF 2.0 §6), or that there is none that counts. -/
private def metadataJson (languages : List String) (metadata? : Option ByteArray) : Json := match metadata? with
  | none => .str "none"
  | some data => match Woff.Metadata.read data with
    | none => .str "refused"
    | some node =>
      let told := ["uniqueid", "vendor", "license", "copyright", "trademark", "description", "licensee"].filterMap fun name => (Woff.Metadata.told languages (some node) name none).map fun text => (name, Json.str text)
      let extensions := (Woff.Metadata.childrenOf "extension" node).map fun e =>
        let (name?, items) := Woff.Metadata.shown languages e
        .obj ((name?.toList.map fun name => ("name", .str name)) ++ [("items", .arr (items.map fun (name, value) => .arr [.str name, .str value]))])
      .obj (told ++ [("extensions", .arr extensions)])

/-- The answers to both requests, for the bytes of a file. -/
def packedOf (file : ByteArray) (request : Json) : Except String Json := do
  let version (name : String) : Except String Nat := match request.field? name with
    | some (.num 1) => pure 1
    | some (.num 2) => pure 2
    | some (.str said) => match (Woff.mediaTypes ++ Woff.faceFormats).lookup said with
      | some version => pure version
      | none => throw "neither a type of media nor a format of these files"
    | _ => throw "a version of WOFF is 1 or 2"
  let languages := (((request.field? "languages").bind Json.arr?).getD []).filterMap fun | .str s => some s | _ => none
  let refused (fault : Fault) : Json := .obj [("fault", .str (words fault))]
  let said (font : ByteArray) (metadata? private? : Option ByteArray) : Json :=
    let bytes := if (request.field? "bytes").isSome then [("font", Json.str (hex font))] else []
    .obj ([("size", .num (font.size : Int)), ("crc", .num (crcOf font)), ("tables", readable font), ("metadata", metadataJson languages metadata?), ("private", optional private? fun p => .num (p.size : Int))] ++ bytes)
  if (request.field? "unpacked").isSome then
    match ← version "unpacked" with
    | 1 => match Woff.One.unpack file with
      | .ok u => return said u.font u.metadata? u.private?
      | .error fault => return refused fault
    | _ => match Woff.Two.unpack file (takesAnyPadding := ((request.field? "anyPadding").bind Json.bool?).getD false) with
      | .ok u => return said u.font u.metadata? u.private?
      | .error fault => return refused fault
  match ← version "packed" with
  | 1 =>
    let made : Read (ByteArray × ByteArray) := do let packed ← Woff.One.pack zlib file; return (packed, (← Woff.One.unpack packed).font)
    match made with
    | .ok (packed, font) => return .obj [("size", .num (packed.size : Int)), ("same", .bool (font == file))]
    | .error fault => return refused fault
  | _ =>
    let made : Read (ByteArray × Woff.Two.Directory × ByteArray) := do
      let isCollection := (← (Bytes.ofFile file).u32 0) = 0x74746366
      let packed ← if isCollection then Woff.Two.packCollection Compression.Brotli.trivialStream file else Woff.Two.pack Compression.Brotli.trivialStream file
      let b := Bytes.ofFile packed
      return (packed, ← Woff.Two.Directory.read b (← Woff.Two.Header.read b), (← Woff.Two.unpack packed).font)
    match made with
    | .ok (packed, directory, font) =>
      let entries := directory.entries.map fun e => .arr [.str e.tag.toString, .num (e.transform : Int), .bool e.transformLength?.isSome]
      let fonts : List Json := (directory.collection?.map (·.2)).getD [] |>.map fun f => .arr (f.tables.map fun (k : Nat) => .num (k : Int))
      return .obj [("size", .num (packed.size : Int)), ("entries", .arr entries), ("fonts", .arr fonts), ("same", .bool (font == file)), ("tables", readable font), ("font", .str (hex font))]
    | .error fault => return refused fault
where
  hex (data : ByteArray) : String := String.ofList (data.toList.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

end Fonts.Run
