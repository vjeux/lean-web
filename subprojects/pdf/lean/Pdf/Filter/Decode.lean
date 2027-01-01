import Compression.Zlib
import Pdf.Check
import Pdf.Fax.Decode
import Pdf.Filter.Ascii
import Pdf.Filter.Dct
import Pdf.Filter.Jpx
import Pdf.Filter.Lzw
import Pdf.Filter.Predictor
import Pdf.Gen.Syntax
import Pdf.Jbig2.Page

/-!
# The filters of a stream (ISO 32000-2, 7.4)

A stream says in its dictionary which filters its data went through, and they are undone one after the other, in the order in which it names
them (0xc7d753a9, 0x87c53783, 0xbb4ee42c, 0x60c7b909; 7.3.8.1: 0x88f3ba87). Two of them make bytes of ASCII, and all others make less of the
data, which are any bytes then (0xbab14ba6, 0x98ecffbe). Data of another format than their filter's are refused at the place where that
shows (0x6984d884). Most filters know by themselves where their data end (7.3.8.2: 0x9837080d), so each gives how many bytes it has read.
-/

namespace Pdf

namespace Filter

/-- FlateDecode (7.4.4.1, 0x70d77fdd): the format of RFC 1950. -/
def flate (data : ByteArray) (limits : Limits) : Except Stop (ByteArray × Nat) :=
  match Compression.Zlib.decode data { output := some limits.data } with
  | { output, used, ended := .done } => .ok (output, used)
  | { used, ended := .needsInput, .. } => .error (.wrong ⟨used, .dataEnd⟩)
  | { used, ended := .error _, .. } => .error (.wrong ⟨used, .data⟩)
  | { ended := .limit _, .. } => .error (.limit "decoded data")

/-- The value of a parameter that is a number, or the one that holds without it. -/
def number (place : Place) (table : Table) (parameters : Dictionary) (entry : Entry) : Nat :=
  match table.get place parameters entry with
  | some (.integer n) => n.toNat
  | _ => 0

/-- Undo the predictor that the parameters of LZWDecode and FlateDecode name (table 8, 0xca6d930a, 0x5210c01a; 7.4.4.3: 0x41e922d4; 7.4.4.4:
0x0af60ae8). They have to be those that the data were made with (0x3e13bb0d), and nothing in the data says so. -/
def unpredicted (place : Place) (parameters : Dictionary) (data : ByteArray) : Except Fault ByteArray :=
  let number := number place Gen.FlateLzwParameters parameters
  let layout : Predictor.Layout :=
    { colors := number Gen.FlateLzwParameters.Colors, bitsPerComponent := number Gen.FlateLzwParameters.BitsPerComponent,
      columns := number Gen.FlateLzwParameters.Columns }
  Predictor.undo (number Gen.FlateLzwParameters.Predictor) layout data

/-- The parameters of CCITTFaxDecode (7.4.6: 0xa83df259, 0xd778b1cd; table 11), which have to be those that the data were made with
(0x198cfa3f). Of `K` only the sign counts (0x33e7c418, 0xab7056fe, 0x430425a3, 0x11063c68). -/
def faxParameters (place : Place) (parameters : Dictionary) : Fax.Parameters :=
  let get := Gen.FaxParameters.get place parameters
  let number := number place Gen.FaxParameters parameters
  let isOn (entry : Entry) : Bool := get entry == some (.boolean true)
  { k := match get Gen.FaxParameters.K with | some (.integer k) => k | _ => 0
    endOfLine := isOn Gen.FaxParameters.EndOfLine
    isByteAligned := isOn Gen.FaxParameters.EncodedByteAlign
    columns := number Gen.FaxParameters.Columns
    rows := number Gen.FaxParameters.Rows
    endOfBlock := isOn Gen.FaxParameters.EndOfBlock
    blackIs1 := isOn Gen.FaxParameters.BlackIs1
    damaged := number Gen.FaxParameters.DamagedRowsBeforeError }

/-- What one filter gives (table 6), with its parameters, but for that of JBIG2, one of whose parameters is a stream with filters of its
own. JPEG is ISO/IEC 10918 (4.2, 0x21403ac4), and the fax filters are those of T.4 and T.6 (0x3fa3354f). -/
def undoOther (place : Place) (limits : Limits) (name : String) (parameters : Dictionary) (data : ByteArray) : Except Stop ByteArray := do
  match name with
  | "ASCIIHexDecode" => return (← asciiHex data).1
  | "ASCII85Decode" => return (← ascii85 data).1
  | "RunLengthDecode" => return (← runLength data limits.data).1
  | "LZWDecode" =>
    let early := number place Gen.FlateLzwParameters parameters Gen.FlateLzwParameters.EarlyChange
    let (data, _) ← Lzw.decode data early limits.data
    unpredicted place parameters data
  | "FlateDecode" =>
    let (data, _) ← flate data limits
    unpredicted place parameters data
  | "CCITTFaxDecode" => return (← Fax.decode data (faxParameters place parameters) limits.data).1
  | "DCTDecode" => return (← Dct.decode place parameters data limits).1
  -- 0xa428f2df, 0xd77471d0. What else such data say of their image is in `Pdf.Graphics.Jpx`.
  | "JPXDecode" => Jpx.undo data limits.data
  -- What it decrypts is decrypted when the file is read (`Security.streamData`, 0xd9021cf0), and in a file that is not encrypted there is
  -- nothing for it to do.
  | "Crypt" => return data
  | _ => throw (.wrong ⟨0, .filter name⟩)

/-- Filters, each with its parameters: a name, or an array of them, with a dictionary for each, where null and nothing are one without any
(table 5, 0xfab57620, 0xdbcea1d8, 0xfeda8e05, 0x5974b5c2; 7.4.1: 0xbf2d7cc3). -/
def namedBy (place : Place) (filter parameters : Option Object) : Except Fault (List (String × Dictionary)) :=
  let parameters := parameters.getD .null
  let dictionary (object : Object) := (place.follow object).entries
  match filter with
  | none => .ok []
  | some (.name name) =>
    let own := match parameters with
      | .array (first :: _) => first
      | object => object
    .ok [(name, dictionary own)]
  | some (.array names) => names.mapIdx (·, ·) |>.mapM fun (i, name) =>
    let own := match parameters with
      | .array all => all[i]?.getD .null
      | object => if names.length = 1 then object else .null
    match place.follow name with
    -- 7.4.10, 0xabc7d45c
    | .name "Crypt" => if i = 0 then .ok ("Crypt", dictionary own) else .error ⟨0, .filter "Crypt"⟩
    | .name name => .ok (name, dictionary own)
    | _ => .error ⟨0, .object⟩
  | some _ => .error ⟨0, .object⟩

/-- The filters that a stream names for its own data. -/
def named (place : Place) (entries : Dictionary) : Except Fault (List (String × Dictionary)) :=
  namedBy place (Gen.Stream.get place entries Gen.Stream.Filter) (Gen.Stream.get place entries Gen.Stream.DecodeParms)

/-- Whether the data of a stream are in another file, which its dictionary names. What the stream itself has is ignored then (7.3.8.1:
0x1ab1f158; table 5: 0x4ef09b59, 0x88182138). -/
def isElsewhere (place : Place) (entries : Dictionary) : Bool := (Gen.Stream.get place entries Gen.Stream.F).isSome

/-- The filters of the data that a stream has (0xfbbb5b45). Whether a viewer reads another file at all is its own, and whoever does takes
`decodedElsewhere` for it. -/
def ofStream (place : Place) (entries : Dictionary) : Except Stop (List (String × Dictionary)) := do
  if isElsewhere place entries then throw (.unsupported "the data of a stream in another file (7.3.8.1)")
  named place entries

/-- The segments that several pictures can share, which are on no page and stand in a stream of their own (7.4.7, 0xea2af555; table 12,
0xd799093e, 0x066b59ba). They are no picture, so JBIG2Decode itself is none of its filters. -/
def sharedSegments (place : Place) (limits : Limits) (parameters : Dictionary) : Except Stop (List Jbig2.Segment) := do
  match Gen.Jbig2Parameters.get place parameters Gen.Jbig2Parameters.JBIG2Globals with
  | some (.stream entries data) =>
    let data ← (← ofStream place entries).foldlM (init := data) fun data (name, parameters) => undoOther place limits name parameters data
    Jbig2.segmentsAt data (data.size + 1) 0
  | _ => return []

/-- JBIG2Decode (7.4.7, 0xf9e03e19): the page whose segments are the data, one bit for a pixel (0x0d6ab3ed), each row with whole bytes.

The segments stand one after the other, each header with its data, and nothing is around them: no header of a file and no marker
(0x0e860ac5, 0x90a4a286, 0x8e50c454, 0x6e14e204, 0xc898af32). All of them belong to one page, which is 1 (0x94e556f0, 0xcca1dd8c,
0xc1648bae), or to none. Segments that say that a page or a file ends don't have to be there, and change nothing where they are
(0x15ea6523). Those with colors are not allowed and stop the filter (0x7ed72153). In a PDF black is 0, and in JBIG2 it is 1 (T.88, 5.6), so
each bit is turned round, as viewers do it: the text doesn't say so. -/
def jbig2 (place : Place) (limits : Limits) (parameters : Dictionary) (data : ByteArray) : Except Stop ByteArray := do
  let shared ← sharedSegments place limits parameters
  let own ← Jbig2.segmentsAt data (data.size + 1) 0
  let pages := (own.map (·.header.page)).eraseDups.filter (· ≠ 0)
  -- Where there is only one page, it is clear which one is meant, whatever its number.
  let number := match pages with | [number] => number | _ => 1
  let own := own.filter fun segment => segment.header.page = 0 || segment.header.page = number
  let page ← Jbig2.readPage (shared ++ own) limits.data
  return page.picture.negated.rows

/-- What a filter gives (table 6), with its parameters. -/
def undo (place : Place) (limits : Limits) (name : String) (parameters : Dictionary) (data : ByteArray) : Except Stop ByteArray :=
  match name with
  | "JBIG2Decode" => jbig2 place limits parameters data
  | _ => undoOther place limits name parameters data

end Filter

/-- The data in front of some filters, which are undone one after the other (0x407032dc). -/
def Filter.undoAll (place : Place) (limits : Limits) (filters : List (String × Dictionary)) (data : ByteArray) : Except Stop ByteArray :=
  filters.foldlM (init := data) fun data (name, parameters) => Filter.undo place limits name parameters data

/-- The data of a stream as they were before its filters. 3, 0x4c28be60. -/
def decoded (place : Place) (entries : Dictionary) (data : ByteArray) (limits : Limits := {}) : Except Stop ByteArray := do
  Filter.undoAll place limits (← Filter.ofStream place entries) data

/-- The same for a stream whose data are in another file, by what that one has in it. Two entries of their own are for the filters of these,
and say the same of them (0x5261277b; table 5: 0x1884607f, 0x9ff41c53, 0xa902e759, 0x85377a32). The data are not encrypted with the file
that names them (7.6.2, 0x07d617f2). -/
def decodedElsewhere (place : Place) (entries : Dictionary) (contents : ByteArray) (limits : Limits := {}) : Except Stop ByteArray := do
  let get := Gen.Stream.get place entries
  Filter.undoAll place limits (← Filter.namedBy place (get Gen.Stream.FFilter) (get Gen.Stream.FDecodeParms)) contents

end Pdf
