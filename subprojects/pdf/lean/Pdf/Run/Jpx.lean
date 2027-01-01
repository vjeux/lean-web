import Pdf.Graphics.Image
import Pdf.Graphics.Screen
import Pdf.Run.Codestreams

/-!
# JPEG 2000 for its suite and its comparison (spec 070 FR7, FR21)

`{"jpx": {"file": "<path>"}}` asks for the samples of each component of a codestream, with `"reduction"` for a smaller one, `{"jpx": {"image": "<path>"}}`
for a file as an image of a PDF with its
colors, `{"jpx": {"seed": n}}` for a codestream that nobody wrote, with what is decoded of it, and `{"jpx": {"data": "<digits>"}}` for what is decoded of
one that is given.
-/

namespace Pdf.Run.Jpx

open Jpeg2000
open Protocol (Json)
open Streams (hex)

/-- A sample as two bytes, or four where it has more bits: the lowest ones of it, the highest byte first. -/
def digits (bits : Nat) (values : Array Int) : String :=
  let bytes := if bits ≤ 16 then 2 else 5
  hex (values.foldl (init := ByteArray.emptyWithCapacity (bytes * values.size)) fun out value =>
    let own := (value % 256 ^ bytes).toNat
    bytes.fold (init := out) fun i _ out => out.push (own / 256 ^ (bytes - 1 - i)).toUInt8)

def wrong (stop : Stop) : Json := .obj [("wrong", .str (((toString (repr stop)).replace "Pdf.Wrong." "").replace "Pdf.Stop." ""))]

def faultsOf (faults : List Fault) : String × Json :=
  ("faults", .arr (faults.map fun fault => .str (match fault.wrong with | .jpeg2000 part => part | _ => "another one")))

def ofPicture (picture : Picture) : List (String × Json) := [
  ("components", .arr (picture.planes.toList.map fun plane => .obj [
    ("bits", .num plane.component.bits), ("signed", .bool plane.component.isSigned), ("width", .num plane.width), ("height", .num plane.height),
    ("samples", .str (digits plane.component.bits plane.values))])), faultsOf picture.faults]

def most : Nat := 2 ^ 30

/-- The colors of an image on a screen as the text has them, as red, green and blue of 16 bits each. A color that was there before is not made again. -/
def onScreen (place : Place) (entries : Dictionary) (samples : ByteArray) : Except Stop ByteArray := do
  let image ← Image.readImage place [] entries samples { data := most }
  let count := image.samples.width * image.samples.height
  let (out, _) ← count.foldM (init := (ByteArray.emptyWithCapacity (6 * count), (∅ : Std.HashMap (List Nat) ByteArray))) fun i _ (out, known) => do
    let (x, y) := (i % image.samples.width, i / image.samples.width)
    let own := image.samples.at' x y
    match known[own]? with
    | some color => return (out ++ color, known)
    | none =>
      let .ok color := Screen.byText.convert {} .rgb image.space (image.colorAt x y) | throw (.unsupported "a color that the screen has none for")
      let bytes := color.foldl (init := ByteArray.empty) fun all part =>
        let value := (65535 * ColorSpace.unit.clip part + 1 / 2).floor.toNat
        (all.push (value / 256).toUInt8).push value.toUInt8
      return (out ++ bytes, known.insert own bytes)
  return out

/-- A file as the image of a PDF shows it that says nothing but its size: red, green and blue, or gray, with what is mixed undone and a mask where its data say
how much of the colors is there. T.803's annex G compares such files. Where a profile or CIELAB says the colors, they are those of a screen. -/
def ofImage (data : ByteArray) : Except Stop Json := do
  let image ← Jpeg2000.readAnyImage data most
  let hasMask := image.channels.any fun own => own.kind = 1
  let size : Dictionary := [("Width", .integer image.width), ("Height", .integer image.height)]
  let entries := size ++ [("Filter", .name "JPXDecode")] ++ if hasMask then [("SMaskInData", .integer 1)] else []
  let place : Place := { version := ⟨2, 0⟩ }
  let (entries, samples, _) ← Filter.Jpx.withoutFilter place entries data { data := most }
  let isMeasured := match entries.lookup "ColorSpace" with | some (.array (.name name :: _)) => name = "ICCBased" || name = "Lab" | _ => false
  let asShown : Dictionary := [("ColorSpace", .name "DeviceRGB"), ("BitsPerComponent", .integer 16)]
  let (entries, samples) ← if isMeasured then do
      let samples ← onScreen place entries samples
      pure (asShown ++ entries.filter fun (key, _) => !["ColorSpace", "BitsPerComponent"].contains key, samples)
    else pure (entries, samples)
  let number (name : String) : Int := match entries.lookup name with | some (.integer own) => own | _ => 0
  let (space, components) := match entries.lookup "ColorSpace" with
    | some (.name "DeviceGray") => ("gray", 1)
    | some (.name "DeviceRGB") => ("rgb", 3)
    | some (.name "DeviceCMYK") => ("cmyk", 4)

    | _ => ("another one", 0)
  let mask := match entries.lookup "SMask" with | some (.stream _ mask) => hex mask | _ => ""
  return .obj [("width", .num image.width), ("height", .num image.height), ("components", .num components), ("bits", .num (number "BitsPerComponent")),
    ("space", .str space), ("samples", .str (hex samples)), ("mask", .str mask), faultsOf image.faults]

/-- What a comparison has to know of a codestream that is given: whether a component is on the irreversible path, whose arithmetic is each decoder's. -/
def kindsOfData (data : ByteArray) : List String :=
  match readCodestream (startOf data 0 data.size) with
  | .error _ => []
  | .ok (own, _) =>
    let codings := (own.main :: own.parts.map (·.settings)).flatMap fun own => (own.style.toList.map (·.coding)) ++ own.codings.map (·.2)
    if codings.any (!·.isReversible) then ["9-7"] else []

def answer (request : Json) : Except String (IO Json) := do
  match request.field? "file", request.field? "image", request.field? "seed", request.field? "data" with
  | some (.str path), _, _, _ => return do
    let reduction := match request.field? "reduction" with | some (.num count) => count.toNat | _ => 0
    match decode (← IO.FS.readBinFile path) most (reduction := reduction) with
    | .ok picture => return .obj (ofPicture picture)
    | .error stop => return wrong stop
  | _, some (.str path), _, _ => return do
    match ofImage (← IO.FS.readBinFile path) with
    | .ok image => return image
    | .error stop => return wrong stop
  | _, _, some (.num seed), _ =>
    let (own, data) := Codestreams.stream seed.toNat
    let own : List (String × Json) := [("data", .str (hex data)), ("kinds", .arr ((Codestreams.kindsOf own.plan).map .str)),
      ("refused", .arr ((Codestreams.refusedBy own.plan data).map .str))]
    return pure <| match decode data most with
      | .ok picture => .obj (own ++ ofPicture picture)
      | .error stop => wrong stop
  | _, _, _, some (.str text) =>
    let some data := bytes? text | throw "`data` is not in hexadecimal digits"
    let given : List (String × Json) := [("data", .str text), ("kinds", .arr ((kindsOfData data).map .str))]
    return pure <| match decode data most with
      | .ok picture => .obj (given ++ ofPicture picture)
      | .error stop => wrong stop
  | _, _, _, _ => throw "neither `file` nor `image` nor `seed` nor `data`"

end Pdf.Run.Jpx
