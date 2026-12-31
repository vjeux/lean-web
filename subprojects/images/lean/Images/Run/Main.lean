import Images.Jpeg.Files
import Images.Jpeg.Libjpeg.Shown
import Images.Webp.Decode
import Images.Bmp.Browser
import Images.Bmp.Check
import Crypto.Hash.Function
import Protocol.Batch

/-!
# Images, decoded, for the suites (spec 066 FR10)

`lean-web-images` answers a line of JSON for each line of JSON. `{"format": "jpeg", "file": "<path>"}` asks for an image, or with `"data": "<hexadecimal digits>"` in the place of the path, and may say

* `"profile": "browser"`, for what browsers show of a JPEG file, by libjpeg-turbo's rules, or of a WebP file, in the place of what the text says, and for a bitmap or an icon `"chromium"`, `"firefox"` or `"webkit"`, for the picture that a
  page has of it there;
* `"side"` and `"pixels"`, the largest image that is decoded (FR9);
* `"to": "<path>"`, for a file with the pixels of a bitmap, or of all pictures of an icon or a cursor, each as red, green, blue and alpha;
* `"rules": true`, for the rules of Microsoft's pages that a bitmap or an icon breaks, `"problems"`;
* `"samples": <bytes>`, by the text, for the samples of each component as hexadecimal digits, if it has no more bytes of them.

The answer has `"ended"`, `done` or the name of what stopped it, and then `"profile"`, `"width"`, `"height"` and `"bits"` for a sample. By the text it has also `"process"`, `"arithmetic"`, `"problems"`, `"whole"`, whether the end
of the image was there, and `"components"`: of each one its identifier, its size and the MD5 of its samples row by row, two bytes for each when it has more than 8 bits, the higher one first. For a browser it has `"colors"`, what the
components are, and `"shown"`: of each line of the image the MD5 of its pixels, each with its samples beside each other, and of all these sums the MD5.
-/

namespace Images.Run

open Protocol (Json)

/-- Bytes as hexadecimal digits, and the MD5 sum of some. -/
def digitsOf (bytes : ByteArray) : String := bytes.foldl (init := "") fun out b => (out.push (Nat.digitChar (b.toNat / 16))).push (Nat.digitChar (b.toNat % 16))
def sum (bytes : ByteArray) : String := digitsOf (Crypto.Hash.md5.digest bytes)

/-- A name with what stands behind it: `noTable 0 1` of `Images.Jpeg.Stop.noTable 0 1`. -/
def nameOf {α : Type} [Repr α] (a : α) : String :=
  let words := (((repr a).pretty 100000).splitOn " ").map fun word =>
    let last := (word.splitOn ".").getLastD word
    String.ofList (last.toList.filter fun c => c ≠ '(' && c ≠ ')')
  " ".intercalate words

/-- What is said of a file, and the pixels of its pictures, one after the other. -/
structure Said where
  json : Json
  bytes : ByteArray := .empty

namespace Jpeg

open Images.Jpeg
open Images.Gen.Jpeg (FrameComponent)
/-- A sample as one byte or two. -/
def add (bits : Nat) (out : ByteArray) (v : Int) : ByteArray := if bits ≤ 8 then out.push v.toNat.toUInt8 else (out.push (v.toNat / 256).toUInt8).push v.toNat.toUInt8

/-- The components, each with its samples when there are no more than `most` bytes of them. -/
def componentsOf (bits most : Nat) (components : Array (FrameComponent × Plane)) : Json :=
  .arr <| components.toList.map fun (own, plane) =>
    let bytes := plane.values.foldl (add bits) .empty
    .obj <| [("id", .num own.C), ("width", .num plane.width), ("height", .num plane.height), ("md5", .str (sum bytes))] ++ if bytes.size ≤ most then [("samples", .str (digitsOf bytes))] else []

/-- What the text says of a file. -/
def byText (data : ByteArray) (limits : Limits) (most : Nat) : Json := match decode data limits with
  | .error why => .obj [("ended", .str (nameOf why)), ("profile", .str "text")]
  | .ok d => .obj [
    ("ended", .str "done"), ("profile", .str "text"), ("width", .num d.width), ("height", .num d.height), ("bits", .num d.precision), ("components", componentsOf d.precision most d.components),
    ("process", .str (nameOf d.coding.process)), ("arithmetic", .bool d.coding.isArithmetic), ("problems", .arr (d.problems.toList.map fun one => .str (nameOf one))), ("whole", .bool d.isWhole)]

/-- What browsers show of it. -/
def inBrowsers (data : ByteArray) (limits : Limits) : Json := match Libjpeg.show_ data limits with
  | .error why => .obj [("ended", .str (nameOf why)), ("profile", .str "browser")]
  | .ok d =>
    let sums := d.runs.foldl (init := .empty) fun out (count, line) =>
      let own := Crypto.Hash.md5.digest line
      Nat.fold count (init := out) fun _ _ out => out ++ own
    .obj [
      ("ended", .str "done"), ("profile", .str "browser"), ("width", .num d.width), ("height", .num d.height), ("bits", .num d.precision), ("colors", .str (nameOf d.colors)), ("shown", .str (sum sums))]

end Jpeg

namespace Webp

open Images.Webp

/-- The pixels of a picture as red, green, blue and alpha. -/
def bytesOf (p : Picture) : ByteArray :=
  p.pixels.foldl (init := .emptyWithCapacity (4 * p.pixels.size)) fun out pixel => (((out.push (RED pixel)).push (GREEN pixel)).push (BLUE pixel)).push (ALPHA pixel)

/-- What a file shows: its picture, or each canvas of an animation, over a background that is transparent for `browser`. -/
def shown (data : ByteArray) (limits : Limits) (inBrowser : Bool) : Json := match read data with
  | .error why => .obj [("ended", .str (nameOf (Stop.file why)))]
  | .ok file =>
    if file.animation.isSome then match file.play (if inBrowser then some 0 else none) none limits with
      | .error why => .obj [("ended", .str (nameOf why))]
      | .ok a => .obj [
        ("ended", .str ((a.stopped.map nameOf).getD "done")), ("width", .num ((file.canvas?.map (·.1)).getD 0)), ("height", .num ((file.canvas?.map (·.2)).getD 0)), ("plays", .num (a.plays.getD 0)),
        ("frames", .arr (a.shown.toList.map fun one => .obj [("duration", .num one.duration), ("md5", .str (sum (bytesOf one.canvas)))]))]
    else match file.picture limits with
      | .error why => .obj [("ended", .str (nameOf why))]
      | .ok p => .obj [("ended", .str ((p.stopped.map nameOf).getD "done")), ("width", .num p.width), ("height", .num p.height), ("rows", .num p.rows), ("md5", .str (sum (bytesOf p)))]

end Webp

namespace Bmp

open Images.Bmp

/-- A picture. Its sum is only for who does not get the pixels. -/
def shownOf (hasSum : Bool) (p : Picture) : Said :=
  let bytes := Webp.bytesOf { width := p.width, height := p.height, pixels := p.pixels }
  { json := .obj ([("ended", .str "done"), ("width", .num p.width), ("height", .num p.height)] ++ if hasSum then [("md5", .str (sum bytes))] else []), bytes }

/-- What a bitmap file shows. -/
def shown (hasSum : Bool) (limits : Limits) (data : ByteArray) : Said := match picture data limits with
  | .error why => { json := .obj [("ended", .str (nameOf why))] }
  | .ok p => shownOf hasSum p

/-- The same with which rules the file breaks, by their names. -/
def Said.breaking {α : Type} [Repr α] (own : Said) (rules : List α) : Said := match own.json with
  | .obj members => { own with json := .obj (members ++ [("problems", .arr (rules.map (.str <| nameOf ·)))]) }
  | _ => own

/-- A browser by its name. -/
def profile (name : String) : Except String Browser.Profile := match name with
  | "chromium" => .ok .chromium
  | "firefox" => .ok .firefox
  | "webkit" => .ok .webkit
  | other => .error s!"no profile `{other}`"

/-- What a page has of a file. -/
def onPage (hasSum : Bool) (show_ : ByteArray → Option Picture) (data : ByteArray) : Said := (show_ data).elim { json := .obj [("ended", .str "refused")] } (shownOf hasSum)

/-- What each entry of an icon or cursor file shows. -/
def icons (hasSum : Bool) (limits : Limits) (data : ByteArray) : Said := match Ico.read data with
  | .error why => { json := .obj [("ended", .str (nameOf why))] }
  | .ok f =>
    let all : List Said := f.entries.toList.map fun e => match Ico.picture (f.bytes e) limits with
      | .error why => { json := .obj [("ended", .str (nameOf why))] }
      | .ok p => shownOf hasSum p
    { json := .obj [("ended", .str "done"), ("entries", .arr (all.map (·.json)))], bytes := all.foldl (fun out one => out ++ one.bytes) .empty }

end Bmp

/-- What is said of the bytes of a file, by what the request asks. -/
def sayer (request : Json) : Except String (ByteArray → Said) := do
  let limits : Limits := { side := ← request.getD "side" (Option.map some ∘ Json.nat?) none, pixels := ← request.getD "pixels" (Option.map some ∘ Json.nat?) none }
  let most ← request.getD "samples" Json.nat? 0
  let ofBitmaps := if limits = {} then Images.Bmp.usual else limits
  let asksRules ← request.getD "rules" Json.bool? false
  let hasSum := (← request.getD "to" (Option.map some ∘ Json.str?) none).isNone
  match ← request.get "format" Json.str?, ← request.getD "profile" Json.str? "text" with
  | "jpeg", "text" => return fun data => { json := Jpeg.byText data limits most }
  | "jpeg", "browser" => return fun data => { json := Jpeg.inBrowsers data limits }
  | "jpeg", other => throw s!"no profile `{other}`"
  | "bmp", "text" => return fun data => Bmp.Said.breaking (Bmp.shown hasSum ofBitmaps data) (if asksRules then ((Images.Bmp.problems data).toOption.getD []) else [])
  | "ico", "text" => return fun data => Bmp.Said.breaking (Bmp.icons hasSum ofBitmaps data) (if asksRules then ((Images.Ico.read data).toOption.map (·.problems ofBitmaps)).getD [] else [])
  | "bmp", name => return Bmp.onPage hasSum (← Bmp.profile name).bitmap?
  | "ico", name => return Bmp.onPage hasSum ((← Bmp.profile name).icon? · ofBitmaps)
  | "webp", profile => return fun data => { json := Webp.shown data limits (profile = "browser") }
  | other, _ => throw s!"no format `{other}`"

def answer (request : Json) : Except String (IO Json) := do
  let say ← sayer request
  let named (name : String) : Except String (Option String) := request.getD name (Option.map some ∘ Json.str?) none
  let to ← named "to"
  let data : IO ByteArray ← match ← named "file" with
    | some path => pure (IO.FS.readBinFile path)
    | none => pure <$> request.get "data" Json.hex?
  return do
    let own := say (← data)
    if let some path := to then IO.FS.writeBinFile path own.bytes
    return own.json

end Images.Run

def main : IO UInt32 := Protocol.serve Images.Run.answer
