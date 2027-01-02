import Images.Jpeg.Browser
import Images.Jpeg.Exif
import Images.Jpeg.Files
import Images.Jpeg.Libjpeg.Shown
import Images.Jpeg.View
import Images.Webp.Decode
import Images.Bmp.Browser.Page
import Images.Bmp.Check
import Images.Png.Browser.Page
import Images.Gif.Browser.Page
import Images.Gif.Check
import Crypto.Hash.Function
import Protocol.Batch

/-!
# Images, decoded, for the suites (spec 066 FR10)

`lean-web-images` answers a line of JSON for each line of JSON. `{"format": "jpeg", "file": "<path>"}` asks for an image, or with `"data": "<hexadecimal digits>"` in the place of the path, and may say

* `"profile"`, `"chromium"`, `"firefox"` or `"webkit"`, for what a page has there of a bitmap, an icon, a JPEG, PNG or GIF file, in the place of what the text says; `"libjpeg"` for what libjpeg-turbo's program `djpeg` gives for a JPEG file, without the
  colors of a profile and the way up that Exif says, and `"libjpeg-upright"` for the same that way up; and `"browser"` for what browsers show of a WebP file;
* `"side"` and `"pixels"`, the largest image that is decoded (FR9);
* `"to": "<path>"`, for a file with the pixels of a picture, or of all pictures of an icon, a cursor or an animation, each as red, green, blue and alpha;
* `"part"`, `"icc"`, `"exif"` or `"xmp"`, for that in the place of the pixels of a JPEG file: the ICC profile, put together from its parts as libjpeg-turbo does, Exif's directories, or the packet of XMP;
* `"rules": true`, for the rules of Microsoft's pages that a bitmap or an icon breaks, or those of GIF89a that a GIF file does, `"problems"`;
* `"samples": <bytes>`, by the text, for the samples of each component as hexadecimal digits, if it has no more bytes of them.

The answer has `"ended"`, `done` or the name of what stopped it, and then `"profile"`, `"width"`, `"height"` and `"bits"` for a sample. By the text it has also `"process"`, `"arithmetic"`, `"icc"`, the MD5 sum of its ICC profile, `"problems"`, `"whole"`, whether the end
of the image was there, and `"components"`: of each one its identifier, its size and the MD5 of its samples row by row, two bytes for each when it has more than 8 bits, the higher one first. By libjpeg-turbo it has `"colors"`, what the
components are, and `"shown"`: of each line of the image the MD5 of its pixels, each with its samples beside each other, and of all these sums the MD5.

Samples of a JPEG file that have more than 8 bits are given as they are, in 16 bits, with how many it has, `"depth"`: by the text those of a file in gray, and by libjpeg-turbo also those in color. The MD5 sums of its components are for who asks for no pixels.
Where no text says which colors they are it ends with `noColors` for who does.

Of a PNG file the text says how the reading `"stopped"`, whether the image is `"whole"`, its `"problems"`, and of an animation `"plays"`, its `"frames"`, each with the seconds that it is shown as `"num"` and `"den"`, and what is `"wrong"` with it. The pixels are those of the static image and then of the output
buffer behind each frame, with `"bits"` for each sample, of 16 the higher byte first. A browser's frames have `"milliseconds"`, and one that `"fails"` has no pixels. In front of them stands the picture that an element gives a canvas,
which is as large as `"element"` says, if that is there: then the browser makes its picture larger or smaller for that.

A GIF file is its frames, by the text too, which has no picture for the whole file: in front of them stands the first one again. Where nothing is drawn it is clear, for GIF89a says of a background color only what it is for, and no browser has one.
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

/-- The pixels of a picture as red, green, blue and alpha. -/
def bytesOf (p : Images.Webp.Picture) : ByteArray :=
  p.pixels.foldl (init := .emptyWithCapacity (4 * p.pixels.size)) fun out pixel => (((out.push (Images.Webp.RED pixel)).push (Images.Webp.GREEN pixel)).push (Images.Webp.BLUE pixel)).push (Images.Webp.ALPHA pixel)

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

/-- Samples of red, green and blue with more than 8 bits, each in two bytes as it is, and opaque. -/
def wide (said : List (String × Json)) (depth : Nat) (samples : Array Nat) : Said where
  json := .obj (said ++ [("bits", .num 16), ("depth", .num depth)])
  bytes := (samples.foldl (init := (ByteArray.emptyWithCapacity (samples.size / 3 * 8), 0)) fun (out, i) (v : Nat) => let out := add 16 out v; if i = 2 then (add 16 out 65535, 0) else (out, i + 1)).1

/-- The segments for applications, each with its number. -/
def segmentsFor (data : ByteArray) : List (Nat × ByteArray) := (segmentsOf data).filterMap fun (marker, own) => match marker with | .app n => some (n, own) | _ => none

/-- Those in front of the image data. -/
def segmentsInFront (data : ByteArray) : List (Nat × ByteArray) :=
  ((segmentsOf data).takeWhile fun (marker, _) => marker ≠ .sos).filterMap fun (marker, own) => match marker with | .app n => some (n, own) | _ => none

/-- The size of an element, where that isn't the one of its picture. -/
def elementOf (size? : Option (Nat × Nat)) : List (String × Json) := match size? with | some (w, h) => [("element", .arr [.num w, .num h])] | none => []

/-- What the text says of a file, and its picture where somebody asks for pixels. It stands the way up that Exif says, and HTML gives an element another size by the resolution that is there. -/
def byText (data : ByteArray) (limits : Limits) (most : Nat) (hasPixels : Bool) : Said := match decode data limits with
  | .error why => { json := .obj [("ended", .str (nameOf why)), ("profile", .str "text")] }
  | .ok d =>
  let problems := ("problems", Json.arr (d.problems.toList.map fun one => .str (nameOf one)))
  match if hasPixels then d.picture? else none, if hasPixels then d.gray? else none with
  | some p, _ =>
    let said := Images.Jpeg.Exif.said (segmentsInFront data) d.width d.height
    let p := Images.Browser.turned said.way p
    { json := .obj ([("ended", .str "done"), ("profile", .str "text"), ("width", .num p.width), ("height", .num p.height), problems] ++ elementOf said.size?), bytes := bytesOf { width := p.width, height := p.height, pixels := p.pixels } }
  | none, some samples => wide [("ended", .str "done"), ("profile", .str "text"), ("width", .num d.width), ("height", .num d.height), problems] d.precision (samples.flatMap fun v => #[v.toNat, v.toNat, v.toNat])
  | none, none =>
  if hasPixels then { json := .obj [("ended", .str "noColors"), ("profile", .str "text"), ("width", .num d.width), ("height", .num d.height), problems] } else .mk (bytes := .empty) <| .obj [
    ("ended", .str "done"), ("profile", .str "text"), ("width", .num d.width), ("height", .num d.height), ("bits", .num d.precision), ("components", componentsOf d.precision most d.components),
    ("process", .str (nameOf d.coding.process)), ("arithmetic", .bool d.coding.isArithmetic), problems, ("whole", .bool d.isWhole),
    -- The sum of the ICC profile that stands in its segments, put together.
    ("icc", (d.said.profile.map fun own => .str (sum own)).getD .null)]

/-- What `djpeg` gives for it, with pixels where somebody asks for them, and with `isUpright` the way up that Exif says. -/
def byLibjpeg (data : ByteArray) (limits : Limits) (hasPixels isUpright : Bool) : Said := match Libjpeg.show_ data limits with
  | .error why => { json := .obj [("ended", .str (nameOf why)), ("profile", .str "libjpeg")] }
  | .ok d => match if hasPixels then d.pixels? else none with
  | some pixels =>
    let way := if isUpright then (Images.Jpeg.Exif.said (segmentsInFront data) d.width d.height).way else {}
    let p := Images.Browser.turned way { width := d.width, height := d.height, pixels }
    { json := .obj [("ended", .str "done"), ("profile", .str "libjpeg"), ("width", .num p.width), ("height", .num p.height)], bytes := bytesOf { width := p.width, height := p.height, pixels := p.pixels } }
  | none => match if hasPixels then d.wide? else none with
  | some samples => wide [("ended", .str "done"), ("profile", .str "libjpeg"), ("width", .num d.width), ("height", .num d.height)] d.precision samples
  | none =>
    let sums := d.runs.foldl (init := .empty) fun out (count, line) =>
      let own := Crypto.Hash.md5.digest line
      Nat.fold count (init := out) fun _ _ out => out ++ own
    { json := .obj [
      ("ended", .str "done"), ("profile", .str "libjpeg"), ("width", .num d.width), ("height", .num d.height), ("bits", .num d.precision), ("colors", .str (nameOf d.colors)), ("shown", .str (sum sums))] }

/-- A part of its segments by its name. -/
def part (name : String) (data : ByteArray) : Except String (Option ByteArray) := do
  let segments := segmentsFor data
  match name with
  | "icc" => return Browser.icc? .firefox segments
  | "exif" => return Images.Jpeg.Exif.structure? segments
  | "xmp" => return Images.Jpeg.Exif.xmp? segments
  | other => throw s!"no part `{other}`"

end Jpeg

namespace Webp

open Images.Webp

/-- What a file shows with its pixels: its picture, or each canvas of an animation behind the first one, each with the milliseconds of its frame, over a background that is transparent for `browser`. -/
def pictured (data : ByteArray) (limits : Limits) (inBrowser : Bool) : Said := match read data with
  | .error why => { json := .obj [("ended", .str (nameOf (Stop.file why)))] }
  | .ok file =>
    if file.animation.isSome then match file.play (if inBrowser then some 0 else none) none limits with
      | .error why => { json := .obj [("ended", .str (nameOf why))] }
      | .ok a =>
        let (width, height) := file.canvas?.getD (0, 0)
        let first := (a.shown[0]?.map (·.canvas)).getD { width, height, pixels := .replicate (width * height) 0 }
        { json := .obj [("ended", .str ((a.stopped.map nameOf).getD "done")), ("width", .num width), ("height", .num height), ("plays", a.plays.elim .null fun n => .num n),
            ("frames", .arr (a.shown.toList.map fun one => .obj [("milliseconds", .num one.duration)]))]
          bytes := a.shown.foldl (fun out one => out ++ bytesOf one.canvas) (bytesOf first) }
    else match file.picture limits with
      | .error why => { json := .obj [("ended", .str (nameOf why))] }
      | .ok p => { json := .obj [("ended", .str ((p.stopped.map nameOf).getD "done")), ("width", .num p.width), ("height", .num p.height), ("rows", .num p.rows)], bytes := bytesOf p }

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
  let bytes := bytesOf { width := p.width, height := p.height, pixels := p.pixels }
  { json := .obj ([("ended", .str "done"), ("width", .num p.width), ("height", .num p.height)] ++ if hasSum then [("md5", .str (sum bytes))] else []), bytes }

/-- What a bitmap file shows. -/
def shown (hasSum : Bool) (limits : Limits) (data : ByteArray) : Said := match picture data limits with
  | .error why => { json := .obj [("ended", .str (nameOf why))] }
  | .ok p => shownOf hasSum p

/-- The same with which rules the file breaks, by their names. -/
def Said.breaking {α : Type} [Repr α] (own : Said) (rules : List α) : Said := match own.json with
  | .obj members => { own with json := .obj (members ++ [("problems", .arr (rules.map (.str <| nameOf ·)))]) }
  | _ => own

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

namespace Png

open Images.Png

/-- Samples as bytes: as they are where the largest one has 8 bits, of 16 bits the higher byte first, and others as the nearest of 8 bits (PNG 3 §13.12). -/
def put (most : Nat) (out : ByteArray) (v : Nat) : ByteArray :=
  if most = 65535 then (out.push (v / 256).toUInt8).push v.toUInt8 else out.push (if most = 255 then v.toUInt8 else (scale v most 255).toUInt8)
def putPixel (most : Nat) (out : ByteArray) (p : Pixel) : ByteArray := put most (put most (put most (put most out p.red) p.green) p.blue) p.alpha

/-- What an image shows. Where nothing has come it is clear. -/
def bytesOf (d : Decoded) : ByteArray :=
  let h := d.image.header
  (List.range h.height).foldl (init := .emptyWithCapacity (4 * h.width * h.height)) fun out y => (List.range h.width).foldl (init := out) fun out x =>
    putPixel h.most out ((d.shown x y).getD .transparentBlack)

/-- What the text says of a file: its static image, and the frames of its animation, whose pictures stand behind that. -/
def shown (limits : Limits) (data : ByteArray) : Said :=
  let (r, stopped) := read data
  let problems : Json := .arr (r.problems.toList.map fun one => .str (nameOf one))
  match r.static? limits with
  | none => { json := .obj [("ended", .str (if stopped = .fatal then "fatal" else if (r.beyond? limits).isSome then "limit" else nameOf stopped)), ("problems", problems)] }
  | some d =>
    let h := d.image.header
    let frames := ((r.animation? stopped limits).map fun a => (a, a.play h.width h.height)).toList
    let bytes := frames.foldl (init := bytesOf d) fun out (_, play) => play.foldl (init := out) fun out (buffer, _) => buffer.pixels.foldl (putPixel h.most) out
    { json := .obj ([("ended", .str "done"), ("width", .num h.width), ("height", .num h.height), ("bits", .num (if h.most = 65535 then 16 else 8)), ("stopped", .str (nameOf stopped)), ("whole", .bool d.isWhole),
        ("problems", .arr (r.problems.toList.map (fun one => .str (nameOf one)) ++ d.problems.map (fun one => .str (nameOf one))))] ++
        frames.flatMap fun (a, play) => [("plays", a.plays.elim .null fun n => .num n), ("frames", .arr (play.map fun (_, seconds) => .obj [("num", .num seconds.num), ("den", .num seconds.den)])),
          ("wrong", a.problem.elim .null fun one => .str (nameOf one))])
      bytes }

/-- What a page has of a file: its picture, and behind that the canvas of each frame, one after the other, with how long it is shown in milliseconds, and how often all are played, which is nothing for without end. A frame that fails is a picture without bytes. -/
def onPage (hasSum : Bool) (film? : Option Images.Browser.Film) : Said := match film? with
  | none => { json := .obj [("ended", .str "refused")] }
  | some film =>
    let still := (Bmp.shownOf false film.still).bytes
    let shown := film.frames.map fun one => (one, (one.picture?.map fun p => (Bmp.shownOf false p).bytes).getD .empty)
    let sums := fun (b : ByteArray) => if hasSum then [("md5", Json.str (sum b))] else []
    let size := Jpeg.elementOf film.size?
    { json := .obj ([("ended", .str "done"), ("width", .num film.still.width), ("height", .num film.still.height)] ++ size ++ sums still ++ if shown.isEmpty then [] else framesOf shown film.plays sums)
      bytes := shown.foldl (fun out one => out ++ one.2) still }
where
  framesOf (shown : List (Images.Browser.Shown × ByteArray)) (plays : Option Nat) (sums : ByteArray → List (String × Json)) : List (String × Json) :=
    [("plays", plays.elim .null fun n => .num n), ("frames", .arr (shown.map fun (one, bytes) => .obj ([("milliseconds", .num one.milliseconds), ("fails", .bool one.picture?.isNone)] ++ sums bytes)))]

end Png

namespace Gif

open Images.Gif

/-- What the text says of a file, and with `asksRules` which of its rules the file breaks: its frames, each with the hundredths of a second for which it stays and whether it waits for somebody. -/
def shown (limits : Limits) (asksRules : Bool) (data : ByteArray) : Said := match read data with
  | .error why => { json := .obj [("ended", .str (nameOf why))] }
  | .ok r => match r.stream.play {} limits with
    | .error why => { json := .obj [("ended", .str (nameOf why))] }
    | .ok (play, _) =>
      let bytesOf (s : Screen) : ByteArray := s.pixels.foldl (init := .emptyWithCapacity (4 * s.pixels.size)) fun out color => match color with
        | none => (((out.push 0).push 0).push 0).push 0
        | some c => (((out.push c.red.toUInt8).push c.green.toUInt8).push c.blue.toUInt8).push 255
      let frames := play.frames.toList
      let first := (frames.head?.map (·.shown)).getD play.screen
      { json := .obj ([("ended", .str "done"), ("width", .num first.width), ("height", .num first.height), ("stopped", .str (nameOf r.stopped)),
          ("plays", r.stream.repetitions.elim (.num 1) fun n => if n = 0 then .null else .num (n + 1)),
          ("frames", .arr (frames.map fun f => .obj [("num", .num f.delay), ("den", .num 100), ("waits", .bool f.waitsForUser)]))] ++
          if asksRules then [("problems", .arr (r.problems.map (.str <| nameOf ·)))] else [])
        bytes := frames.foldl (init := bytesOf first) fun out f => out ++ bytesOf f.shown }

end Gif

/-- A browser by its name. -/
def profile (name : String) : Except String Images.Browser.Profile := match name with
  | "chromium" => .ok .chromium
  | "firefox" => .ok .firefox
  | "webkit" => .ok .webkit
  | other => .error s!"no profile `{other}`"

/-- What is said of the bytes of a file, by what the request asks. -/
def sayer (request : Json) : Except String (ByteArray → Said) := do
  let limits : Limits := { side := ← request.getD "side" (Option.map some ∘ Json.nat?) none, pixels := ← request.getD "pixels" (Option.map some ∘ Json.nat?) none }
  let most ← request.getD "samples" Json.nat? 0
  let ofBitmaps := if limits = {} then Images.Bmp.usual else limits
  let asksRules ← request.getD "rules" Json.bool? false
  let hasSum := (← request.getD "to" (Option.map some ∘ Json.str?) none).isNone
  if let some name := ← request.getD "part" (Option.map some ∘ Json.str?) none then
    let _ ← Jpeg.part name .empty
    return fun data => match Jpeg.part name data with
      | .ok (some own) => { json := .obj [("ended", .str "done"), ("size", .num own.size)], bytes := own }
      | _ => { json := .obj [("ended", .str "none")] }
  match ← request.get "format" Json.str?, ← request.getD "profile" Json.str? "text" with
  | "jpeg", "text" => return fun data => Jpeg.byText data limits most !hasSum
  | "jpeg", "libjpeg" => return fun data => Jpeg.byLibjpeg data limits (!hasSum) false
  | "jpeg", "libjpeg-upright" => return fun data => Jpeg.byLibjpeg data limits (!hasSum) true
  | "jpeg", name => do let profile ← profile name; return fun data => Png.onPage hasSum (Images.Jpeg.Browser.film? profile data)
  | "bmp", "text" => return fun data => Bmp.Said.breaking (Bmp.shown hasSum ofBitmaps data) (if asksRules then ((Images.Bmp.problems data).toOption.getD []) else [])
  | "ico", "text" => return fun data => Bmp.Said.breaking (Bmp.icons hasSum ofBitmaps data) (if asksRules then ((Images.Ico.read data).toOption.map (·.problems ofBitmaps)).getD [] else [])
  | "bmp", name => return Bmp.onPage hasSum (Images.Bmp.Browser.bitmap? (← profile name))
  | "ico", name => return Bmp.onPage hasSum (Images.Bmp.Browser.icon? (← profile name) · ofBitmaps)
  | "png", "text" => return Png.shown limits
  | "png", name => do let profile ← profile name; return fun data => Png.onPage hasSum (Images.Png.Browser.film? profile data)
  | "gif", "text" => return Gif.shown limits asksRules
  | "gif", name => do let profile ← profile name; return fun data => Png.onPage hasSum (Images.Gif.Browser.film? profile data)
  | "webp", profile => return fun data => if hasSum then { json := Webp.shown data limits (profile = "browser") } else Webp.pictured data limits (profile = "browser")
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
