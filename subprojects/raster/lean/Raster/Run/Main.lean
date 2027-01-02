import Protocol.Batch
import Raster.Blink.Canvas
import Raster.Blink.Playback
import Raster.Run.Icc
import Raster.Run.Signals
import Raster.Run.Skcms

/-!
# The program that draws

It answers what `crates/raster-tests` asks (spec 065 FR7): calls on a canvas of some size, which draw in black on nothing. It gives
the alpha of each pixel in hexadecimal digits, as a browser's canvas has it, and what the calls threw. Numbers are the bits of
binary64 numbers, for JSON has only integers here. A request with `"icc"` is about a profile (`Raster.Run.Icc`), one with `"skcms"` about what
skcms makes of it (`Raster.Run.Skcms`), and one with `"color"` about light and the samples for it (`Raster.Run.Signals`).
-/

namespace Raster.Run

open Protocol (Json)
open Skia (Gap)

/-- A call, such as `["L", x, y]`: its name, its words and its numbers. -/
structure Call where
  name : String
  words : List String := []
  numbers : List Float := []

def readCall (j : Json) : Except String Call := do
  let some (name :: arguments) := j.arr? | .error "a call is a list"
  let some name := name.str? | .error "a call has a name"
  let words := arguments.filterMap Json.str?
  let numbers := arguments.filterMap fun j => j.nat?.map fun n => .ofBits n.toUInt64
  if words.length + numbers.length == arguments.length then return { name, words, numbers } else .error "numbers are integers"

/-! ## Images

An SVG image has a switch for antialiasing, which a canvas has not. Its path has the steps of Skia. -/

/-- A path of Skia after a step. -/
def draw (b : Skia.PathBuilder) (step : Call) : Except String Skia.PathBuilder :=
  match step.name, step.numbers.map narrow with
  | "M", [x, y] => return b.moveTo ⟨x, y⟩
  | "L", [x, y] => return b.lineTo ⟨x, y⟩
  | "Q", [x₁, y₁, x, y] => return b.quadTo ⟨x₁, y₁⟩ ⟨x, y⟩
  | "C", [x₁, y₁, x₂, y₂, x, y] => return b.cubicTo ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x, y⟩
  | "Z", [] => return b.close
  | name, _ => .error s!"no step `{name}` with these numbers"

def readRule (name : String) : Except String FillRule :=
  match name with
  | "nonzero" => .ok .nonzero
  | "evenodd" => .ok .evenodd
  | name => .error s!"no rule `{name}`"

/-- A list of numbers that may be missing. -/
def numbers (j : Json) (name : String) : Except String (List Float) := do
  let some numbers := (← j.getD name Json.arr? []).mapM Json.nat? | .error "numbers are integers"
  return numbers.map fun n => .ofBits n.toUInt64

/-- The alpha of the pixels of an image: a path or a rectangle that is filled or stroked, moved by a matrix. All lengths are in
1024ths of a pixel, so that a scale comes last. -/
def image (image : Json) (width height : Nat) (calls : List Call) (setup : Skia.Setup) :
    Except String (Except Gap ByteArray) := do
  let rule ← readRule (← image.get "rule" Json.str?)
  let fine (x : Float) : Float32 := narrow (x / 1024)
  let matrix : Skia.Matrix ← match ← numbers image "matrix" with
    | [] => pure (.scale (1 / 1024) (1 / 1024))
    | [a, b, c, d, e, f] => pure { sx := fine a, ky := fine b, kx := fine c, sy := fine d, tx := fine e, ty := fine f }
    | _ => .error "a matrix has six numbers"
  let style : Skia.Style ← match (← numbers image "stroke").map narrow with
    | [] => pure .fill
    | width :: miterLimit :: offset :: dashes => do
      let cap ← match ← image.get "cap" Json.str? with
        | "butt" => pure .butt | "round" => pure .round | "square" => pure .square | _ => .error "no such cap"
      let join ← match ← image.get "join" Json.str? with
        | "miter" => pure .miter | "round" => pure .round | "bevel" => pure .bevel | _ => .error "no such join"
      let dashes := if dashes.length % 2 == 0 then dashes else dashes ++ dashes
      pure (.stroke { width, cap, join, miterLimit } (Skia.Dashes.of dashes offset))
    | _ => .error "a stroke has a width, a miter limit and an offset"
  let flags : Blink.Flags := { style, isAntialiased := !(← image.get "aliased" Json.bool?) }
  let drawn (coats : Except Gap (Array Skia.Coat)) : Except Gap ByteArray := coats.map (Skia.alphas width height)
  match calls with
  | [{ name := "rect", numbers := [x, y, w, h], .. }] =>
    let r := (Blink.Rect.of (narrow x) (narrow y) (narrow w) (narrow h)).toSkia
    -- a rectangle without a width or a height is not drawn
    if !(r.left < r.right && r.top < r.bottom) then return .ok (Skia.alphas width height #[])
    else return drawn (flags.drawRect r width height matrix setup)
  | _ =>
    let path := (← calls.foldlM draw {}).path rule
    return drawn (if Blink.isLeftOut path style then .ok #[] else flags.drawPath path width height matrix setup)

/-! ## Canvases -/

/-- Points by their coordinates, one after the other. -/
def points : List Float32 → List Skia.FPoint
  | x :: y :: rest => ⟨x, y⟩ :: points rest
  | _ => []

/-- A number of a script as a boolean. -/
def isTrue (x : Float32) : Bool := !(x == 0 || x.isNaN)

/-- What a call does to a canvas's path, if it is one that makes the path. -/
def build (name : String) (numbers : List Float32) : Option (Blink.CanvasPath → Blink.Outcome) :=
  match name, numbers with
  | "beginPath", [] => some fun c => (c.clear, none)
  | "M", [x, y] => some fun c => (c.moveTo ⟨x, y⟩, none)
  | "L", [x, y] => some fun c => (c.lineTo ⟨x, y⟩, none)
  | "Q", [x₁, y₁, x, y] => some fun c => (c.quadraticCurveTo ⟨x₁, y₁⟩ ⟨x, y⟩, none)
  | "C", [x₁, y₁, x₂, y₂, x, y] => some fun c => (c.bezierCurveTo ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x, y⟩, none)
  | "Z", [] => some fun c => (c.closePath, none)
  | "arc", [x, y, r, start, stop, back] => some fun c => c.arc ⟨x, y⟩ r start stop (isTrue back)
  | "ellipse", [x, y, rx, ry, turn, start, stop, back] => some fun c => c.ellipse ⟨x, y⟩ rx ry turn start stop (isTrue back)
  | "arcTo", [x₁, y₁, x₂, y₂, r] => some fun c => c.arcTo ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ r
  | "rect", [x, y, w, h] => some fun c => (c.rect x y w h, none)
  | "roundRect", x :: y :: w :: h :: radii => some fun c => c.roundRect x y w h (points radii)
  | _, _ => none

/-- A canvas after a call that changes its state or draws. -/
def act (c : Blink.Canvas) (call : Call) : Except String (Except Gap Blink.Canvas) :=
  match call.name, call.words, call.numbers with
  | "fill", [], [] => .ok c.fill
  | "fill", [rule], [] => (readRule rule).map (c.fill ·)
  | "stroke", [], [] => .ok c.stroke
  | "fillRect", [], [x, y, w, h] => .ok (c.fillRect x y w h)
  | "strokeRect", [], [x, y, w, h] => .ok (c.strokeRect x y w h)
  | "clearRect", [], [x, y, w, h] => .ok (c.clearRect x y w h)
  | "scale", [], [x, y] => .ok (.ok (c.scale x y))
  | "rotate", [], [angle] => .ok (.ok (c.rotate angle))
  | "translate", [], [x, y] => .ok (.ok (c.translate x y))
  | "transform", [], [m₁, m₂, m₃, m₄, x, y] => .ok (.ok (c.transform m₁ m₂ m₃ m₄ x y))
  | "setTransform", [], [m₁, m₂, m₃, m₄, x, y] => .ok (.ok (c.setTransform m₁ m₂ m₃ m₄ x y))
  | "resetTransform", [], [] => .ok (.ok c.resetTransform)
  | "save", [], [] => .ok (.ok c.save)
  | "restore", [], [] => .ok (.ok c.restore)
  | "lineWidth", [], [x] => .ok (.ok (c.setLineWidth x))
  | "miterLimit", [], [x] => .ok (.ok (c.setMiterLimit x))
  | "lineCap", [name], [] => .ok (.ok (c.setLineCap name))
  | "lineJoin", [name], [] => .ok (.ok (c.setLineJoin name))
  | "setLineDash", [], lengths => .ok (.ok (c.setLineDash lengths))
  | "lineDashOffset", [], [x] => .ok (.ok (c.setLineDashOffset x))
  -- a script that asks for the pixels, which draws what was recorded
  | "getImageData", [], [] => .ok (.ok c.flush)
  | name, _, _ => .error s!"no call `{name}` with these arguments"

/-- The exception of a call. -/
def thrown : Blink.Refusal → String
  | .radius _ => "IndexSizeError"
  | .corner _ | .corners _ => "RangeError"

/-- The alpha of the pixels of a canvas after calls, and what they threw. -/
def canvas (width height : Nat) (calls : List Call) (setup : Skia.Setup) :
    Except String (Except Gap (ByteArray × List String)) := do
  let start : Blink.Canvas := { width, height, setup }
  let last ← calls.foldlM (init := Except.ok (start, [])) fun state call => match state with
    | .error gap => return .error gap
    | .ok (c, errors) =>
      match if call.words.isEmpty then build call.name (call.numbers.map Blink.number) else none with
      | some change =>
        -- the canvas lets go of the path, which would be copied otherwise
        let { path, .. } := c
        let (path, error) := change path
        return .ok ({ { c with path := {} } with path }, errors ++ (error.map thrown).toList)
      | none => do return (← act c call).map (·, errors)
  return last.map fun (c, errors) => (c.alphas, errors)

/-- The bytes that a request names: those of a file by its path, or those that it has itself, `{"bytes": "<hexadecimal digits>"}`. -/
def bytesOf (own : Json) : Except String (IO ByteArray) := match own.str? with
  | some path => return IO.FS.readBinFile path
  | none => do let own ← own.get "bytes" Json.hex?; return pure own

/-- What is said of a profile, with that of a second device where the request names one. -/
def ofProfile (own : IO ByteArray) (other? : Option (IO ByteArray)) (request : Json) : IO Json := do
  match profileAnswer (← own) (← other?.mapM id) request with
  | .ok json => return json
  | .error why => return .obj [("error", .str why)]

/-- What is drawn, and what the calls threw. -/
def answer (request : Json) : Except String (IO Json) := do
  if let some own := request.field? "icc" then return ofProfile (← bytesOf own) (← (request.field? "to").mapM bytesOf) request
  if (request.field? "color").isSome then return pure (← signalsAnswer request)
  if let some path := (request.field? "skcms").bind Json.str? then
    let isRust ← request.getD "rust" Json.bool? false
    return do return skcmsAnswer (← IO.FS.readBinFile path) isRust
  let width ← request.get "width" Json.nat?
  let height ← request.get "height" Json.nat?
  let calls ← (← request.get "path" Json.arr?).mapM readCall
  let how ← match ← request.getD "acos" Json.str? "nearest" with
    | "fdlibm" => pure .fdlibm | "fused" => pure .fused | "nearest" => pure .nearest | _ => .error "no such arccosine"
  let setup : Skia.Setup := { acos := (Libm.acos · how) }
  let drawn : Except Gap (ByteArray × List String) ← match ← request.getD "image" (some ∘ some) none with
    | some how => (image how width height calls setup).map fun drawn => drawn.map (·, [])
    | none => canvas width height calls setup
  return match drawn with
    | .ok (alphas, errors) => pure (.obj [("coverage", .ofHex alphas), ("thrown", .arr (errors.map .str))])
    | .error .tooManySteps => pure (Protocol.limit "steps")
    | .error .tooLongAnOutline => pure (Protocol.limit "outline of a stroke")

end Raster.Run

def main : IO UInt32 := Protocol.serve Raster.Run.answer
