import Protocol.Json
import Raster.Signals

/-!
# What the program says of light and samples (spec 065 FR5)

`{"color": "h273", "depths": [<luma>, <chroma>], "full": <whether all values of the samples are used>, "primaries": 9, "transfer": 16, "matrix": 14, "light": [<red>, <green>, <blue>]}`, with the light in parts of 1,000 of full light, gets the
samples of luma and chroma for it by the formulas of ITU-T H.273. With `"samples"` in the place of `"light"` it gets the light that three samples stand for, in parts of 10,000.
-/

namespace Raster.Run

open Protocol (Json)
open Raster.Real (Interval)

private def three? : Json → Option (Int × Int × Int)
  | .arr [.num a, .num b, .num c] => some (a, b, c)
  | _ => none

def signalsAnswer (request : Json) : Except String Json := do
  if (← request.get "color" Json.str?) ≠ "h273" then return .obj [("unsupported", .str "a text on colors")]
  let [luma, chroma] ← request.get "depths" fun own => own.arr?.bind (·.mapM Json.nat?) | .error "there are two depths"
  let meaning : Signals.Meaning := {
    lumaDepth := luma, chromaDepth := chroma, isFull := ← request.get "full" Json.bool?
    primaries := ← request.get "primaries" Json.nat?, transfer := ← request.get "transfer" Json.nat?, matrix := ← request.get "matrix" Json.nat? }
  let said (name : String) (own : Option (List Int)) : Json := own.elim (.obj [("error", .str "no meaning")]) fun own => .obj [(name, .arr (own.map .num))]
  if let some light := request.field? "light" then
    let some (r, g, b) := three? light | .error "light has three numbers"
    return said "samples" ((meaning.samples? ((r : Rat) / 1000, (g : Rat) / 1000, (b : Rat) / 1000)).map fun (y, cb, cr) => [y, cb, cr])
  let (y, cb, cr) ← request.get "samples" three?
  let part (x : Interval) : Int := roundAway (x.middle.toRat * 10000)
  return said "light" ((meaning.color? y cb cr).map fun (r, g, b) => [part r, part g, part b])

end Raster.Run
