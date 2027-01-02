import Protocol.Json
import Raster.Color.Icc.Check

/-!
# What the program says of an ICC profile (spec 065 FR14)

`{"icc": "<path>"}`, or `{"icc": {"bytes": "<hexadecimal digits>"}}`, asks for a profile, and gets `"read"`, its `"header"`, its `"tags"` with their types and sizes, and the rules that it breaks in `"problems"`. With `"hashed": true` there are the
bytes whose MD5 sum has to be the `"number"` in its header, as hexadecimal digits.

This program has no MD5, which is in another library: `"md5": [{"bytes": "<hexadecimal digits>", "sum": "<hexadecimal digits>"}, …]` has the sums of some bytes, and with it the number of the profile is held to the one for its own.

An abstract profile has no device: its colors are X, Y and Z, and become others. `"named"` has the colors with names, each with its `"place"` in X, Y and Z and the numbers of the `"device"`.

With `"colors": [[8, 179, 128], …]` and `"most": 255`, the number that stands for 1, it gets their X, Y and Z under D50 as `"colors"`, in billionths, or with `"to": "<path>"` what the device of another profile has for them, and with
`"from": true` the colors are X, Y and Z and become numbers of the device. `"intent"` is the number of a rendering intent, 0 without it. A color that has no value is `null`.
-/

namespace Raster.Run

open Protocol (Json)
open Raster.Icc
open Raster.Real (Interval)

/-- The middle of an interval in billionths. -/
def billionths (x : Interval) : Json := .num ((((x.low + x.high).toRat * (10 ^ 9 / 2) + 1 / 2 : Rat)).floor)

/-- A name with what stands behind it: `missing "A2B0"` of `Raster.Icc.Profile.Problem.missing "A2B0"`. -/
private def nameOf {α : Type} [Repr α] (a : α) : String := " ".intercalate ((((repr a).pretty 1000).splitOn " ").map fun word => (word.splitOn ".").getLastD word)

private def headerOf (h : Header) : Json := .obj [
  ("version", .num h.version), ("class", .str (characters h.class_)), ("space", .str (characters h.space)), ("connection", .str (characters h.connection)), ("size", .num h.size),
  ("preferred", .num h.preferred), ("created", .arr (h.created.map fun (n : Nat) => .num n)), ("platform", .num h.platform), ("flags", .num h.flags), ("manufacturer", .num h.manufacturer), ("model", .num h.model),
  ("attributes", .num h.attributes), ("intent", .num h.intent), ("creator", .num h.creator)]

private def numbersOf (color : Light) : List Interval := [color.1, color.2.1, color.2.2]

/-- What is said of a profile, and of colors by it. -/
def profileAnswer (data : ByteArray) (other? : Option ByteArray) (request : Json) : Except String Json := do
  let some own := Profile.read? data | return .obj [("read", .bool false)]
  let most ← request.getD "most" Json.nat? 255
  let some intent := Intent.ofNumber? (← request.getD "intent" Json.nat? 0) | .error "there are four intents"
  let some colors := (← request.getD "colors" Json.arr? []).mapM fun color => color.arr?.bind (·.mapM Json.nat?) | .error "a color has whole numbers"
  let isBack ← request.getD "from" Json.bool? false
  let isHashed ← request.getD "hashed" Json.bool? false
  let sums ← (← request.getD "md5" Json.arr? []).mapM fun one => do return (← one.get "bytes" Json.hex?, ← one.get "sum" Json.hex?)
  let sumOf (data : ByteArray) : ByteArray := ((sums.find? (·.1 = data)).map (·.2)).getD .empty
  let digits := 60
  let one (color : List Nat) : Option (List Interval) := do
    -- [ICC.1:2022: 6.5/2]
    let color : List Rat := color.map fun (n : Nat) => (n : Rat) / most
    match other? with
    | some other => convert? own (← Profile.read? other) intent color digits
    | none =>
      if own.isOf "link" then own.linked? color digits
      else if isBack then
        let [x, y, z] := color.map (Real.ofRat digits) | none
        own.device? digits intent (x, y, z)
      else if own.isOf "abst" then
        let [x, y, z] := color.map (Real.ofRat digits) | none
        numbersOf <$> own.changed? digits (x, y, z)
      else numbersOf <$> own.connected? digits intent (color.map (Real.ofRat digits))
  let tags := own.tags.map fun tag => Json.obj [("name", .str (characters tag.signature)), ("type", .str (characters (own.typeOf tag))), ("offset", .num tag.offset), ("size", .num tag.size)]
  let named := (own.named?.getD []).map fun color => Json.obj [("name", .str color.name), ("place", .arr (((own.placeOf? color digits).map numbersOf).getD [] |>.map billionths)),
    ("device", .arr (color.device.map fun q => billionths (Real.ofRat digits q)))]
  return .obj <| [
    ("read", .bool true), ("header", headerOf own.header), ("tags", .arr tags), ("problems", .arr ((own.problems (if sums.isEmpty then none else some sumOf)).map fun one => .str (nameOf one))),
    ("colors", .arr (colors.map fun color => (one color).elim .null fun all => .arr (all.map billionths)))] ++
    own.number?.elim [] (fun number => [("number", .ofHex number)]) ++ (if isHashed then [("hashed", .ofHex own.hashed)] else []) ++ own.codePoints?.elim [] (fun (a, b, c, d) => [("cicp", .arr ([a, b, c, d].map fun (n : Nat) => .num n))]) ++
    own.measuredWhite?.elim [] (fun (x, y, z) => [("white", .arr ([x, y, z].map fun q => billionths (Real.ofRat digits q)))]) ++ if named.isEmpty then [] else [("named", .arr named)]

end Raster.Run
