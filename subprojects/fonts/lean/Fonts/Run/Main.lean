import Fonts.Run.Extended
import Fonts.Run.Fitted
import Fonts.Run.Glyphs
import Fonts.Run.Incremental
import Fonts.Run.Packed
import Fonts.Run.Said
import Fonts.Run.Shaping
import Fonts.Run.Structures
import Fonts.Run.Tables

/-!
# The program of the suites

`lean-web-fonts` answers each request of the suites of `subprojects/fonts/crates/fonts-check` (spec 064 FR9): a line of
JSON for a line of JSON.
-/

namespace Fonts.Run

open Protocol

def answer (request : Json) : Except String (IO Json) := do
  let pair (j : Json) : Except String (String × String) := match j with
    | .arr [.str page, .str caption] => .ok (page, caption)
    | _ => .error "a structure is a page and a caption"
  if let some one := request.field? "structure" then
    let (page, caption) ← pair one
    return pure (rowsOf page caption)
  if let some one := request.field? "values" then
    let (page, caption) ← pair one
    return pure (valuesOf page caption)
  if let some (.arr all) := request.field? "structures" then
    return pure (unknown (structures.map fun s => (s.page, s.caption)) (← all.mapM pair))
  if let some (.arr all) := request.field? "allValues" then
    return pure (unknown (values.map fun s => (s.page, s.caption)) (← all.mapM pair))
  if let some (.arr starts) := request.field? "walk" then
    let some bytes := (request.field? "bytes").bind Json.hex? | throw "bytes to walk over, in hexadecimal digits"
    return pure (← walkFrom structures (.ofFile bytes) starts)
  let ofFont (tag : String) (answer : Font → String → (most : Nat) → Except String Json) : Except String (IO Json) := do
    let some (.str path) := request.field? "of" | throw "a table is one of a file"
    let most := ((request.field? "most").bind Json.nat?).getD mostParts
    return do
      let font := Font.ofFile (← IO.FS.readBinFile path) (((request.field? "index").bind Json.nat?).getD 0)
      match font.mapError words >>= (answer · tag most) with
      | .ok answer => return answer
      | .error why => throw (.userError why)
  if let some (.str tag) := request.field? "whole" then return ← ofFont tag wholeTable
  if let some (.str tag) := request.field? "table" then return ← ofFont tag tableLines
  if (request.field? "shape").isSome || (request.field? "described").isSome then
    let file : IO ByteArray ← match (request.field? "font").bind Json.hex?, request.field? "of" with
      | some file, _ => pure (pure file)
      | none, some (.str path) => pure (IO.FS.readBinFile path)
      | _, _ => throw "a text has a font"
    return do
      match Font.ofFile (← file) (((request.field? "index").bind Json.nat?).getD 0) with
      | .error fault => return .obj [("fault", .str (words fault))]
      | .ok font => match (if (request.field? "shape").isSome then shape else described) font request with
        | .ok answer => return answer
        | .error why => throw (.userError why)
  let asks (name : String) : Bool := (request.field? name).isSome
  if asks "set" then
    let own? := (request.field? "font").bind Json.hex?
    let path? := match request.field? "of" with
      | some (.str path) => some path
      | _ => none
    if own?.isNone && path?.isNone then throw "the request is about a font"
    return do
      let data ← match own?, path? with
        | some data, _ => pure data
        | none, path? => IO.FS.readBinFile (path?.getD "")
      match bareOf (.ofFile data) request with
      | .ok answer => return answer
      | .error why => throw (.userError why)
  let client : Incremental.Client := match request.field? "client" with
    | some (.str "chromium") => Incremental.chromium
    | _ => {}
  if let some made := request.field? "incremental" then return pure (← incrementalOf made client)
  if asks "extended" then
    let some (.str path) := request.field? "of" | throw "the request is about a file"
    return do extendedOf path (← IO.FS.readBinFile path) client request
  if asks "unpacked" || asks "packed" then
    let own? := (request.field? "file").bind Json.hex?
    let path? := match request.field? "of" with
      | some (.str path) => some path
      | _ => none
    if own?.isNone && path?.isNone then throw "the request is about a file"
    return do
      let file ← match own?, path? with
        | some file, _ => pure file
        | none, path? => IO.FS.readBinFile (path?.getD "")
      match packedOf file request with
      | .ok answer => return answer
      | .error why => throw (.userError why)
  if ["rules", "metrics", "said", "characters", "merged", "glyphs", "fit"].any asks then
    let some (.str path) := request.field? "of" | throw "the request is about a font"
    return do
      let other? : Option Font ← match request.field? "like" with
        | some (.str path) => (fun data => (Font.ofFile data).toOption) <$> IO.FS.readBinFile path
        | _ => pure none
      let (data, index) := (← IO.FS.readBinFile path, ((request.field? "index").bind Json.nat?).getD 0)
      match Font.ofFile data index with
      | .error fault => return .obj [("fault", .str (words fault))]
      | .ok font =>
        let answer := if asks "rules" then .ok (rulesOf data index font) else if asks "metrics" then metrics font other? request else if asks "said" then said data font request
          else if asks "characters" then charactersOf font request else if asks "merged" then mergedOf font request else if asks "fit" then fittedOf font request
          else glyphsOf font request
        match answer with
        | .ok answer => return answer
        | .error why => throw (.userError why)
  throw "nothing that is asked"

end Fonts.Run

def main : IO UInt32 := Protocol.serve Fonts.Run.answer
