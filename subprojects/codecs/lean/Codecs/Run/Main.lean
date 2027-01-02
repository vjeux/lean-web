import Codecs.Run.Headers
import Codecs.Run.Noted
import Codecs.Run.Opus
import Codecs.Run.Streams
import Codecs.Run.Texts

/-!
# The program of the suites

`lean-web-codecs` answers the suites of `subprojects/codecs/crates/codecs-tests`: a line of JSON for a line of JSON.
-/

namespace Codecs.Run

open Protocol

def answer (request : Json) : Except String (IO Json) := do
  if let some (.str name) := request.field? "text" then return pure (← ofText name request)
  if let some (.str path) := request.field? "of" then
    let answer : ByteArray → Except String Json ← match request.field? "held" with
      | some (.str name) => pure fun own => ofHeld name request own
      | _ => ofFile <$> request.get "codec" Json.str?
    return do
      match answer (← IO.FS.readBinFile path) with
      | .ok answer => return answer
      | .error why => throw (.userError why)
  if let some (.str name) := request.field? "codec" then return pure (← ofCodec name request)
  if let some (.str name) := request.field? "noted" then return pure (← ofNoted name request)
  if let some (.str name) := request.field? "headers" then return pure (← ofHeaders name request)
  if let some (.str name) := request.field? "pictures" then return pure (← ofPictures name request)
  if let some (.str name) := request.field? "held" then return pure (← ofHeld name request)
  if let some (.str name) := request.field? "color" then return pure (← ofColor name request)
  if let some (.str what) := request.field? "opus" then return pure (← ofOpus what request)
  throw "neither a text nor a codec"

end Codecs.Run

def main : IO UInt32 := Protocol.serve Codecs.Run.answer
