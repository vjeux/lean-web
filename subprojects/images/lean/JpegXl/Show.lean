import JpegXl.Gain

/-!
# What is seen of a file (ISO/IEC 18181-1, F.2, L.4 and annex M)

Each frame with the inks drawn on it, its main transparency beside it, the right way up, and with how long it stays.
-/

namespace JpegXl

/-- A frame as it is shown. -/
structure Seen where
  /-- Red, green and blue, or ink where the colors of the image are those. -/
  colors : Array Plane
  /-- The first channel of transparency, and whether the colors are multiplied by it already (L.4). -/
  alpha? : Option Plane := none
  isAssociated : Bool := false
  /-- How long it stays, in seconds. A page of a document has no time. -/
  seconds? : Option Rat := none
  /-- Hours, minutes, seconds and frames, where the image has time codes. -/
  code? : Option (Nat × Nat × Nat × Nat) := none
deriving Inhabited

/-- What is seen of an image that keeps to a level. -/
def Decoded.seen (own : Decoded) (level : Level) : Array Seen :=
  let alpha := own.image.alpha?
  let hasCodes := own.image.animation?.any (·.hasTimes)
  let turn := own.image.turn
  (own.frames.zip (own.times level)).map fun (one, seconds?) => {
    colors := ((own.image.inked one.planes).extract 0 3).map (·.turned turn)
    alpha? := alpha.map fun i => (one.planes.getD (3 + i) default).turned turn
    isAssociated := alpha.any fun i => (own.image.extra.getD i default).kind matches .alpha true
    seconds?, code? := if hasCodes then some one.code else none }

/-- What is seen of a file, and whether it keeps to the level that it promises, by which the shortest time of a frame goes. Nothing is, where a channel says that nobody who doesn't know it can show the image (Table D.9). -/
def File.seen (own : File) (limits : Limits := {}) : Except Stop (Array Seen × Bool) := do
  let (image, keeps) ← own.decoded limits
  if image.image.isUnclear then throw .unclear
  return (image.seen ((Level.of? own.level).getD .five), keeps)

end JpegXl
