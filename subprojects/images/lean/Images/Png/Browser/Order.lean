/- Ported from Skia, and under its license, which is in `spec-data/skia/m159/LICENSE.md`. -/
import Images.Png.Browser.Rows

/-!
# With which frame each one of an animation begins, in Chromium (spec 066 FR12, FR15)

Skia says it for every format in the same way (`SkCodec.cpp`), here with the controls of PNG's frames.
-/

namespace Images.Png.Browser

open Images.Gen.Png

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkCodec.cpp#L958-L1080
/-- `SkFrameHolder::setAlphaAndRequiredFrame`: the frame whose canvas each one begins with, none for an empty one. `hasAlpha` is whether the file can have transparent pixels. -/
def requiredFrames (h : Header) (hasAlpha : Bool) (all : Array fcTL) : Array (Option Nat) := Id.run do
  -- For Skia nothing lies in anything.
  let inside (a b : fcTL) : Bool := a.width ≠ 0 && a.height ≠ 0 && isInsideOf a b
  let mut out : Array (Option Nat) := #[]
  for i in [0:all.size] do
    let c := all[i]?.getD default
    let isOver := hasAlpha && c.blend_op = 1
    -- The last one before it that stays.
    let before := (List.range i).reverse.find? fun k => (all[k]?.getD default).dispose_op ≠ 2
    let need : Option Nat := do
      if !isOver && isFull h c then none
      let k ← before
      let p := all[k]?.getD default
      if p.dispose_op = 1 && (isFull h p || (out[k]?.join).isNone) then none
      if isOver then return k
      -- Those that this one covers don't matter.
      (List.range i).foldlM (init := k) fun k _ => if inside (all[k]?.getD default) c then out[k]?.join else some k
    out := out.push need
  return out

end Images.Png.Browser
