import Images.Exif.Structure

/-!
# The entries of Exif as browsers go through them (spec 066 FR7, FR15)

`Images.Exif.Structure` reads one as its standard has it, where each entry stands once and in its own directory. No text says what becomes of data that are not so, and each browser has its own way, which stands in
`Images.Exif.Browser.Chromium`, `.Firefox` and `.Webkit` after its source. What they do otherwise than the text says has its rows in `docs/disagreements.md`.
-/

namespace Images.Exif.Browser

/-- An entry as it stands there, with the number of its type, and where its value is or the offset of it. -/
structure Entry where
  tag : Nat
  type : Nat
  count : Nat
  place : Nat

/-- The entries of a directory that are all there. -/
def entries (t : Tiff) (offset : Nat) : List Entry :=
  (List.range ((t.number? offset 2).getD 0)).filterMap fun i => do
    let start := offset + 2 + 12 * i
    let _ ← t.number? (start + 8) 4
    return { tag := ← t.number? start 2, type := ← t.number? (start + 2) 2, count := ← t.number? (start + 4) 4, place := start + 8 }

/-- A whole number as binary32. -/
def single (n : Nat) : Float32 := n.toUInt32.toFloat32

end Images.Exif.Browser
