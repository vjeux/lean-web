/- This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at http://mozilla.org/MPL/2.0/. Here it is in
`spec-data/firefox/162.0.2/LICENSE.md`. -/
import Images.Exif.Browser.Entries
import Std.Data.HashMap

/-!
# Exif in Firefox (spec 066 FR7, FR15)
-/

namespace Images.Exif.Browser

open Raster (Orientation)

/-- What Firefox has found until now (`ParsedEXIFData`). -/
structure Found where
  way? : Option Orientation := none
  x? : Option Float32 := none
  y? : Option Float32 := none
  isCentimeter? : Option Bool := none
  width? : Option Nat := none
  height? : Option Nat := none
deriving Inhabited

/-- The same behind more entries: what comes later counts. -/
def Found.behind (own later : Found) : Found where
  way? := later.way? <|> own.way?
  x? := later.x? <|> own.x?
  y? := later.y? <|> own.y?
  isCentimeter? := later.isCentimeter? <|> own.isCentimeter?
  width? := later.width? <|> own.width?
  height? := later.height? <|> own.height?

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L240-L277
/-- A resolution (`ParseResolution`): neither side of its line is 0. `start` is where the header is in the data, and offsets have 32 bits. -/
def resolution? (t : Tiff) (start : Nat) (e : Entry) : Option Float32 := do
  guard (e.type = 5 && e.count = 1)
  let place := ((← t.number? e.place 4) + start) % 2 ^ 32
  let (above, below) := (← t.number? place 4, ← t.number? (place + 4) 4)
  guard (above ≠ 0 && below ≠ 0)
  return single above / single below

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L279-L307
/-- A width or a height (`ParseDimension`). -/
def dimension? (t : Tiff) (e : Entry) : Option Nat := do
  guard (e.count = 1)
  match e.type with | 3 => t.number? e.place 2 | 4 => t.number? e.place 4 | _ => none

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L163-L238
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L309-L380
/-- What the entries of a directory say one after the other (`ParseIFD`): something, or where another directory is, to which a pointer of any type leads. The first one that is wrong ends it. -/
def steps (t : Tiff) (start offset : Nat) : List (Found ⊕ Nat) :=
  let step? (i : Nat) : Option (Found ⊕ Nat) := do
    let place := offset + 2 + 12 * i
    let e : Entry := { tag := ← t.number? place 2, type := ← t.number? (place + 2) 2, count := ← t.number? (place + 4) 4, place := place + 8 }
    let short? : Option Nat := if e.type = 3 && e.count = 1 then t.number? e.place 2 else none
    match e.tag with
    | 0x112 => return .inl { way? := ← short? >>= orientation? }
    | 0x128 => return .inl { isCentimeter? := ← match ← short? with | 2 => some false | 3 => some true | _ => none }
    | 0x11a => return .inl { x? := ← resolution? t start e }
    | 0x11b => return .inl { y? := ← resolution? t start e }
    | 0xa002 => return .inl { width? := ← dimension? t e }
    | 0xa003 => return .inl { height? := ← dimension? t e }
    | 0x8769 => return .inr (((← t.number? e.place 4) + start) % 2 ^ 32)
    | _ => return .inl {}
  ((List.range (min ((t.number? offset 2).getD 0) (t.data.size / 12 + 1))).map step?).takeWhile (·.isSome) |>.filterMap id

/-- How many directories Firefox goes through behind each other at most (`kMaxEXIFDepth`). -/
def deepest : Nat := 17

/-- How many entries are looked at here. A file has a few dozen. -/
def most : Nat := 2 ^ 18

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L156-L238
/-- What the directory at an offset says with all those that it leads to. Firefox goes through one as often as something points to it, which takes it long where one points to itself four times (`jpeg/directory-that-points-to-itself`).
What it says depends only on how deep it lies, so that each is gone through once for each depth here. -/
def directories (t : Tiff) (start offset : Nat) : Found :=
  let (known, _) := deepest.fold (init := (({} : Std.HashMap Nat (List (Found ⊕ Nat))), [offset], most)) fun _ _ (known, next, left) =>
    let (known, next, left) := next.foldl (init := (known, [], left)) fun (known, next, left) offset =>
      if known.contains offset || left = 0 then (known, next, left) else
        let own := steps t start offset
        (known.insert offset own, own.foldl (fun next one => match one with | .inr offset => offset :: next | .inl _ => next) next, left - own.length)
    (known, next, left)
  let says := deepest.fold (init := ({} : Std.HashMap Nat Found)) fun _ _ below =>
    known.map fun _ own => own.foldl (init := {}) fun found one => found.behind (match one with | .inl said => said | .inr offset => below.getD offset {})
  says.getD offset {}

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L56-L154
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L382-L396
/-- What some data say in Firefox, whose header is at `start` (`ParseEXIF`). A size counts when it is the nearest one to that by the resolution, for an inch or a centimeter. An element has the size of the picture that stands the right way up, divided by
the resolution, so that one for the width goes with the height of a picture that is turned by a quarter. -/
def firefox? (data : ByteArray) (start : Nat) (width height : Nat) : Option Said := do
  guard (data.size ≤ 64 * 1024)
  let (own, offset) ← header? (data.extract start data.size)
  guard (offset ≤ 64 * 1024)
  -- Offsets count in all of the data.
  let found := directories { own with data } start (offset + start)
  let way := found.way?.getD {}
  let size? : Option (Nat × Nat) := do
    let perPixel (v : Float32) (isCentimeter : Bool) : Float32 := v / if isCentimeter then 1 / 2.54 else 72
    let isCentimeter ← found.isCentimeter?
    let (x, y) := (perPixel (← found.x?) isCentimeter, perPixel (← found.y?) isCentimeter)
    -- `Resolution::ApplyTo`. What has no place in 32 bits becomes -2^31 there.
    let scaled (n : Nat) (by_ : Float32) : Int := if by_ == 1 then n else let v := (single n / by_).round; if v < 2147483648 then v.toUInt64.toNat else -2147483648
    let signed (n : Nat) : Int := if n < 2 ^ 31 then n else n - 2 ^ 32
    -- A page is told -2^31 as 2^31.
    guard (signed (← found.width?) = scaled width x && signed (← found.height?) = scaled height y)
    let (w, h) := way.size width height
    let size := ((scaled w x).natAbs, (scaled h y).natAbs)
    if size = (w, h) then none else some size
  return { way, size? }

end Images.Exif.Browser
