/- Ported from libpng 1.6.59 and 1.6.40, and under their license, which is in `spec-data/libpng/1.6.59/LICENSE.md` and `spec-data/libpng/1.6.40/LICENSE.md`. -/
import Compression.Decoders.Inflate

/-!
# What libpng has of the image data of a PNG file, in Firefox and WebKit (spec 066 FR9, FR15)

`png_process_IDAT_data` gives zlib room for one row of an image at a time, as long as some input is left. So a row whose call finds an error is lost with what is behind it, also when all of its bytes are right: a sum that is wrong
takes the last row along. And what zlib still has to give when the input is used up is lost, too.
-/

namespace Images.Png.Browser.Libpng

open Compression Compression.Decoders

/-- A stream of zlib's, with the distance of the last copy, 0 for anything else. -/
abbrev State := Zlib.State × Nat

/-- How far back a copy can go when a call begins that has `given` bytes of output before it. -/
def reach (before : Nat) (s : Zlib.State) : Nat := min before (Decoders.zlib.format.window s)

/-- zlib's format for a call with so much output before it, whose window (`whave`) is as large as the stream says, or with room for every copy. -/
def format (hasWindow : Bool) (before : Nat) : Inflates State Zlib.Error where
  format := {
    start := (Decoders.zlib.format.start, 0)
    next := fun (s, _) out data pos => match Decoders.zlib.format.next s out data pos with
      | .ok (.more (.copy length distance) s') pos' =>
        if hasWindow && reach before s + (out.size - before) < distance then .error (.deflate .distanceTooFar) else .ok (.more (.copy length distance) (s', distance)) pos'
      | .ok (.more p s') pos' => .ok (.more p (s', 0)) pos'
      | .ok (.last p) pos' => .ok (.last p) pos'
      | .needsInput => .needsInput
      | .error e => .error e
    settle := fun (s, distance) => (Decoders.zlib.format.settle s, distance)
    budget := fun left (s, _) => Decoders.zlib.format.budget left s }
  body? := fun (s, _) => Decoders.zlib.body? s
  isTooFar := Decoders.zlib.isTooFar
  message := Decoders.zlib.message

/-- What there is of the rows of an image: the bytes, of how many of them the rows are given out, and whether zlib is through (`PNG_FLAG_ZSTREAM_ENDED`): its stream has ended or is wrong, or has more than the rows. -/
structure Rowed where
  data : ByteArray
  given : Nat
  isEnded : Bool

/-- Behind the last row: whether the rest of the input comes to an end, or to more output. -/
def endsIn : Decoders.Stream State → (chunks : List ByteArray) → Bool
  | z, chunks =>
    let ends (z : Decoders.Stream State) : Bool × Decoders.Stream State :=
      if z.left = 0 then (false, z) else
        let { stream := z, written, says } := (format false z.given).inflate z false 1
        (!written.isEmpty || (match says with | .error _ | .streamEnd => true | _ => false), z)
    (chunks.foldl (init := ends z) fun (isEnded, z) chunk => if isEnded then (true, z) else ends (z.feed chunk)).1

/-- The rows that come out of some chunks, and how many bytes they have: `rows` are those of each pass, and how many bytes each has with that of its filter. `left` is how much of the next one isn't there. -/
def rowsFrom (hasWindow : Bool) : (fuel : Nat) → Decoders.Stream State → (chunks : List ByteArray) → (rows : List (Nat × Nat)) → (left done : Nat) → Rowed
  | 0, z, _, _, _, done => ⟨z.out, done, false⟩
  | fuel + 1, z, chunks, rows, left, done =>
    match rows with
    | [] => ⟨z.out, done, endsIn z chunks⟩
    | (0, _) :: rows => rowsFrom hasWindow fuel z chunks rows ((rows.head?.map (·.2)).getD 0) done
    | (n + 1, size) :: rows =>
      if z.left = 0 then match chunks with
        | [] => ⟨z.out, done, false⟩
        | chunk :: chunks => rowsFrom hasWindow fuel (z.feed chunk) chunks ((n + 1, size) :: rows) left done
      -- What is left of a copy that the last call has begun is as far back as it was.
      else if hasWindow && z.given < z.out.size && reach z.given z.state.1 < z.state.2 then ⟨z.out, done, true⟩
      else
        let { stream := z, written, says } := (format hasWindow z.given).inflate z false left
        let isFull := written.size = left
        match says with
        | .error _ => ⟨z.out, done, true⟩
        | .streamEnd => ⟨z.out, if isFull then done + size else done, true⟩
        | .ok | .bufError => if isFull then rowsFrom hasWindow fuel z chunks ((n, size) :: rows) size (done + size) else rowsFrom hasWindow fuel z chunks ((n + 1, size) :: rows) (left - written.size) done

/-- The filtered rows of an image. -/
def rows (hasWindow : Bool) (chunks : List ByteArray) (rows : List (Nat × Nat)) : Rowed :=
  let fuel := rows.foldl (fun n one => n + one.1 + 1) (2 * chunks.length + 1)
  rowsFrom hasWindow fuel { state := (Decoders.zlib.format.start, 0) } chunks rows ((rows.head?.map (·.2)).getD 0) 0

end Images.Png.Browser.Libpng
