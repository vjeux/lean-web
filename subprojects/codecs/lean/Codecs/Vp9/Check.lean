import Codecs.Gen.Vp9.Checked
import Codecs.Vp9.Levels

/-!
# What a stream of VP9 has to keep to

The text asks more of a stream than a decoder looks after. Here a stream is decoded by the same program with everything that is asked in its places (`checks.txt`), and what does not hold is given
by its paragraph. Beside that are its frames as the levels see them (Annex A).
-/

namespace Codecs.Vp9

open Notation

/-- The program with what the text asks of streams, its names resolved. -/
def checkedLinked : Except String Linked := checked.link.map (·.lenient)

/-- What a stream is and does wrong. -/
structure Report where
  /-- What the text asks and what does not hold, by its section and paragraphs, each once. -/
  problems : List String := []
  /-- Where the program of the text does not go on, for another reason than that. -/
  ended : End Error := .done
  frames : List Levels.Decoded := []
deriving Inhabited

def Report.with (r : Report) (place : String) : Report := if r.problems.contains place then r else { r with problems := r.problems ++ [place] }

/-- One frame of so many bytes. Where a question of the text fails, note it and go through the frame again without that question, so that everything that is wrong is found and not only the first. -/
def again (l : Linked) (size : Nat) (before : Notation.State) (r : Report) : (count : Nat) → Notation.State × Report
  | 0 => (one l size before, r)
  | count + 1 =>
    let after := one l size before
    match after.signal, after.why with
    | .stopped, .refused place _ =>
      let quiet : Linked := { l with bodies := l.bodies.map fun b => { b with run := b.run.without (· == place) } }
      again quiet size before (r.with place) count
    | _, _ => (after, r)

/-- The frame that was decoded last. One that only shows a frame again is none. -/
def lastFrame (l : Linked) (size : Nat) (s : Notation.State) : Option Levels.Decoded :=
  let number (x : String) : Nat := ((l.number x s).getD 0).toNat
  if number "show_existing_frame" = 1 then none else some {
    width := number "FrameWidth", height := number "FrameHeight", bytes := size, isShown := number "show_frame" = 1, columns := 1 <<< number "tile_cols_log2"
    subX := number "subsampling_x", subY := number "subsampling_y", bitDepth := number "BitDepth", isKey := number "frame_type" = 0
    places := (List.range 8).filter (fun i => number "refresh_frame_flags" >>> i % 2 = 1) ++
      if number "FrameIsIntra" = 1 then [] else (List.range 3).map fun (i : Nat) => ((l.array "ref_frame_idx" s).number i).toNat }

/-- Decode the chunks of a stream, and say what it does not keep to. A decoder does not need this: it shows what it can (`decode`). -/
def check (chunks : List ByteArray) : Report := match checkedLinked with
  | .error why => { ended := .unsupported why }
  | .ok l =>
    let (_, r) := chunks.foldl (init := (l.start, ({} : Report))) fun (s, r) data =>
      if r.ended != .done then (s, r) else
        let s := { s with signal := .on, why := .none, input := data, position := 0, shown := #[] }
        (sizes l data s).foldl (init := (s, r)) fun (s, r) size =>
          if r.ended != .done then (s, r) else
            let (after, r) := again l size s r 64
            if after.signal = .on then (after, { r with frames := r.frames ++ (lastFrame l size after).toList }) else
              (after, { r with ended := match after.why with
                | .input => .needsInput
                | .nothing f _ => .error (.undefined f)
                | .refused f _ => .error (.refused f)
                | .limit name => .limit name
                | .unsupported what => .unsupported what
                | .none => .done })
    r

end Codecs.Vp9
