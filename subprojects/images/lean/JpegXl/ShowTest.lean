import JpegXl.GainTest
import JpegXl.Show

/-!
# Tests of what is seen of a file (ISO/IEC 18181-1, F.2, L.4 and annex M)
-/

namespace JpegXl.ShowTest

open GainTest (file frame box)

/-- A codestream as the only one of a file. -/
def seen (stream : ByteArray) (before : ByteArray := .empty) : Option (Array Seen × Bool) := (File.read (signature ++ fileType ++ before ++ box "jxlc" stream) >>= File.seen).toOption

def near (p : Plane) (v : Float) : Bool := p.samples.size = 64 && p.samples.foldl (init := true) fun ok w => ok && (w - v).abs < 1e-12

/-- spec 066 FR16: half solid red ink on a gray of 128, where its channel says 128 too, is mixed with it by L.4, and an image without transparency has none. -/
def inks_are_drawn : Bool :=
  let ink := file 1 1 [(0, 1)] (channels := [(1, 2), (0, 1), (2, 2), (0, 4), (0, 1), (0, 2), (0, 2), (0, 2), (0x3C00, 16), (0, 16), (0, 16), (0x3800, 16)]) ++ frame (extra := 1)
  let v : Float := 128 / 255
  match seen ink with
  | some (#[one], true) => one.colors.size = 3 && near (one.colors.getD 0 default) (v / 2 + (1 - v / 2) * v) && near (one.colors.getD 1 default) ((1 - v / 2) * v) &&
      near (one.colors.getD 2 default) ((1 - v / 2) * v) && one.alpha?.isNone
  | _ => false

#guard inks_are_drawn

/-- spec 066 FR16: of two channels of transparency the first is the main one, and it says whether the colors are multiplied by it. -/
def the_first_transparency_counts : Bool :=
  let alpha (isAssociated : Nat) : List (Nat × Nat) := [(0, 1), (0, 2), (0, 1), (0, 2), (0, 2), (0, 2), (isAssociated, 1)]
  let of (a b : Nat) : ByteArray := file 1 1 [(0, 1)] (channels := [(2, 2), (0, 4)] ++ alpha a ++ alpha b) ++ frame (extra := 2)
  let is (s : ByteArray) : Option Bool := match seen s with | some (#[one], _) => if one.alpha?.any (near · (128 / 255)) then some one.isAssociated else none | _ => none
  is (of 1 0) == some true && is (of 0 1) == some false

#guard the_first_transparency_counts

/-- spec 066 FR16: a frame stays as many ticks as it says, by how long a tick is, but not shorter than its level has it; a page has no time, and a time code has four numbers (F.2). -/
def frames_have_their_times : Bool :=
  -- 1,000 ticks are a second, and frames say time codes.
  let stream := file 1 1 [(1, 1), (0, 3), (0, 1), (0, 1), (1, 1), (1, 2), (0, 2), (0, 2), (1, 1)] ++ frame (time? := some (50, 0x01020304)) (isLast := false) ++
    frame (time? := some (1, 0x01020305)) (isLast := false) ++ frame (time? := some (2 ^ 32 - 1, 0))
  let times (before : ByteArray) : Option (Array (Option Rat × Option (Nat × Nat × Nat × Nat))) := (seen stream before).map fun own => own.1.map fun one => (one.seconds?, one.code?)
  times .empty == some #[(some (1 / 20), some (1, 2, 3, 4)), (some (1 / 120), some (1, 2, 3, 5)), (none, some (0, 0, 0, 0))] &&
    (times (box "jxll" ⟨#[10]⟩)).map (·.map (·.1)) == some #[some (1 / 20), some (1 / 1000), none]

#guard frames_have_their_times

end JpegXl.ShowTest
