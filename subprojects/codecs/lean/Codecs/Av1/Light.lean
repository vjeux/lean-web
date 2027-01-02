import Codecs.Av1.Decode
import Codecs.Av1.Metadata

/-!
# The light of a stream (AV1, §6.7.3)

What the metadata of a stream say of its light, without any of its frames decoded: whoever shows its pictures asks for it, and a container can say it, too.
-/

namespace Codecs.Av1

/-- The last light levels that some OBUs say, each with its size: the brightest pixel, and the largest mean of a frame, in candelas per square meter. None when they say none. -/
def light? (data : ByteArray) : Option (Nat × Nat) := do
  let l ← linked.toOption
  let rec go : (count : Nat) → Nat → Option (Nat × Nat) → Option (Nat × Nat)
    | 0, _, found => found
    | count + 1, i, found =>
      -- Of an OBU only its header is read, and all of it where its type is 5 (§6.2.2). One without a size has all bytes that are left (§5.3.1), as the last one of a sample can be (`av1-isobmff`, 2.4).
      let s := l.call "obu_header" [] { l.start with input := data, position := 8 * i }
      if s.signal != .on then found else
        let (size?, s) := if l.number "obu_has_size_field" s = some 1 then l.asked "leb128" [] s else (some (data.size - s.position / 8 : Nat), s)
        match size? with
        | none => found
        | some size =>
          let stop := s.position / 8 + size.toNat
          if data.size < stop then found else
            let found := if l.number "obu_type" s != some 5 then found else
              match saysNow l (l.call "metadata_obu" [] s) (8 * stop) with
              -- [av1codecconfigurationbox-semantics/requirement-14/1, 2]
              | some (.light most mean) => some (most, mean)
              | _ => found
            if data.size ≤ stop then found else go count stop found
  go data.size 0 none

end Codecs.Av1
