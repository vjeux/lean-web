import Compression.Zstd.Fse
import Compression.Zstd.Rules

/-!
# Descriptions of tables that are longer than their block (spec 062 FR13)

RFC 8878 says nothing of them. The reference decoder looks less closely there, so what it does is in no text but its own (spec 006 FR13): this is what
`FSE_readNCount_body` in `lib/common/entropy_common.c` of its version 1.6.0 does.

It reads a description from four bytes at a time, and at the end of the block these are the last four. A position beyond them becomes one in them again, and
bits that are not there are zeros.

The file, at the commit that the pinned Chromium has:
<https://github.com/facebook/zstd/blob/10da6ba6de05e29169261fa4b68eb99239f770dd/lib/common/entropy_common.c>.
-/

namespace Compression.Zstd

/-- The number in `n` bits from a position on, with zeros behind the last byte. -/
def numberAt (block : ByteArray) (pos n : Nat) : Nat :=
  let count := min ((pos % 8 + n + 7) / 8) (block.size - pos / 8)
  (bytesFrom block (pos / 8) count >>> (pos % 8)) &&& (1 <<< n - 1)

/-- Where a position goes when the bits are loaded again: 32 bits back from behind the end. -/
def wrapped (block : ByteArray) (pos : Nat) : Nat := if 8 * block.size ≤ pos then pos - 32 else pos

/-- The repeat flags from a position on: how many symbols they pass over, and the position behind them. The bits are loaded again behind the last flag, and
behind each twelve that go on: `twelve` counts those. -/
def repeatFlags (block : ByteArray) : (fuel pos twelve : Nat) → Nat × Nat
  | 0, pos, _ => (0, pos)
  | fuel + 1, pos, twelve =>
    let flag := numberAt block pos 2
    if flag < 3 then (flag, wrapped block (pos + 2))
    else
      let (more, pos) := if twelve = 11 then repeatFlags block fuel (wrapped block (pos + 2)) 0 else repeatFlags block fuel (pos + 2) (twelve + 1)
      (3 + more, pos)

/-- The probabilities, as `readPoints` has them, when `left` points are to be given out, and the position behind them. -/
def wrappedPoints (block : ByteArray) (symbols : Nat) : (fuel left pos : Nat) → (found : Array Int) → Option (Array Int × Nat)
  | 0, _, _, _ => none
  | fuel + 1, left, pos, found =>
    let bits := (left + 1).log2 + 1
    let small := 1 <<< bits - 1 - (left + 1)
    let low := numberAt block pos (bits - 1)
    let (value, pos) := if low < small then (low, pos + bits - 1) else
      let all := numberAt block pos bits
      (if all < 1 <<< (bits - 1) then all else all - small, pos + bits)
    let left := left - if value = 0 then 1 else value - 1
    let found := found.push ((value : Int) - 1)
    if left = 0 then if pos ≤ 8 * block.size then some (found, pos) else none
    else
      let (zeros, pos) := if value = 1 then repeatFlags block (symbols + 1) (wrapped block pos) 0 else (0, wrapped block pos)
      let found := found ++ Array.replicate zeros 0
      if symbols ≤ found.size then none else wrappedPoints block symbols fuel left pos found

/-- The description of a table that needs more bits than its block has from the byte `start` on, with the byte behind it. Of a block with fewer than eight bytes
there, eight are read with zeros at the end. -/
def wrappedDistribution (mostLog symbols fewest : Nat) (block : ByteArray) (start : Nat) : Option (Distribution × Nat) := do
  let rest := block.extract start block.size
  let padded := if rest.size < 8 then rest ++ ⟨Array.replicate (8 - rest.size) 0⟩ else rest
  let log := numberAt padded 0 Gen.Zstd.low4bits.count + Gen.Zstd.leastLog
  guard (log ≤ mostLog)
  let (points, pos) ← wrappedPoints padded symbols (symbols + 1) (1 <<< log) Gen.Zstd.low4bits.count #[]
  let used := (pos + 7) / 8
  guard (used ≤ rest.size ∧ fewest ≤ (points.filter (· ≠ 0)).size)
  return ({ log, points }, start + used)

/-- The description of a table from the byte `start` of a block on, and the byte behind it, by the text or, where the block ends before it does and the rules have
that, as the reference decoder reads it. -/
def describedTable (rules : Rules) (mostLog symbols : Nat) (block : ByteArray) (start : Nat) : Except Error (Distribution × Nat) :=
  match readDistribution mostLog symbols rules.symbols block (8 * start) with
  | .ok distribution pos => .ok (distribution, pos / 8)
  | .error e => .error e
  | .needsInput => match if rules.wrapsTables then wrappedDistribution mostLog symbols rules.symbols block start else none with
    | some found => .ok found
    | none => .error .tableEnd

end Compression.Zstd
