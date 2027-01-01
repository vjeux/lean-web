import NodeHost.Base64
import Web.InfraRun

/-!
# simdutf's base64 beside the Infra Standard's

Infra's own algorithm runs on the machine (`Web.InfraRun`), and `decode` has to take the same texts and give the same bytes: all texts of up to four characters, where each is one of a kind that the steps
tell apart, and some longer ones.
-/

namespace NodeHost.Base64Test

open NodeHost.Base64 (decode Wrong)
open Ecma

/-- A letter, the last character of the alphabet, the pad, whitespace, and one that is in no alphabet but that of URLs. -/
def kinds : List Nat := [0x51, 0x2F, 0x3D, 0x20, 0x2D]

/-- All texts of so many characters. -/
def texts : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (texts n).flatMap fun rest => kinds.map (· :: rest)

/-- What forgiving-base64 decode of Infra §8 gives: the bytes, or nothing for failure. -/
def ofInfra (units : List Nat) : Option (List Nat) := match Web.InfraTest.gives n%"ForgivingBase64Decode" [.s (.ofUnits units)] with
  | .bs bytes => some bytes
  | _ => none

def ours (units : List Nat) : Option (List Nat) := match decode false units with
  | .ok bytes => some (bytes.map (·.toNat))
  | .error _ => none

/-- Longer ones: whole groups and what is left over behind them, with pads that are right, too many and in the wrong place. -/
def longer : List String := ["QUJD", "QUJDRA==", "QUJDRA=", "QUJDRA", "QUJDREU=", "QUJDREU", "QUJDR", "QU=JD", "QUJD====", " Q U J D ", "QUJD\n\tRA = =", "+/+/", "QUJDRAA=QQ=="]

-- spec 021 FR25 (Infra §8): both refuse the same texts, and give the same bytes for the others. At least one of each is there.
#guard
  let all := (List.range 5).flatMap texts ++ longer.map fun s => s.toList.map (·.toNat)
  all.length == 794 && all.all (fun units => ours units == ofInfra units) && all.any (fun units => (ours units).isSome) && all.any fun units => (ours units).isNone

/-- What a text is: its bytes, or why it is none. -/
def read (isUrl : Bool) (units : List Nat) : List UInt8 ⊕ Wrong := match decode isUrl units with
  | .ok bytes => .inl bytes
  | .error why => .inr why

-- The alphabet of URLs has `-` and `_`, and neither `+` nor `/` (RFC 4648, 5). Why a text is none: the place of its first wrong character comes before what is left over.
#guard read true [0x2D, 0x5F, 0x2D, 0x5F] = .inl [0xFB, 0xFF, 0xBF]
#guard read true [0x51, 0x2F, 0x51] = .inr (.character 1)
#guard read false [0x51, 0x2D, 0x51, 0x51, 0x51] = .inr (.character 1)
#guard read false [0x51, 0x55, 0x4A, 0x44, 0x51] = .inr (.remainder 3)

end NodeHost.Base64Test
