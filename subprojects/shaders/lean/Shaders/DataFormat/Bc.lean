import Shaders.DataFormat.Block
import Shaders.DataFormat.Gen.Mixtures

/-!
# S3TC and RGTC

BC1 to BC3 (Khronos Data Format Specification, §18), and BC4 and BC5 (§19), for blocks of 4×4 texels.
-/

namespace Shaders.DataFormat

/-- “Arithmetic operations are done per component”: a mixture of two numbers over `d`, between a least and a greatest one. -/
def Mixture.of (m : Mixture) (first second least greatest : Int) (d : Nat) : Component := match m with
  | .between a b => .over (a * first + b * second) ((a + b) * d)
  | .least => .over least 1
  | .greatest => .over greatest 1

/-- The colors of a block of BC1 (§18.1), with whether each texel has the code that stands for black. In the other formats “they are treated as though color0 > color1, regardless of the actual values of
color0 and color1” (§18.3, §18.4). -/
def colors (block : Nat) (isOpaque : Bool) (x y : Nat) : List Component × Bool :=
  let color0 := slice block 15 0
  let color1 := slice block 31 16
  let place := 2 * (4 * y + x)
  let code := slice (block >>> 32) (place + 1) place
  let mixture := ((Gen.colorMixtures.lookup (isOpaque || color1 < color0, code)).getD .least)
  let channel (high low d : Nat) : Component := mixture.of (slice color0 high low) (slice color1 high low) 0 1 d
  ([channel 15 11 31, channel 10 5 63, channel 4 0 31], mixture = .least)

/-- “BC1 with alpha”: the alpha is 0.0 where “color0 ≤ color1 and code(x, y) = 3”, and “otherwise” 1.0 (§18.2). In the format without an alpha that code is opaque black: “there is no alpha component and the image is
considered fully opaque” (§18.1). -/
def bc1 (hasAlpha : Bool) (block : Nat) : Texels := texelsOf 4 4 fun x y =>
  let (color, isBlack) := colors block false x y
  color ++ [if isBlack ∧ hasAlpha then .zero else .one]

/-- “The alpha component for a texel at position (x, y) in the block is given by” alpha(x, y) / 15 (§18.3). -/
def bc2 (block : Nat) : Texels := texelsOf 4 4 fun x y =>
  let place := 4 * (4 * y + x)
  (colors (block >>> 64) true x y).1 ++ [.over (slice block (place + 3) place) 15]

/-- A channel in 64 bits: BC4 (§19.1), and the alpha of BC3 (§18.4), “converted to alpha components by multiplying by 1/255”. With a sign (§19.2) the bytes are two's complement numbers over 127, -128 is as
-127, and they are compared as they are: “the expressions red_0 > red_1 and red_0 ≤ red_1 above are considered undefined (read: may vary by implementation) when red_0 = -127 and red_1 = -128”. -/
def channel (block : Nat) (isSigned : Bool) (x y : Nat) : Component :=
  let of (n : Nat) : Int := if isSigned then signed 8 n else n
  let red0 := of (slice block 7 0)
  let red1 := of (slice block 15 8)
  let place := 3 * (4 * y + x)
  let code := slice (block >>> 16) (place + 2) place
  let taken (isGreater : Bool) : Component := ((Gen.channelMixtures.lookup (isGreater, code)).getD .least).of
    (max (-127) red0) (max (-127) red1) (if isSigned then -1 else 0) 1 (if isSigned then 127 else 255)
  if isSigned ∧ red0 = -127 ∧ red1 = -128 then .either (taken true) (taken false) else taken (red1 < red0)

def bc3 (block : Nat) : Texels := texelsOf 4 4 fun x y => (colors (block >>> 64) true x y).1 ++ [channel block false x y]

/-- “the resulting RGBA value for the texel is (R, 0, 0, 1)” (§19.1). -/
def bc4 (isSigned : Bool) (block : Nat) : Texels := texelsOf 4 4 fun x y => [channel block isSigned x y, .zero, .zero, .one]

/-- “The second 64 bits of compressed green are decoded exactly like BC4 unsigned above except the decoded value R for this second block is considered the resulting green value G.” (§19.3) -/
def bc5 (isSigned : Bool) (block : Nat) : Texels := texelsOf 4 4 fun x y => [channel block isSigned x y, channel (block >>> 64) isSigned x y, .zero, .one]

end Shaders.DataFormat
