# The truth value of a subnormal number

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §17.1.2.2 bool, beside §15.7.2 Differences from IEEE-754.

**What the text says.** §17.1.2.2, of `bool(e)`: “Otherwise this is a boolean coercion. The result is false if e is a zero value (or -0.0 for floating point types) and true otherwise.” §15.7.2 says where a subnormal number may become a zero: “Any inputs or outputs of operations listed in § 15.7.4 Floating Point Accuracy may be flushed to zero”, and the same for intermediate values of three kinds of functions about bits. “Other operations are required to preserve subnormal numbers.”

**The problem.** The table of §15.7.4 has no conversion, so by the words `bool()` of a subnormal number is true. A processor that takes such numbers for 0 in every comparison gives false, and the text allows the same comparison written out: `e != 0` is in the table.

**A shader**:

```wgsl
@group(0) @binding(0) var<storage, read_write> a: array<f32, 2>;
@compute @workgroup_size(1) fn main() { a[1] = select(0.0, 1.0, bool(a[0])); }
```

With 10⁻⁴⁰ in `a[0]` the text allows only 1 in `a[1]`.

**What the transcription does.** It gives true, and allows false too where the shader runs (`Shaders.Wgsl.convertScalar`). In a const-expression only true is there. `Shaders.Test.Wgsl.Numeric.subnormal_numbers_can_be_false` has both.

**What others do.** Chromium 159.0.8154.112 and Firefox 162.0.2 write 0, for 10⁻⁴⁰, −10⁻⁴⁰ and 2⁻¹⁴⁹, and 1 for 2⁻¹²⁶, the least number that is not subnormal. As constants the same three numbers are true in both (a compute shader with WebGPU on SwiftShader, Dec 31 2026). WebKit's build for Linux has no WebGPU, and was not run.

**In the conformance suite.** gpuweb/cts at commit 0042084b takes both answers for a subnormal number, of `f32` and of `f16`: `src/webgpu/shader/execution/expression/unary/bool_conversion.cache.ts`.

**Known elsewhere.** A search by keyword of the issues of gpuweb/gpuweb found nothing (Dec 31 2026).
