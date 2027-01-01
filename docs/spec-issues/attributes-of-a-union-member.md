# The extended attributes of a type in a union are lost

**Clause**: Web IDL (Review Draft of September 2026) §2.13.32 Union types, the flattened member types, step 3.1; §3.2.25 Union types.

**What the text says.** A value for a union is converted to one of its flattened member types: “If _types_ includes a numeric type, then return the result of converting _V_ to that numeric type.” The flattened member types are made of the member types of the union:

> 1. If _U_ is an annotated type, then set _U_ to be the inner type of _U_.
> 2. If _U_ is a nullable type, then set _U_ to be the inner type of _U_.
> 3. If _U_ is a union type, then add to _S_ the flattened member types of _U_.
> 4. Otherwise, _U_ is not a union type. Add _U_ to _S_.

These are the substeps of step 3.

**The problem.** With step 3.1 no type in the set has an extended attribute, so [`EnforceRange`], [`Clamp`] and [`AllowShared`] do nothing in a union. §3.3.6 [`EnforceRange`] has no exception for one, and the texts rely on it: WebGPU has `record<DOMString, (GPUSize64 or undefined)> requiredLimits`, where `GPUSize64` is `[EnforceRange] unsigned long long`. By the steps −1 would be 18446744073709551615 there, and 2<sup>64</sup> would be 0.

**A program**:

```js
const adapter = await navigator.gpu.requestAdapter();
await adapter.requestDevice({ requiredLimits: { maxTextureDimension1D: -1 } });
```

With the attribute this is a TypeError. By the steps of the text it is an OperationError, for the limit is too great, and with 2<sup>64</sup> there is a device.

**What engines do.** Chromium 159.0.8154.112 and Firefox 162.0.2, asked on Jan 1 2027 with WebGPU on SwiftShader, give a TypeError for −1, 2<sup>53</sup>, 2<sup>64</sup> and NaN, and a device for 0.5. WebKit's build for Linux has no WebGPU. WebGPU's conformance suite asks for the TypeError, too (`webgpu:api,operation,adapter,requestDevice:limit,out_of_range:*`).

**What the transcription does.** An annotated type keeps its attributes in the set unless its inner type is a nullable type or a union, which have to be taken apart (`spec-data/webidl/2026-09/corrections.txt`, `attributes-of-a-union-member`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. Every step that asks for a type of a kind looks through the annotation.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).
