# Two pointers to one variable, of which only one is used

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §11.4.1.2 Aliasing.

**What the text says.** “At each call site of a function, it is a shader-creation error if any of the following occur: Two arguments of pointer type have the same root identifier and either corresponding parameter is in the written parameter set.”

**The problem.** The rule asks for one parameter that is written, and says nothing of the other one. So a call is an error also where the function never looks at the other. That is more than what the rule is for, by the sentence before it: “Execution of a WGSL function must not potentially access memory through aliased root identifiers, where one access is a write and the other is a read or a write.” Each of the next three rules, for a pointer and a variable of the module, asks for both: “the corresponding pointer parameter is in the set of written pointer parameters, and the module-scope variable is in the read set for the called function.”

**A module**:

```wgsl
fn put(to: ptr<function, i32>, unused: ptr<function, i32>) {
  *to = 1;
}
fn call() {
  var x = 0;
  put(&x, &x);
}
```

**What the transcription does.** What the rule says: a shader-creation error at the call (`Shaders.Wgsl.accessesOf`). `Shaders.Test.Wgsl.Check.suites_are_told_from_the_text` has the module, and one where nothing is written, which is taken.

**What others do.** Chromium 159.0.8154.112 takes the module: it asks whether one of the two is written and the other one is read or written. Firefox 162.0.2 takes it too, and never looks for aliases, so it takes the text's own invalid examples (`getCompilationInfo()` with WebGPU on SwiftShader, Dec 30 2026). WebKit's build for Linux has no WebGPU, and was not run.

**In the conformance suite.** At commit 0042084b of gpuweb/cts, `src/webgpu/shader/validation/functions/alias_analysis.spec.ts` says: “If either of the accesses is a "no access" then expect pass.” (`shouldPass`, line 43). 228 of its modules have two arguments with the same root of which one is written and the other is not used, and all are expected to be valid.

**Known elsewhere.** Not searched yet.
