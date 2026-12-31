# A name of a `for` loop's header, declared again in its body

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §9.4.4 For Statement, beside §5 Declaration and Scope.

**What the text says.** §5: “Two declarations in the same WGSL source program must not simultaneously: introduce the same identifier name, and have the same end-of-scope.” §9.4.4 says of the header: “The scope of a declaration in the initializer extends to the end of the loop body.” And of the body: “The identifier of a declaration in the body is in scope from the start of the next statement until the end of the body.”

**The problem.** Both scopes end at the end of the body, so by the words a name of the header can't be declared again right in the body. The desugaring beside them says otherwise: it puts the body into a `loop` of its own inside of the block that has the initializer, and there the scope of the initializer's declaration ends one brace behind that of the body's.

**A module**:

```wgsl
fn f() {
  for (var i = 0; i < 2; i++) {
    let i = 5;
  }
}
```

**What the transcription does.** It takes the module, with every profile: the body has a scope of its own (`Shaders.Wgsl.checkStmt`). Two declarations of one name in the body stay an error, and so does one with the name of a parameter of the function in the function's body. `Shaders.Test.Wgsl.Check.names_are_declared_once_in_a_scope` has all three.

**What others do.** Chromium 159.0.8154.112 and Firefox 162.0.2 take the module, refuse two declarations of one name in the body, and refuse the name of a parameter (`getCompilationInfo()` with WebGPU on SwiftShader, Dec 31 2026). WebKit's build for Linux has no WebGPU, and was not run.

**In the conformance suite.** gpuweb/cts at commit 0042084b runs such a loop and expects what a scope of its own gives: `for_loop` in `src/webgpu/shader/execution/shadow.spec.ts`.

**Known elsewhere.** [#3502](https://github.com/gpuweb/gpuweb/issues/3502) asks for the same of a parameter and the body of its function. There the answer is that it is meant to be an error, and only the sentence about its scope is to become clearer (open on Dec 31 2026). Of loops a search by keyword found nothing.
