# The ABI string "cdecl" on targets other than x86_32

**Clause**: the Rust Reference 1.101.0, items.extern.abi.cdecl.

**What the text says.** `unsafe extern "cdecl"` is “only available on x86_32 targets”, as `"stdcall"`, `"fastcall"` and `"thiscall"` are.

**What `rustc` 1.101.0 does.** For x86_64 it refuses the other three, and takes this one.

| Program | Answer |
|---|---|
| `extern "cdecl" fn f() {}`, `extern "cdecl-unwind" fn f() {}`, `fn f(x: extern "cdecl" fn()) {}`, `unsafe extern "cdecl" { fn f(); }` | taken |
| `extern "stdcall" fn f() {}`, `extern "fastcall" fn f() {}`, `extern "thiscall" fn f() {}`, `extern "aapcs" fn f() {}` | E0570: “not a supported ABI for the current target” |
| `extern "sysv64" fn f() {}`, `extern "win64" fn f() {}`, `extern "efiapi" fn f() {}` | taken |
| `extern "D" fn f() {}` | E0703: “invalid ABI” |

**What the transcription does.** The same (`abiStrings` in `Rust/Syntax/Check.lean`). On x86_64 it is the ABI of `"C"`.

**Known elsewhere.** Not searched yet.
