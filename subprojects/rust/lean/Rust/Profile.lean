/-!
# What the target and the compiler fix (spec 073 FR17)

One profile: `rustc` 1.101.0 for `x86_64-unknown-linux-gnu`, compiled without optimizations. Each value was seen in that compiler, and nothing else in the library names a target.
-/

namespace Rust

/-- A configuration option: "either names or key-value pairs" (cfg.option-spec). -/
abbrev Option' := String × Option String

structure Profile where
  /-- The options that are set: "determined statically during the compilation of the crate" (cfg.options.intro), as `rustc --print cfg` shows them. -/
  options : List Option'
  /-- Those that only the library's own source asks for, by features such as `cfg_target_thread_local` and `cfg_ub_checks`. -/
  libraryOptions : List Option'
  /-- What the library's build script sets for the target. -/
  environment : List (String × String)
  deriving Repr

def linux : Profile where
  options :=
    [("debug_assertions", none), ("panic", some "unwind"), ("target_abi", some ""), ("target_arch", some "x86_64"), ("target_endian", some "little"), ("target_env", some "gnu"),
     ("target_family", some "unix"), ("target_feature", some "fxsr"), ("target_feature", some "sse"), ("target_feature", some "sse2"), ("target_has_atomic", some "16"),
     ("target_has_atomic", some "32"), ("target_has_atomic", some "64"), ("target_has_atomic", some "8"), ("target_has_atomic", some "ptr"),
     ("target_has_atomic_primitive_alignment", some "16"), ("target_has_atomic_primitive_alignment", some "32"), ("target_has_atomic_primitive_alignment", some "64"),
     ("target_has_atomic_primitive_alignment", some "8"), ("target_has_atomic_primitive_alignment", some "ptr"), ("target_os", some "linux"), ("target_pointer_width", some "64"),
     ("target_vendor", some "unknown"), ("unix", none)]
  libraryOptions :=
    [("fmt_debug", some "full"), ("overflow_checks", none), ("relocation_model", some "pic"), ("target_feature", some "x87"), ("target_has_atomic", none), ("target_has_atomic_load_store", none),
     ("target_has_atomic_load_store", some "16"), ("target_has_atomic_load_store", some "32"), ("target_has_atomic_load_store", some "64"), ("target_has_atomic_load_store", some "8"),
     ("target_has_atomic_load_store", some "ptr"), ("target_has_reliable_f128", none), ("target_has_reliable_f128_math", none), ("target_has_reliable_f16", none),
     ("target_has_reliable_f16_math", none), ("target_has_threads", none), ("target_object_format", some "elf"), ("target_thread_local", none), ("ub_checks", none)]
  environment := [("STD_ENV_ARCH", "x86_64")]

end Rust
