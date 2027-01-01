/- Written by `rust-texts gen`, and edited by nobody. -/

/-!
# What the texts of Rust leave open (spec 073 FR3, FR4, FR5)

Every sentence of the Reference and of the FLS that leaves something open, by how it does that and what it is about. Where both texts say the same, both stand under one name.
What a compiler has to refuse is no part of this: that leaves nothing open, and a program that breaks such a rule never runs.
-/

namespace Rust

/-- What the texts call undefined behavior. A run that comes to one of these has no value and goes no further. The Reference says that its list "is not
exhaustive; it may grow or shrink" (undefined.soundness), so a run that comes to none has none of these, and nothing more is said of it. -/
inductive Undefined where
  /-- "Data races." (undefined.race)
      "It is undefined behavior if two or more threads engage in a data race." (concurrency.fls_isypweqewe78) -/
  | race
  /-- "Accessing (loading from or storing to) a place that is dangling or based on a misaligned pointer." (undefined.pointer-access)
      "It is undefined behavior to dereference a raw pointer that is either dangling or unaligned." (expressions.fls_9wgldua1u8yt) -/
  | danglingAccess
  /-- "Accessing (loading from or storing to) a place that is dangling or based on a misaligned pointer." (undefined.pointer-access)
      "Note that a place based on a misaligned pointer only leads to undefined behavior when it is loaded from or stored to." (undefined.misaligned.load-store)
      "It is undefined behavior to dereference a raw pointer that is either dangling or unaligned." (expressions.fls_9wgldua1u8yt) -/
  | misalignedAccess
  /-- "Performing an offsetting place projection that violates the requirements of in-bounds pointer arithmetic." (undefined.place-projection) -/
  | placeProjection
  /-- "Breaking the pointer aliasing rules." (undefined.alias)
      "`&T` must point to memory that is not mutated while they are live (except for data inside an `UnsafeCell<U>`)." (undefined.alias)
      "`&mut T` must point to memory that is not read or written by any pointer not derived from the reference and that no other reference points to while they are live (with no exceptions)." (undefined.alias)
      "In those situations, using a borrow operator would cause undefined behavior by creating an invalid reference, but a raw pointer may still be constructed." (expr.borrow.raw.invalid-ref)
      "Dereferencing such a pointer may be undefined behavior if aliasing rules are not followed." (expr.as.int-as-pointer)
      "As with all other types, it is undefined behavior to have multiple `&mut UnsafeCell<T>` aliases." (interior-mut.mut-unsafe-cell)
      "It is undefined behavior to access a value through aliasing mutable references from unsafe context." (ownership-and-deconstruction.fls_eT1hnLOx6vxk) -/
  | alias
  /-- "Mutating immutable bytes." (undefined.immutable)
      "Once Rust code runs, mutating an immutable static (from inside or outside Rust) is UB, except if the mutation happens to bytes inside of an `UnsafeCell`." (items.extern.static.read-only)
      "It is undefined behavior to mutate an immutable static whose type is not subject to interior mutability." (values.fls_b5wsmii7vz3v) -/
  | immutable
  /-- "Invoking undefined behavior via compiler intrinsics." (undefined.intrinsic) -/
  | intrinsic
  /-- "Executing code compiled with platform features that the current platform does not support (see `target_feature`), except if the platform explicitly documents this to be safe." (undefined.target-feature)
      "It is undefined behavior to call a function that is compiled with a feature that is not supported on the current platform the code is running on, except if the platform explicitly documents this to be safe." (attributes.codegen.target_feature.target-ub)
      "Executing code with unsupported features is undefined behavior on this platform." (attributes.codegen.target_feature.x86)
      "It is undefined behavior to execute a program compiled with target architecture features that are not supported." (attributes.fls_xx51fjkbgg5g) -/
  | targetFeature
  /-- "Calling a function with the wrong call ABI, or unwinding past a stack frame that does not allow unwinding (e.g. by calling a `"C-unwind"` function imported or transmuted as a `"C"` function or function pointer)." (undefined.call)
      "It is undefined behavior to call a function with an ABI other than the ABI the function was defined with." (expressions.fls_5yeq4oah58dl) -/
  | callAbi
  /-- "Calling a function with the wrong call ABI, or unwinding past a stack frame that does not allow unwinding (e.g. by calling a `"C-unwind"` function imported or transmuted as a `"C"` function or function pointer)." (undefined.call)
      "panic runtime | ABI | `panic`-unwind | Native unwind (unforced) `panic=unwind` | unwinding | unwind | unwind `panic=unwind` | non-unwinding | abort (see notes below) | undefined behavior `panic=abort` | unwinding | `panic` aborts without unwinding | abort `panic=abort` | non-unwinding | `panic` aborts without unwinding | undefined behavior" (items.fn.extern.unwind.behavior)
      "Otherwise, unwinding can cause undefined behavior." (link.unwinding.prohibited)
      "Unwinding with the wrong ABI is undefined behavior:" (panic.unwind.ffi.undefined)
      "Causing an unwind into Rust code from a foreign function that was called via a function declaration or pointer declared with a non-unwinding ABI, such as `"C"`, `"system"`, etc. (For example, this case occurs when such a function written in C++ throws an exception that is uncaught and propagates to Rust.)" (panic.unwind.ffi.undefined)
      "Calling a Rust `extern` function that unwinds (with `extern "C-unwind"` or another ABI that permits unwinding) from code that does not support unwinding, such as code compiled with GCC or Clang using `-fno-exceptions`" (panic.unwind.ffi.undefined)
      "It is undefined behavior when a foreign exception crosses a foreign function interface boundary with an ABI that does not end in `-unwind`." (ffi.fls_M4LqHf8hbPA8) -/
  | unwindPastFrame
  /-- "Violating assumptions of the Rust runtime." (undefined.runtime)
      "The runtime assumes that a Rust stack frame is not deallocated without executing destructors for local variables owned by the stack frame." (undefined.runtime) -/
  | runtime
  /-- "`&`/`&mut` on a place requires the alignment of the field type (or else the program would be "producing an invalid value"), which generally is a less restrictive requirement than being based on an aligned pointer." (undefined.misaligned.reference)
      "A reference or `Box<T>` must be aligned and non-null, it cannot be dangling, and it must point to a valid value (in case of dynamically sized types, using the actual dynamic type of the pointee as determined by the metadata)." (undefined.validity.reference-box)
      "In those situations, using a borrow operator would cause undefined behavior by creating an invalid reference, but a raw pointer may still be constructed." (expr.borrow.raw.invalid-ref)
      "Note: References to unaligned fields are not allowed because it is undefined behavior." (layout.repr.alignment.enum)
      "Because it is undefined behavior to create references to unaligned fields in a structure, closures will only capture the prefix of the capture path that runs up to, but not including, the first field access into a structure that uses the `packed` representation." (type.closure.capture.precision.unaligned) -/
  | misalignedReference
  /-- "A `bool` value must be `false` (`0`) or `true` (`1`)." (undefined.validity.bool)
      "For example, reading the value `3` from a field of the boolean type is undefined behavior." (items.union.fields.validity)
      "It is undefined behavior for an object with the boolean type to have any other bit pattern." (type.bool.repr)
      "It is a validity invariant for a value of type `bool` to have a bit pattern of `0x00` and `0x01`." (types-and-traits.fls_2sd39mj05mb9) -/
  | invalidBool
  /-- "A `fn` pointer value must be non-null." (undefined.validity.fn-pointer)
      "It is a validity invariant for a value of a function pointer type to be not `null`." (types-and-traits.fls_52thmi9hnoks) -/
  | invalidFnPointer
  /-- "A `char` value must not be a surrogate (i.e., must not be in the range `0xD800..=0xDFFF`) and must be equal to or less than `char::MAX`." (undefined.validity.char)
      "It is immediate undefined behavior to create a `char` that falls outside this range." (type.char.value)
      "It is a validity invariant for a value of type `char` to be inside the 0x000 - 0xD7FF or the 0xE000 - 0x10FFFF inclusive ranges of Unicode." (types-and-traits.fls_juysxea25owj) -/
  | invalidChar
  /-- "A `!` value must never exist." (undefined.validity.never)
      "It is validity invariant to not have a value of the never type." (types-and-traits.fls_22e8quna7ed5) -/
  | invalidNever
  /-- "An integer (`i*`/`u*`), floating point value (`f*`), or raw pointer must be initialized, i.e., must not be obtained from uninitialized memory." (undefined.validity.scalar)
      "A `str` value is treated like `[u8]`, i.e. it must be initialized." (undefined.validity.str)
      "Slice (`[T]`) and `str` metadata must be a valid `usize`." (undefined.validity.wide)
      "Note: Uninitialized memory is also implicitly invalid for any type that has a restricted set of valid values." (undefined.validity.undef)
      "It is undefined behavior to create a value from uninitialized memory unless the type of the value is a union type." (values.fls_6lg0oaaopc26) -/
  | uninitialized
  /-- "An `enum` must have a valid discriminant, and all fields of the variant indicated by that discriminant must be valid at their respective type." (undefined.validity.enum)
      "In contrast, Rust’s field-less enums can only legally hold the discriminant values, everything else is undefined behavior." (layout.repr.c.enum.size-align)
      "It is a validity invariant for a value of an enum type to have a discriminant specified by the enum type." (types-and-traits.fls_f046du2fkgr6) -/
  | invalidDiscriminant
  /-- "A reference or `Box<T>` must be aligned and non-null, it cannot be dangling, and it must point to a valid value (in case of dynamically sized types, using the actual dynamic type of the pointee as determined by the metadata)." (undefined.validity.reference-box)
      "It is validity invariant for a value of a reference type to be not `null`." (values.fls_ezh8aq6fmdvz) -/
  | nullReference
  /-- "A reference or `Box<T>` must be aligned and non-null, it cannot be dangling, and it must point to a valid value (in case of dynamically sized types, using the actual dynamic type of the pointee as determined by the metadata)." (undefined.validity.reference-box) -/
  | danglingReference
  /-- "`dyn Trait` metadata must be a pointer to a compiler-generated vtable for `Trait`." (undefined.validity.wide) -/
  | invalidVtable
  /-- "In addition, for a wide reference or `Box<T>`, the metadata is invalid if it makes the total size of the pointed-to value (as determined by `size_of_val`) bigger than `isize::MAX`." (undefined.validity.wide) -/
  | tooLarge
  /-- "If a type has a custom range of valid values, then a valid value must be in that range." (undefined.validity.valid-range) -/
  | outOfRange
  /-- "Any value that holds pure integer data (the `i*`/`u*`/`f*` types as well as `bool` and `char`, enum discriminants, and slice metadata) must not carry any provenance." (undefined.validity.const-provenance)
      "This implies that transmuting or otherwise reinterpreting a pointer (reference, raw pointer, or function pointer) into a non-pointer type (such as integers) is undefined behavior if the pointer had provenance." (undefined.validity.const-provenance) -/
  | provenanceOfInteger
  /-- "Any value that holds pointer data (references, raw pointers, function pointers, and `dyn Trait` metadata) must either carry no provenance, or all bytes must be fragments of the same original pointer value in the correct order." (undefined.validity.const-provenance) -/
  | provenanceTorn
  /-- "The `no_mangle` attribute must be marked with `unsafe` because an unmangled symbol may collide with another symbol with the same name (or with a well-known symbol), leading to undefined behavior." (abi.no_mangle.unsafe)
      "This attribute is unsafe as a symbol with a custom name may collide with another symbol with the same name (or with a well-known symbol), leading to undefined behavior." (abi.export_name.unsafe) -/
  | symbolCollision
  /-- "When applied to a function in an `extern` block the attribute must also be applied to any linked implementations, otherwise undefined behavior results." (attributes.codegen.track_caller.extern)
      "When applied to a function which is made available to an `extern` block, the declaration in the `extern` block must also have the attribute, otherwise undefined behavior results." (attributes.codegen.track_caller.extern)
      "It is undefined behavior when attribute `track_caller` applies to an external block function but does not apply to all linked implementations." (attributes.fls_vkz8t751gfhk)
      "It is undefined behavior when attribute `track_caller` is applied to an exported function but the external block function it links to is missing the attribute." (attributes.fls_ddg0u5lej74x) -/
  | trackCaller
  /-- "`noreturn`: The assembly code does not fall through; behavior is undefined if it does." (asm.options.supported-options-noreturn)
      "If the `noreturn` option is set then behavior is undefined if execution falls through the end of the assembly code." (asm.rules.noreturn)
      "Behavior is undefined if execution falls through past the end of the assembly code." (asm.naked-rules.noreturn)
      "It is a safety invariant for the function body to diverge." (attributes.fls_wGbJrz4OpKKb)
      "It is undefined behavior if control reaches the end of an assembly code block subject to assembly option `noreturn`." (inline-assembly.fls_s0ivlbjefh1u) -/
  | asmFallsThrough
  /-- "Any registers not specified as outputs must have the same value upon exiting the assembly code as they had on entry, otherwise behavior is undefined." (asm.rules.reg-not-output)
      "All callee-saved registers must have the same value upon return as they had on entry." (asm.naked-rules.callee-saved-registers)
      "It is a safety invariant for the function body to respect the ABI of the function." (attributes.fls_0tYMAQY1V55p)
      "A register that is not specified as an output register shall have the same value upon exit from an assembly code block as it did upon entry into the assembly code block." (inline-assembly.fls_HV3Y1A2xn0zr)
      "It is undefined behavior if a register that is not specified as an output register has a different value upon exit from an assembly code block from the value it had upon entry into the assembly code block." (inline-assembly.fls_zEtLZ5KjQcHS) -/
  | asmRegister
  /-- "Behavior is undefined if execution unwinds out of the assembly code." (asm.rules.unwind) -/
  | asmUnwind
  /-- "The set of memory locations that assembly code is allowed to read and write are the same as those allowed for an FFI function." (asm.rules.mem-same-as-ffi)
      "If the `readonly` option is set, then only memory reads are allowed." (asm.rules.mem-same-as-ffi)
      "If the `nomem` option is set then no reads or writes to memory are allowed." (asm.rules.mem-same-as-ffi)
      "The set of memory locations that assembly code is allowed to read and write are the same as those allowed for an FFI function." (asm.naked-rules.mem-same-as-ffi) -/
  | asmMemory
  /-- "The stack pointer must be restored to its original value before leaving the assembly code." (asm.rules.stack-below-sp) -/
  | asmStackPointer
  /-- "If the `pure` option is set then behavior is undefined if the `asm!` has side-effects other than its direct outputs." (asm.rules.pure)
      "Behavior is also undefined if two executions of the `asm!` code with the same inputs result in different outputs." (asm.rules.pure)
      "It is undefined behavior if an assembly code block subject to assembly option `pure` has side effects other than its direct outputs." (inline-assembly.fls_wh0wasawjj5s) -/
  | asmPure
  /-- "These flags registers must be restored upon exiting the assembly code if the `preserves_flags` option is set:" (asm.rules.preserved-registers) -/
  | asmFlags
  /-- "Behavior is undefined if the direction flag is set on exiting the assembly code." (asm.rules.x86-df)
      "On x86 architectures, it is undefined behavior if direction flag `DF` in register `EFLAGS` remains set on exit from an assembly code block." (inline-assembly.fls_wydu9yft7a3r) -/
  | asmDirectionFlag
  /-- "On x86, the x87 floating-point register stack must remain unchanged unless all of the `st([0-7])` registers have been marked as clobbered with `out("st(0)") _, out("st(1)") _, ...`." (asm.rules.x86-x87)
      "Assembly code must ensure that the x87 register stack is also empty when exiting the assembly code." (asm.rules.x86-x87) -/
  | asmX87
  /-- "You cannot exit the assembly code of an `asm!` block that has not been entered." (asm.rules.only-on-exit)
      "Neither can you exit the assembly code of an `asm!` block whose assembly code has already been exited (without first entering it again)." (asm.rules.only-on-exit) -/
  | asmExit
  /-- "On x86, inline assembly must not end with an instruction prefix (such as `LOCK`) that would apply to instructions generated by the compiler." (asm.rules.x86-prefix-restriction) -/
  | asmPrefix
  /-- "Passing an unexpected number of arguments or arguments of unexpected type to a variadic function may lead to undefined behavior." (items.extern.variadic.syntax)
      "Calling `VaList::next_arg` to read an argument of type `T` is only safe if all of the following conditions are satisfied:" (items.fn.c-variadic.next-arg-safety)
      "`u32` and `i32` — but UB may still occur if the value is not representable in the target type." (items.fn.c-variadic.next-arg-safety) -/
  | variadicArguments
  /-- "Calling a `str` method with a non-UTF-8 buffer can cause undefined behavior now or in the future." (type.str.value)
      "It is a safety invariant for a value of type `str` to denote a valid UTF-8 sequence of characters." (types-and-traits.fls_wacoqrtzvrwu) -/
  | strNotUtf8
  /-- "Failing to do so may lead to undefined behavior." (unsafe.extern.intro) -/
  | wrongSignature
  /-- "It is undefined behavior to create an allocated object at base address `null`." (values.fls_oqhQ62mDLckN) -/
  | allocationAtNull
  /-- "It is undefined behavior to create an allocated object with memory size `size` at a base address `base` where `base + size` is greater than the maximum `usize` value of the architecture." (values.fls_uhwpuv6cx4ip) -/
  | allocationWraps
  /-- "It is undefined behavior to create an allocated object that is greater than the maximum `isize` value of the architecture." (values.fls_xuuFKmm181bs) -/
  | allocationTooLarge
  /-- "It is undefined behavior to access memory through a pointer that does not have provenance permitting the access." (values.fls_c3DaCLQEBpYQ) -/
  | withoutProvenance
  deriving DecidableEq, Repr

/-- The rules of the Reference and the statements of the FLS that say it. -/
def Undefined.rules : Undefined → List String
  | .race => ["undefined.race", "concurrency.fls_isypweqewe78"]
  | .danglingAccess => ["undefined.pointer-access", "expressions.fls_9wgldua1u8yt"]
  | .misalignedAccess => ["undefined.pointer-access", "undefined.misaligned.load-store", "expressions.fls_9wgldua1u8yt"]
  | .placeProjection => ["undefined.place-projection"]
  | .alias => ["undefined.alias", "expr.borrow.raw.invalid-ref", "expr.as.int-as-pointer", "interior-mut.mut-unsafe-cell", "ownership-and-deconstruction.fls_eT1hnLOx6vxk"]
  | .immutable => ["undefined.immutable", "items.extern.static.read-only", "values.fls_b5wsmii7vz3v"]
  | .intrinsic => ["undefined.intrinsic"]
  | .targetFeature => ["undefined.target-feature", "attributes.codegen.target_feature.target-ub", "attributes.codegen.target_feature.x86", "attributes.fls_xx51fjkbgg5g"]
  | .callAbi => ["undefined.call", "expressions.fls_5yeq4oah58dl"]
  | .unwindPastFrame => ["undefined.call", "items.fn.extern.unwind.behavior", "link.unwinding.prohibited", "panic.unwind.ffi.undefined", "ffi.fls_M4LqHf8hbPA8"]
  | .runtime => ["undefined.runtime"]
  | .misalignedReference => ["undefined.misaligned.reference", "undefined.validity.reference-box", "expr.borrow.raw.invalid-ref", "layout.repr.alignment.enum", "type.closure.capture.precision.unaligned"]
  | .invalidBool => ["undefined.validity.bool", "items.union.fields.validity", "type.bool.repr", "types-and-traits.fls_2sd39mj05mb9"]
  | .invalidFnPointer => ["undefined.validity.fn-pointer", "types-and-traits.fls_52thmi9hnoks"]
  | .invalidChar => ["undefined.validity.char", "type.char.value", "types-and-traits.fls_juysxea25owj"]
  | .invalidNever => ["undefined.validity.never", "types-and-traits.fls_22e8quna7ed5"]
  | .uninitialized => ["undefined.validity.scalar", "undefined.validity.str", "undefined.validity.wide", "undefined.validity.undef", "values.fls_6lg0oaaopc26"]
  | .invalidDiscriminant => ["undefined.validity.enum", "layout.repr.c.enum.size-align", "types-and-traits.fls_f046du2fkgr6"]
  | .nullReference => ["undefined.validity.reference-box", "values.fls_ezh8aq6fmdvz"]
  | .danglingReference => ["undefined.validity.reference-box"]
  | .invalidVtable => ["undefined.validity.wide"]
  | .tooLarge => ["undefined.validity.wide"]
  | .outOfRange => ["undefined.validity.valid-range"]
  | .provenanceOfInteger => ["undefined.validity.const-provenance"]
  | .provenanceTorn => ["undefined.validity.const-provenance"]
  | .symbolCollision => ["abi.no_mangle.unsafe", "abi.export_name.unsafe"]
  | .trackCaller => ["attributes.codegen.track_caller.extern", "attributes.fls_vkz8t751gfhk", "attributes.fls_ddg0u5lej74x"]
  | .asmFallsThrough => ["asm.options.supported-options-noreturn", "asm.rules.noreturn", "asm.naked-rules.noreturn", "attributes.fls_wGbJrz4OpKKb", "inline-assembly.fls_s0ivlbjefh1u"]
  | .asmRegister => ["asm.rules.reg-not-output", "asm.naked-rules.callee-saved-registers", "attributes.fls_0tYMAQY1V55p", "inline-assembly.fls_HV3Y1A2xn0zr", "inline-assembly.fls_zEtLZ5KjQcHS"]
  | .asmUnwind => ["asm.rules.unwind"]
  | .asmMemory => ["asm.rules.mem-same-as-ffi", "asm.naked-rules.mem-same-as-ffi"]
  | .asmStackPointer => ["asm.rules.stack-below-sp"]
  | .asmPure => ["asm.rules.pure", "inline-assembly.fls_wh0wasawjj5s"]
  | .asmFlags => ["asm.rules.preserved-registers"]
  | .asmDirectionFlag => ["asm.rules.x86-df", "inline-assembly.fls_wydu9yft7a3r"]
  | .asmX87 => ["asm.rules.x86-x87"]
  | .asmExit => ["asm.rules.only-on-exit"]
  | .asmPrefix => ["asm.rules.x86-prefix-restriction"]
  | .variadicArguments => ["items.extern.variadic.syntax", "items.fn.c-variadic.next-arg-safety"]
  | .strNotUtf8 => ["type.str.value", "types-and-traits.fls_wacoqrtzvrwu"]
  | .wrongSignature => ["unsafe.extern.intro"]
  | .allocationAtNull => ["values.fls_oqhQ62mDLckN"]
  | .allocationWraps => ["values.fls_uhwpuv6cx4ip"]
  | .allocationTooLarge => ["values.fls_xuuFKmm181bs"]
  | .withoutProvenance => ["values.fls_c3DaCLQEBpYQ"]

/-- What nobody has decided yet. A run or a check that comes to one of these gives its name: it is neither allowed nor undefined, and nobody guesses. -/
inductive Undecided where
  /-- "The exact aliasing rules are not determined yet, but here is an outline of the general principles:" (undefined.alias) -/
  | aliasing
  /-- "The exact liveness duration is not specified, but some bounds exist:" (undefined.alias) -/
  | liveness
  /-- "Most assumptions of the Rust runtime are currently not explicitly documented." (undefined.runtime) -/
  | runtimeAssumptions
  /-- "For a `union`, the exact validity requirements are not decided yet." (undefined.validity.union)
      "Further details are still being debated." (undefined.validity.union) -/
  | validityOfUnion
  /-- "Note that the last point (about pointing to a valid value) remains a subject of some debate." (undefined.validity.reference-box) -/
  | referenceToInvalid
  /-- "(For raw pointers, this requirement remains a subject of some debate.)" (undefined.validity.wide) -/
  | rawVtable
  /-- "Whether it should is an open question." (destructors.scope.lifetime-extension.exprs.super-macros) -/
  | arrayRepeatExtends
  /-- "It is currently undecided what to do about this going forward." (macro.ambiguity.invariant.unseparated-complex-nt) -/
  | macroInvariant
  /-- "Note: The above list is not yet guaranteed to be exhaustive." (memory.bytes.uninit) -/
  | otherBytes
  /-- "There are currently no guarantees about the behavior that occurs when a foreign runtime attempts to dispose of, or rethrow, a Rust `panic` payload." (panic.unwind.ffi.dispose-panic) -/
  | panicInForeignHands
  /-- "Despite pointers and references being similar to `usize`s in the machine code emitted on most platforms, the semantics of transmuting a reference or pointer type to a non-pointer type is currently undecided." (type.pointer.validity.pointer-fragment) -/
  | pointerAsBytes
  /-- "#) The immutable borrow is checked against other borrows and by move passing within the enclosing item." (ownership-and-deconstruction.fls_568o7nyihndd)
      "#) The mutable borrow is checked against other borrows and by move passing within the enclosing item." (ownership-and-deconstruction.fls_ovkkxeybumvt) -/
  | borrowConflict
  deriving DecidableEq, Repr

/-- The rules of the Reference and the statements of the FLS that say it. -/
def Undecided.rules : Undecided → List String
  | .aliasing => ["undefined.alias"]
  | .liveness => ["undefined.alias"]
  | .runtimeAssumptions => ["undefined.runtime"]
  | .validityOfUnion => ["undefined.validity.union"]
  | .referenceToInvalid => ["undefined.validity.reference-box"]
  | .rawVtable => ["undefined.validity.wide"]
  | .arrayRepeatExtends => ["destructors.scope.lifetime-extension.exprs.super-macros"]
  | .macroInvariant => ["macro.ambiguity.invariant.unseparated-complex-nt"]
  | .otherBytes => ["memory.bytes.uninit"]
  | .panicInForeignHands => ["panic.unwind.ffi.dispose-panic"]
  | .pointerAsBytes => ["type.pointer.validity.pointer-fragment"]
  | .borrowConflict => ["ownership-and-deconstruction.fls_568o7nyihndd", "ownership-and-deconstruction.fls_ovkkxeybumvt"]

/-- What is one of several things, and no program can rely on which. A run is told from outside, and what holds of a program holds for every answer. -/
inductive Unspecified where
  /-- "Applying the attribute to a function `f` allows code within `f` to get a hint of the `Location` of the "topmost" tracked call that led to `f`'s invocation." (attributes.codegen.track_caller.behavior)
      "Note: Because the resulting `Location` is a hint, an implementation may halt its walk up the stack early." (attributes.codegen.track_caller.behavior)
      "This information is a hint and implementations are not required to preserve it." (attributes.codegen.track_caller.hint) -/
  | trackedCaller
  /-- "This may take the form of an abort, in which case it is not guaranteed that any `Drop` calls will be executed, and the error output may be less informative than if the runtime had been terminated by a "native" Rust `panic`." (crate.uncaught-foreign-unwinding) -/
  | foreignUnwindOutOfMain
  /-- "The variables that a closure captures by move are dropped in an unspecified order." (destructors.operation)
      "#) Otherwise, if the drop type is a closure type, then all capture targets whose capture mode is by move are dropped in unspecified order." (ownership-and-deconstruction.fls_gjn2jnsal9gs) -/
  | closureDropOrder
  /-- "Note: The details of when `format_args!` does or does not create internal temporaries are currently unspecified." (expr.super-macros.format_args.super-temporaries) -/
  | formatArgsTemporaries
  /-- "The actual data format for this type is unspecified." (expr.block.async.layout-unspecified) -/
  | asyncBlockLayout
  /-- "If the const block expression is not executed at runtime, it may or may not be evaluated:" (expr.block.const.not-executed) -/
  | constBlockNotExecuted
  /-- "Note: If the value's type is smaller than the register, the value of the upper bits is platform-specific." (asm.operand-type.supported-operands-in)
      "The allocated register will contain an undefined value at the start of the assembly code." (asm.operand-type.supported-operands-out)
      "If a value is of a smaller size than the register it is allocated in then the upper bits of that register will have an undefined value for inputs and will be ignored for outputs." (asm.register-operands.smaller-value)
      "As stated in the previous section, passing an input value smaller than the register width will result in the upper bits of the register containing undefined values." (asm.template-modifiers.smaller-value)
      "Any registers not specified as inputs will contain an undefined value on entry to the assembly code." (asm.rules.reg-not-input)
      "An "undefined value" in the context of inline assembly means that the register can (non-deterministically) have any one of the possible values allowed by the architecture." (asm.rules.reg-not-input)
      "Any registers not used for function inputs according to the calling convention and function signature will contain an undefined value on entry to the `naked_asm!` block." (asm.naked-rules.reg-not-input)
      "An "undefined value" in the context of inline assembly means that the register can (non-deterministically) have any one of the possible values allowed by the architecture." (asm.naked-rules.reg-not-input)
      "Otherwise, for an input register, the upper bits of the register have an undefined value." (inline-assembly.fls_78gb8z1fyluc)
      "Upon entry of an assembly code block, the register contains an undefined value." (inline-assembly.fls_aw61psz5drg8) -/
  | registerValue
  /-- "However there is no guarantee that each block of assembly code in the source directly corresponds to a single instance of instructions in the object file; the compiler is free to duplicate or deduplicate the assembly code in `asm!` blocks." (asm.rules.black-box)
      "The compiler is allowed to instantiate multiple copies of the `asm!` block, for example when the function containing it is inlined in multiple places." (asm.rules.not-exactly-once)
      "A tool is not required to guarantee that an assembly code block appears exactly once in the final assembly output." (inline-assembly.fls_lfeun3er5sc9)
      "A tool is not required to guarantee that two assembly code blocks appear in the same declarative order in the final assembly output, or appear contiguously in successive addresses." (inline-assembly.fls_mmdmymljq8a3) -/
  | asmCopies
  /-- "References to the same constant are not necessarily guaranteed to refer to the same memory address." (items.const.behavior) -/
  | constantAddress
  /-- "The Rust ABI offers no stability guarantees." (items.extern.abi.rust) -/
  | rustAbi
  /-- "It is unspecified which of those two behaviors will happen." (items.fn.extern.abort) -/
  | dropsBeforeAbort
  /-- "The precise memory layout of a struct is not specified." (items.struct.layout)
      "Closures have no layout guarantees." (layout.closure)
      "The only data layout guarantees made by this representation are those required for soundness." (layout.repr.rust.layout)
      "There are no other guarantees of data layout made by this representation." (layout.repr.rust.unspecified)
      "On their own, `align` and `packed` do not provide guarantees about the order of fields in the layout of a struct or the layout of an enum variant, although they may be combined with representations (such as `C`) which do provide such guarantees." (layout.repr.alignment.intro)
      "Inter-field padding is guaranteed to be the minimum required in order to satisfy each field's (possibly altered) alignment (although note that, on its own, `packed` does not provide any guarantee about field ordering)." (layout.repr.alignment.packed-padding)
      "The memory layout of a `struct` is undefined by default to allow for compiler optimizations like field reordering, but it can be fixed with the `repr` attribute." (type.struct.layout)
      "The memory layout of a `union` is undefined by default (in particular, fields do not have to be at offset 0), but the `#[repr(...)]` attribute can be used to fix a layout." (type.union.layout)
      "Default representation makes no guarantees about the layout." (types-and-traits.fls_b005bktrkrxy)
      "For a struct type, the memory layout is undefined, unless the struct type is subject to attribute `repr`." (types-and-traits.fls_sdrb0k2r18my)
      "For a union type, the memory layout is undefined, unless the union type is subject to attribute `repr`." (types-and-traits.fls_gt3tkbn4bsa6) -/
  | rustLayout
  /-- "Warning: The order in which the subpatterns of a pattern are tested is not specified." (items.union.pattern.safety) -/
  | subpatternOrder
  /-- "Catching a foreign unwinding operation (such as a C++ exception) using `std::panic::catch_unwind`, `std::thread::JoinHandle::join`, or by letting it propagate beyond the Rust `main()` function or thread root will have one of two behaviors, and it is unspecified which will occur:" (panic.unwind.ffi.catch-foreign) -/
  | foreignUnwindCaught
  /-- "For `Clone`, the order of cloning of the captured values is left unspecified." (type.closure.traits.behavior) -/
  | closureCloneOrder
  /-- "#) All input registers are initialized to the values provided by the respective register arguments, in an undefined order." (inline-assembly.fls_wmay1vd8u0da)
      "#) The values of all output registers are assigned to the register expressions provided by the respective register arguments, in an undefined order." (inline-assembly.fls_bic6iyd1nvfm) -/
  | asmOperandOrder
  deriving DecidableEq, Repr

/-- The rules of the Reference and the statements of the FLS that say it. -/
def Unspecified.rules : Unspecified → List String
  | .trackedCaller => ["attributes.codegen.track_caller.behavior", "attributes.codegen.track_caller.hint"]
  | .foreignUnwindOutOfMain => ["crate.uncaught-foreign-unwinding"]
  | .closureDropOrder => ["destructors.operation", "ownership-and-deconstruction.fls_gjn2jnsal9gs"]
  | .formatArgsTemporaries => ["expr.super-macros.format_args.super-temporaries"]
  | .asyncBlockLayout => ["expr.block.async.layout-unspecified"]
  | .constBlockNotExecuted => ["expr.block.const.not-executed"]
  | .registerValue => ["asm.operand-type.supported-operands-in", "asm.operand-type.supported-operands-out", "asm.register-operands.smaller-value", "asm.template-modifiers.smaller-value", "asm.rules.reg-not-input", "asm.naked-rules.reg-not-input", "inline-assembly.fls_78gb8z1fyluc", "inline-assembly.fls_aw61psz5drg8"]
  | .asmCopies => ["asm.rules.black-box", "asm.rules.not-exactly-once", "inline-assembly.fls_lfeun3er5sc9", "inline-assembly.fls_mmdmymljq8a3"]
  | .constantAddress => ["items.const.behavior"]
  | .rustAbi => ["items.extern.abi.rust"]
  | .dropsBeforeAbort => ["items.fn.extern.abort"]
  | .rustLayout => ["items.struct.layout", "layout.closure", "layout.repr.rust.layout", "layout.repr.rust.unspecified", "layout.repr.alignment.intro", "layout.repr.alignment.packed-padding", "type.struct.layout", "type.union.layout", "types-and-traits.fls_b005bktrkrxy", "types-and-traits.fls_sdrb0k2r18my", "types-and-traits.fls_gt3tkbn4bsa6"]
  | .subpatternOrder => ["items.union.pattern.safety"]
  | .foreignUnwindCaught => ["panic.unwind.ffi.catch-foreign"]
  | .closureCloneOrder => ["type.closure.traits.behavior"]
  | .asmOperandOrder => ["inline-assembly.fls_wmay1vd8u0da", "inline-assembly.fls_bic6iyd1nvfm"]

/-- What the target or the implementation says. Each is in the profile of a run. -/
inductive ByTarget where
  /-- "Other kinds of builds may result in `panics` or silently wrapped values on overflow, at the implementation's discretion." (behavior-not-considered-unsafe.integer-overflow) -/
  | overflowPanics
  /-- "Key-value option set with further disambiguating information about the target platform with information about the ABI or `libc` used." (cfg.target_env.def) -/
  | configuration
  /-- "The exact assembly code syntax is target-specific and opaque to the compiler except for the way operands are substituted into the template string to form the code passed to the assembler." (asm.ts-args.opaque)
      "Other registers follow target-specific rules." (asm.rules.reg-not-output)
      "An explicit register name is a target-specific string that identifies a register." (inline-assembly.fls_ffwqxlh60i5w)
      "A register class name is a target-specific string that identifies a register class." (inline-assembly.fls_on0i2cpk254y) -/
  | assembly
  /-- "Note: As the correct underlying ABI on Windows is target-specific, it's best to use `extern "system"` when attempting to link Windows API functions that don't use an explicitly defined ABI." (items.extern.abi.system)
      "There are also some platform-specific ABI strings:" (items.extern.abi.platform)
      "Like `"C"` and `"system"`, most platform-specific ABI strings also have a corresponding `-unwind` variant; specifically, these are:" (items.extern.abi.platform-unwind-variants) -/
  | abis
  /-- "`-verbatim` means that rustc will either add a target-specific prefix and suffix to the library name before passing it to linker, or won't prevent linker from implicitly adding it." (items.extern.attributes.link.modifiers-verbatim.behavior-negative)
      "If the `import_name_type` key is not specified, then the function name will be fully-decorated using the target toolchain's format." (items.extern.attributes.link.import_name_type.default) -/
  | linking
  /-- "`usize` and `isize` have a size big enough to contain every address on the target platform." (layout.primitive.size-minimum)
      "Types `usize` and `isize` have size big enough to contain every address on the target platform." (types-and-traits.fls_lwmrljw9m0pb) -/
  | pointerWidth
  /-- "The alignment of primitives is platform-specific." (layout.primitive.platform-specific-alignment)
      "In particular, `i128` and `u128` are often aligned to 4 or 8 bytes even though their size is 16, and on many 32-bit platforms, `i64`, `u64`, and `f64` are only aligned to 4 bytes, not 8." (layout.primitive.platform-specific-alignment) -/
  | alignment
  /-- "The size and alignment of a pointer to an unsized type are each guaranteed to be greater than or equal to those of a pointer to a sized type." (layout.pointer.unsized)
      "Note: Though you should not rely on this, all pointers to DSTs are currently twice the size of the size of `usize` and have the same alignment." (layout.pointer.unsized) -/
  | widePointers
  /-- "A union declared with `#[repr(C)]` will have the same size and alignment as an equivalent C union declaration in the C language for the target platform." (layout.repr.c.union.intro)
      "For a field-less enum with the `C` representation, the discriminant values must either all be representable by the `int` type in the target platform's C ABI or all be representable by its `unsigned int` type." (layout.repr.c.enum.discriminant)
      "Note: The enum representation in C is implementation defined, so this is really a "best guess"." (layout.repr.c.enum.size-align)
      "The discriminant type of an enum type with C representation is the corresponding c signed int type for the target platform's C ABI." (types-and-traits.fls_s9c0a0lg6c0p) -/
  | cTypes
  deriving DecidableEq, Repr

/-- The rules of the Reference and the statements of the FLS that say it. -/
def ByTarget.rules : ByTarget → List String
  | .overflowPanics => ["behavior-not-considered-unsafe.integer-overflow"]
  | .configuration => ["cfg.target_env.def"]
  | .assembly => ["asm.ts-args.opaque", "asm.rules.reg-not-output", "inline-assembly.fls_ffwqxlh60i5w", "inline-assembly.fls_on0i2cpk254y"]
  | .abis => ["items.extern.abi.system", "items.extern.abi.platform", "items.extern.abi.platform-unwind-variants"]
  | .linking => ["items.extern.attributes.link.modifiers-verbatim.behavior-negative", "items.extern.attributes.link.import_name_type.default"]
  | .pointerWidth => ["layout.primitive.size-minimum", "types-and-traits.fls_lwmrljw9m0pb"]
  | .alignment => ["layout.primitive.platform-specific-alignment"]
  | .widePointers => ["layout.pointer.unsized"]
  | .cTypes => ["layout.repr.c.union.intro", "layout.repr.c.enum.discriminant", "layout.repr.c.enum.size-align", "types-and-traits.fls_s9c0a0lg6c0p"]

end Rust
