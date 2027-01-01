# Node

The Node environment. Node's own JavaScript runs as it is, and what that asks of C++ is Lean, made from Node's source. Spec [021](../../specs/021-node/spec.md), and its [plan](../../specs/021-node/plan.md).

`Gen/` has what a program reads from Node's source: every binding with its functions, classes and constants, and HdrHistogram, the library of C behind the histograms of `perf_hooks`, function by function. [`NodeProgram`](../NodeProgram/README.md) has Node's own C++ with libuv. What a standard describes is not made from Node's libraries: HTTP, TLS, cryptography, compression and URLs come from this project's own. `Cpp/` has what that C stands on: a memory of bytes, the numbers of C, and what C's own library does.

## Use it from Lean

**To run a script,** build the program that has all of it, and start it like Node, in the directory of the script. It needs Node's sources (`cargo xtask fetch node node-source`), and `3000000000` is the most steps that it may take:

```
lake build lean-web-node
<the checkout>/.lake/build/bin/lean-web-node 3000000000 --external <the checkout>/external node script.js
```

Only small scripts come to their end yet, CommonJS and ES modules. The language's own errors have no message, and no error has a stack. A start takes a minute, for Node reads and runs its own JavaScript from the source each time. What nobody has written yet stops the run with its name, `unsupported: fork`; [`to-write.txt`](../NodeHost/to-write.txt) is the list of all such places, each with its words. How that program is made is in [`NodeHost`](../NodeHost/README.md).

From Lean there is the list of what `internalBinding('…')` gives to Node's own JavaScript, as objects of the notation that ECMA-262 is written in:

```lean
import Node.Gen.Program

open Ecma.Notation

/-- How many functions something in a binding has, and how many other members. -/
def count (path : String) : Option (Nat × Nat) :=
  (Node.Gen.program.intrinsics.find? (Ecma.Name.ofString s!"internalBinding.{path}")).map fun object =>
    let isFunction : PropertyDef → Bool
      | .data _ (.function _) .. => true
      | _ => false
    ((object.properties.filter isFunction).length, (object.properties.filter (!isFunction ·)).length)

#eval count "fs"
-- some (47, 8)
#eval count "tcp_wrap.TCP.prototype"
-- some (13, 1)
#eval count "constants.os.signals"
-- some (0, 33)
#eval count "no_such"
-- none
```

And there are the functions of HdrHistogram, each a Lean function under its name in C. The memory is a value: a function that writes into a structure gives back the memory with that in it. What C gives no meaning stops, with the reason. Around the memory there can be a world, which a function hands on without looking into it; here nothing is there (`alone`):

```lean
import Node.Gen.Histogram.All
import Node.Gen.Histogram.Variables

open Node.Cpp Node.Gen.Histogram

local instance : Surroundings := alone

/-- What `hdr_init` asks of others: some logarithms, here to the base 2, of 1, 2 and 2,000; and 2 to the power of 11. -/
def outside : Outside where
  log x := return if x.eq (.ofWhole (1 : Int32)) then .zero false else if x.eq (.ofWhole (2 : Int32)) then .ofWhole (1 : Int32)
    else .ofFraction 1097 100
  pow _ _ := return .ofWhole (2048 : Int32)
  fprintf _ _ _ := missing "a file"
  byPointer_Ptr_Bool _ _ := missing "a function that goes through the counts"

/-- What a histogram with three digits says of some numbers: which one half of them are not above, and the largest. -/
def about (numbers : List Int64) : Except Stop (Int64 × Int64) := do
  let program : M (Int64 × Int64) := do
    let place ← alloc 8
    let _ ← hdr_init outside 1 1000000 3 place
    let own ← load Ptr place
    for n in numbers do
      let _ ← hdr_record_value own n
    return (← hdr_value_at_percentile own (.ofWhole (50 : Int32)), ← hdr_max own)
  (program.run ⟨variables, ()⟩).value

#eval about [1, 2, 3, 4, 100]
-- Except.ok (3, 100)
#eval about [70000, 70001, 70002]
-- Except.ok (70015, 70015)

#eval ((hdr_max .null).run ⟨variables, ()⟩).value
-- Except.error (Node.Cpp.Stop.undefined "a read of what is no object")

/-- The places of a structure have names. -/
example : at_hdr_histogram_total_count = 88 := rfl
```

What such a function calls of others, and what a pointer to a function leads to, comes in as its first argument (`Outside`): a callback is whatever you say that it does. `cargo xtask differential libraries` calls every function with values that a search makes up, here and in the same C as clang compiles it, and compares every byte.

Node's own C++ is one program, in a library of its own that nothing else needs: `lake build NodeProgram`. What `Buffer.from('4c65616e', 'hex')` comes to there, and a text that ends at its first wrong digit, as in Node:

```lean
import NodeProgram.Gen.DepsNbytesIncludeNbytesHeader
import NodeProgram.Gen.Variables

open Node.Cpp NodeProgram.Gen

local instance : Surroundings := alone

/-- The bytes that `nbytes::HexDecode` makes of a text. C++ has it once for texts of two bytes for each character and once for those of one, which is `HexDecode_2`. -/
def fromHex (hex : String) : Except Stop (List UInt8) :=
  let digits := hex.toUTF8
  let program : M (List UInt8) := do
    let text ← allocWith (digits.data.map .number)
    let buffer ← alloc (digits.size / 2)
    let count ← nbytes.HexDecode_2 buffer (digits.size / 2).toUInt64 text digits.size.toUInt64
    (List.range count.toNat).mapM fun i => load UInt8 (buffer +ₚ i)
  (program.run ⟨variables, ()⟩).value

#eval fromHex "4c65616e"
-- Except.ok [76, 101, 97, 110]
#eval fromHex "4c65zz6e"
-- Except.ok [76, 101]
```

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Node`. `cargo xtask coverage Node` says how much of it is written: every function that a program of Node reaches counts.
