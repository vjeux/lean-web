import Wasm.Binary.Modules
import Wasm.Test.Runs

/-!
# Each proposal, on and off

The same module on either side of the condition (spec 016 FR4). With a proposal off, its bytes and its words are refused and named, and with it on they run. The bytes are those that the pinned engines were
asked about too, on Dec 31 2026: V8 in Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672. All three have threads and the legacy exceptions on. Wide arithmetic is on in the last two, and compact
imports in SpiderMonkey only.
-/

namespace Wasm.Test.Proposals

open Machine Runs

/-- What comes of bytes with some proposals on, and of a call of the export `f` where there is one. -/
inductive Said where
  | bytes (why : Binary.Error)
  | invalid (why : Validation.Invalid)
  | valid
  | ended (o : Outcome)
  | other
deriving DecidableEq

def digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

/-- Bytes from hexadecimal digits, with spaces between them. -/
def hex (s : String) : ByteArray := go (s.toList.filter (· ≠ ' ')) .empty
where
  go : List Char → ByteArray → ByteArray
    | a :: b :: rest, out => go rest (out.push (UInt8.ofNat (16 * digit a + digit b)))
    | _, out => out

def ask (f : Features) (module_ : String) : Said := match Binary.decode (hex ("0061736d01000000" ++ module_)) {} f with
  | .error e => .bytes e
  | .ok m => match validate m f with
    | .error why => .invalid why
    | .ok _ => match instantiate .deterministic {} m [] with
      | .error _ => .valid
      | .ok (i, c) => match run .deterministic Machine.first 1000 c with
        | .done s (.values _) => match (callExport s i "f" []).map (run .deterministic Machine.first 1000) with
          | some (.done _ o) => .ended o
          | some _ => .other
          | none => .valid
        | _ => .other

/-- Off, a module needs the proposal; on, this comes of it. -/
def isNeeded (p : Proposal) (on : Features) (module_ : String) (said : Said) : Bool := ask {} module_ = .bytes (.needs p) ∧ ask on module_ = said

/-- spec 016 FR4: a program that runs modules is told by words which proposals are on, each of them by its own, and a word that is none's is an error and no proposal that is off. -/
def proposals_go_by_their_words : Bool :=
  let all : List Proposal := [.threads, .legacyExceptions, .wideArithmetic, .compactImports]
  all.all (fun p => (Features.ofWords? p.word).any fun f => all.all fun q => f.has q == decide (q = p)) &&
    Features.ofWords? "threads legacy-exceptions wide-arithmetic compact-imports" == some .all && Features.ofWords? "" == some {} && Features.ofWords? "threads simd" == none

#guard proposals_go_by_their_words

/-- spec 016 FR4: 128-bit addition of 1 + 2 * 2^64 and 2 + 3 * 2^64, whose upper half is 5. SpiderMonkey and JavaScriptCore give 3 and 5 as well. V8 refuses it, `invalid numeric opcode: 0xfc13`. -/
def wide_arithmetic : Bool :=
  isNeeded .wideArithmetic { wideArithmetic := true } "0106 01 6000 02 7e7e 0302 0100 0705 0101 66 00 00 0a0e 01 0c 00 4201 4202 4202 4203 fc13 0b"
    (.ended (.values [.CONST .I64 (3 : BitVec 64), .CONST .I64 (5 : BitVec 64)]))

#guard wide_arithmetic

/-- spec 016 FR4: two imports from one module, each with its type, and with one type for both. Off, their bytes are no import: nothing in release 3.0 has that kind. SpiderMonkey takes both. V8 and
JavaScriptCore refuse both, V8 with `unknown import kind 0x7f` and `0x7e`. The same imports written out are release 3.0. -/
def compact_imports : Bool :=
  let withTypes := "0105 01 6000 01 7f 020e 01 0161 00 7f 02 0162 0000 0163 0000"
  let oneType := "0105 01 6000 01 7f 020c 01 0161 00 7e 0000 02 0162 0163"
  let isNoImport (m : String) : Bool := match ask {} m with
    | .bytes (.malformed .importKind _) => true
    | _ => false
  [withTypes, oneType].all (fun m => isNoImport m && ask { compactImports := true } m = .valid) ∧
  ask {} "0105 01 6000 01 7f 020d 02 0161 0162 0000 0161 0163 0000" = .valid

#guard compact_imports

/-- spec 016 FR2, FR4: several imports with one type have no identifier, as in the proposal's own tests (`imports-compact.wast`: "Shared-type form does not allow identifiers"), also where there is one of them or none. Each with a type of its own can have one. -/
def one_type_has_no_name : Bool :=
  let read (text : String) := Text.parse text { compactImports := true }
  let isRefused (text : String) : Bool := match read text with
    | .error e => e.why = .sharedId
    | .ok _ => false
  isRefused "(import \"test\" (func $foo))" ∧ isRefused "(import \"test\" (item \"foo\") (func $foo))" ∧ isRefused "(import \"test\" (item \"foo\") (item \"bar\") (func $foo))" ∧
  (read "(import \"test\" (item \"foo\") (item \"bar\") (func))").toOption.isSome ∧ (read "(import \"test\" (item \"foo\" (func $foo)) (item \"bar\" (func $bar))) (start $bar)").toOption.isSome

#guard one_type_has_no_name

/-- spec 016 FR4: a `try` that catches what it throws. V8: 1, and with `--no-experimental-wasm-legacy-eh` `invalid opcode 0x6`. A `rethrow` that is in no clause: V8 refuses it, `rethrow not
targeting catch or catch-all`. -/
def legacy_exceptions : Bool :=
  isNeeded .legacyExceptions { legacyExceptions := true } "0108 02 600000 6000 01 7f 0302 0101 0d03 01 0000 0705 0101 66 00 00 0a0d 01 0b 00 067f 0800 0700 4101 0b 0b" (i32 [1]) ∧
  isNeeded .legacyExceptions { legacyExceptions := true } "0104 01 600000 0302 0100 0a09 01 07 00 0640 0900 0b 0b" (.invalid (.noCatch 0))
where
  i32 (ns : List Nat) : Said := .ended (.values (ns.map Machine.i32))

#guard legacy_exceptions

/-- spec 016 FR7: shared memories and atomic instructions. V8: takes the shared memory, and refuses one without a maximum (`shared memory must have a maximum defined`); an atomic addition gives what
was there, 0, on a shared memory and on another one; an address that is not aligned traps (`operation does not support unaligned accesses`); less alignment than the access has is refused; a notify wakes
nobody on a memory that is not shared; a fence does nothing, and has one byte that it can end with. -/
def threads : Bool :=
  let isNeeded := isNeeded .threads { threads := true }
  let add (memory index align : String) := s!"0105 01 6000 01 7f 0302 0100 {memory} 0705 0101 66 00 00 0a0c 01 0a 00 41{index} 4105 fe1e{align}00 0b"
  let plain := "0503 01 0001"
  isNeeded "0504 01 030102" .valid ∧ isNeeded (add plain "00" "02") (i32 [0]) ∧ isNeeded (add "0504 01 030102" "00" "02") (i32 [0]) ∧
  isNeeded (add plain "01" "02") (.ended (.trap .unaligned)) ∧ isNeeded (add plain "00" "01") (.invalid .atomicAlignment) ∧
  isNeeded "0105 01 6000 01 7f 0302 0100 0503 01 0001 0705 0101 66 00 00 0a0c 01 0a 00 4100 4101 fe0002 00 0b" (i32 [0]) ∧
  isNeeded "0104 01 600000 0302 0100 0705 0101 66 00 00 0a07 01 05 00 fe0300 0b" (.ended (.values []))
where
  i32 (ns : List Nat) : Said := .ended (.values (ns.map Machine.i32))

#guard threads

/-- spec 016 FR7: a wait on a memory that is not shared traps, and an address that is not aligned is found first. All three engines throw a RuntimeError for both; V8's for the first says that nobody may wait
on its main thread. -/
def waiting_alone_traps : Bool :=
  ask { threads := true } "0105 01 6000 01 7f 0302 0100 0503 01 0001 0705 0101 66 00 00 0a0e 01 0c 00 4100 4100 4200 fe0102 00 0b" = .ended (.trap .unshared)

#guard waiting_alone_traps

/-- spec 016 FR7, FR9: an import of a memory takes a shared one if it says so, and one that is not shared if it doesn't. V8, SpiderMonkey and JavaScriptCore throw a LinkError where the two differ. -/
def shared_memories_match_shared_ones : Bool :=
  let links (wanted given : String) : Option Bool := do
    let m ← (Binary.decode (hex s!"0061736d01000000 0209 01 0161 0162 02{wanted}") {} .all).toOption
    let own ← (Binary.decode (hex s!"0061736d01000000 0504 01{given}") {} .all).toOption
    let (_, c) ← (instantiate .deterministic {} own []).toOption
    let .done s (.values _) := run .deterministic Machine.first 1000 c | none
    some (instantiate .deterministic s m [.MEM 0]).isOk
  let (plain, shared) := ("010102", "030102")
  links plain plain = some true ∧ links shared shared = some true ∧ links plain shared = some false ∧ links shared plain = some false

#guard shared_memories_match_shared_ones

/-- spec 016 FR4: a module with a legacy instruction has none of the newer exceptions, and nothing in its bytes that came after release 3.0. V8 and JavaScriptCore refuse the first one, V8 with `module uses a
mix of legacy and new exception handling instructions`, and SpiderMonkey takes it. All three take the second one, a fence, against the document's chapter on the binary format (docs/disagreements.md). -/
def legacy_beside_the_newer : Bool :=
  ask { legacyExceptions := true } "0104 01 600000 0302 0100 0a0b 01 09 00 0640 1f40 00 0b 0b 0b" = .invalid (.legacyBeside "try_table or throw_ref") ∧
  ask .all "0104 01 600000 0302 0100 0a0a 01 08 00 0640 0b fe0300 0b" = .bytes .legacyBeside

#guard legacy_beside_the_newer

/-- spec 016 FR4: a module of release 3.0 is the same with everything on. -/
def release_is_the_same : Bool :=
  let all := ["0105 01 6000 01 7f 0302 0100 0705 0101 66 00 00 0a06 01 04 00 4107 0b", "0503 01 0001", "0104 01 600000 0302 0100 0a05 01 03 00 00 0b"]
  all.all fun m => ask {} m = ask .all m

#guard release_is_the_same

end Wasm.Test.Proposals
