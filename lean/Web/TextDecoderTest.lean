import Ecma.Gen.Es2026.Program
import Web.Gen.Encoding.R202612.Program
import Web.Gen.Webidl.R202609.Program
import Web.Indexes
import Web.InfraRun

/-!
# `TextDecoder.decode` on the bytes of a buffer

The steps of the method run here on an ArrayBuffer that has bytes in its Data Block, as a script gives one: `new TextDecoder(label).decode(buffer)` after the constructor. What is
compared is the String that comes out.
-/

namespace Web.TextDecoderTest

open Ecma Machine Notation Web.InfraTest

/-- `Main ( bytes, encoding )`: makes an ArrayBuffer with these bytes, and a `TextDecoder` with this encoding as its constructor leaves it, and decodes the one with the other. -/
def main : Alg :=
  let x (name : Name) : Expr := .var name
  let object (p : StepPath) (name : Name) (slots : List (Name × Expr)) : List Step :=
    .let_ p name (.call n%"MakeBasicObject" [.list (slots.map fun one => .lit (.field one.1))]) :: slots.map fun one => .set p (.field (x name) one.1) one.2
  { id := n%"Main", clause := n%"case", params := [{ name := n%"bytes" }, { name := n%"encoding" }]
    body := .steps (
      object 1 n%"buffer" [(n%"ArrayBufferData", .mustBeNormal (.call n%"CreateByteDataBlock" [.call n%"ByteSequenceLength" [x n%"bytes"]])),
        (n%"ArrayBufferByteLength", .call n%"ByteSequenceLength" [x n%"bytes"])] ++
      [.perform 2 (.mustBeNormal (.call n%"WriteAByteSequence" [x n%"bytes", x n%"buffer"]))] ++
      object 3 n%"decoder" [(n%"encoding", x n%"encoding"), (n%"decoder", .lit .null), (n%"I O queue", .list []), (n%"ignore BOM", .lit (.bool false)),
        (n%"BOM seen", .lit (.bool false)), (n%"error mode", .lit (.string u%"replacement")), (n%"do not flush", .lit (.bool false))] ++
      [.let_ 4 n%"options" (.call n%"MapOf" [.list [.lit (.string u%"stream"), .lit (.bool false)]]),
       .return_ 5 (.mustBeNormal (.call n%"TextDecoder.decode" [x n%"decoder", x n%"buffer", x n%"options"]))]) }

/-- Encoding, Web IDL and Infra, with what they call here of ES2026: an ordinary object, and the bytes of a buffer. -/
def program : Machine.Program :=
  let es := Ecma.Gen.Es2026.program
  let used := [n%"MakeBasicObject", n%"CreateByteDataBlock", n%"SetValueInBuffer", n%"GetValueFromBuffer", n%"NumericToRawBytes", n%"RawBytesToNumeric", n%"IsDetachedBuffer", n%"ArrayBufferByteLength", n%"IsGrowableSharedArrayBuffer",
    n%"IsSharedArrayBuffer", n%"IsBigIntElementType", n%"IsUnsignedElementType", n%"ToUint8", n%"ToNumber", n%"StringToCodePoints", n%"CodePointsToString", n%"CodePointAt",
    n%"UTF16EncodeCodePoint", n%"UTF16SurrogatePairToCodePoint", n%"Completion"]
  let texts := [Gen.Encoding.R202612.program, Gen.Webidl.R202609.program, Gen.Infra.R202607.program]
  let given := main :: used.filterMap es.algs.find?
  lower { es with
    algs := .ofEntries (given.map (fun a => (a.id, a)) ++ texts.flatMap fun one => one.algs.toList)
    schemas := .ofEntries (es.schemas.toList ++ texts.flatMap fun one => one.schemas.toList), fills := [], sdos := .leaf, earlyErrors := .leaf, productions := .leaf }
    { parse := fun _ _ _ _ => .error .limit }

/-- What the decoder makes of some bytes, or why it stops. -/
def decoded (encoding : Name) (bytes : List Nat) : V :=
  match createAgent program M 0 none M.empty with
  | (agent, σ) => match makeAll [.bs bytes, .e encoding] σ with
    | (vs, σ) => match activate program n%"Main" vs σ with
      | .error why => .stops why
      | .ok (frame, σ) => match Machine.run 100000 program (Web.environment M Web.Indexes.own).toOps ⟨[frame], [], agent, σ, ({} : Web.State M), 0⟩ [] with
        | .done v c _ => show_ c.store 8 v
        | .stop why _ _ => .stops why
        | _ => .goesOn

/-- spec 020 FR1, FR10 (Encoding §7.2): `decode` pushes "a copy of _input_" to its I/O queue, and that is the bytes that the buffer holds (Web IDL §3.2.26), one item each: € is E2 82 AC in
UTF-8, AC 20 in UTF-16LE and 80 in windows-1252. A byte that is none in UTF-8 is U+FFFD, a byte order mark is left out, and a buffer without bytes gives the empty String. -/
theorem bytes_of_a_buffer_are_decoded :
    ([(n%"UTF-8", [0xE2, 0x82, 0xAC], u%"€"), (n%"UTF-8", [0x61, 0xFF, 0x62], u%"a�b"), (n%"UTF-8", [0xEF, 0xBB, 0xBF, 0x61], u%"a"), (n%"UTF-8", [], u%""),
      (n%"windows-1252", [0x80, 0x41], u%"€A"), (n%"UTF-16LE", [0xAC, 0x20], u%"€")].all fun (encoding, bytes, text) =>
      same (decoded encoding bytes) (.s text)) = true := by decide +kernel

end Web.TextDecoderTest
