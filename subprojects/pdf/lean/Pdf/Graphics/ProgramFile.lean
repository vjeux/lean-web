import Pdf.Filter.Decode
import Pdf.Graphics.FontParts

/-!
# Where the program of a font is (ISO 32000-2, 9.8.1, 9.9.1; tables 120, 124 and 125)

A font descriptor leads to the font program by one of three entries, each for programs of its own (table 124). Written from the sentences of these sections, each named by its number.
-/

namespace Pdf

namespace ProgramFile

/-- The formats that the `Subtype` of a stream at `FontFile3` names (table 125, 0x2362fe4f): those of table 124, which has a row for each (0xa57caa5e, 0xe77d9133, 0xd0bb1f1c). -/
def subtypes : List String := Gen.fontPrograms.filterMap (·.subtype)

/-- A length of a part of a Type 1 program, by an entry of table 125: how many bytes it has behind the filters of its stream (0x9ea2b411, 0x392f03dd, 0x0a9db65f). Such a program can't be taken
apart without the first two. -/
def length (place : Place) (entries : Dictionary) (entry : Entry) : Option Nat := (Gen.FontFile.get place entries entry).bind Object.natural?

/-- The program that a font descriptor leads to, or nothing where it has none (9.8.1, 0xfdc02c00; 9.9.1: 0xbb1b5578, 0x9f77856e).

At most one of the three entries is there (9.8.1, 0xae508fcb), and the key says what the program is (9.9.1, 0xde3234b9): at `FontFile` a Type 1 program (table 120, 0x385b482b; table 124,
0xa8bc5aad), at `FontFile2` a TrueType one (0x8dac4410; table 124, 0x863fb01b), and at `FontFile3` one of the format that the stream's `Subtype` names (0xab25ef7b), which has to be there then and one
of three (table 125, 0x2362fe4f). The data are what the filters of the stream leave (9.9.1: 0xd18cbce4, 0x7cd08e1d).

How long a TrueType program is, `Length1` says, too (table 125, 0x9ea2b411), but the program ends with its stream, and nothing that is shown depends on it, nor on lengths for programs of the two other
kinds, which are not to have them (9.9.1, 0x103bbc67). A `Length3` of 0 says that the 512 zeros and
`cleartomark` are not in the file (0x04c53ee5), which a reader of the outlines doesn't need either. -/
def read? (place : Place) (descriptor : Dictionary) (limits : Limits) : Except Stop (Option ProgramFile) := do
  let get := Gen.FontDescriptor.get place descriptor
  let all := [("FontFile", get Gen.FontDescriptor.FontFile), ("FontFile2", get Gen.FontDescriptor.FontFile2), ("FontFile3", get Gen.FontDescriptor.FontFile3)]
  let named : List (String × Object) := all.filterMap fun (key, own) => own.map (key, ·)
  match named with
  | [] => return none
  | [(key, Object.stream entries data)] =>
    let bytes ← decoded place entries data limits
    match key with
    | "FontFile" =>
      let some clear := length place entries Gen.FontFile.Length1 | throw Font.wrong
      let some encrypted := length place entries Gen.FontFile.Length2 | throw Font.wrong
      return some (.type1 bytes clear encrypted ((length place entries Gen.FontFile.Length3).getD 0))
    | "FontFile2" => return some (.trueType bytes)
    | _ => match Gen.FontFile.get place entries Gen.FontFile.Subtype with
      | some (.name subtype) => if subtypes.contains subtype then return some (.other subtype bytes) else throw Font.wrong
      | _ => throw Font.wrong
  | _ => throw Font.wrong

/-- The same on a screen: where the text refuses what stands there, both viewers take the first program that there is (`docs/spec-issues/pdf-fonts-against-the-text.md`). -/
def readOnScreen? (place : Place) (descriptor : Dictionary) (limits : Limits) : Except Stop (Option ProgramFile) := match read? place descriptor limits with
  | .error (.wrong fault) =>
    match ["FontFile", "FontFile2", "FontFile3"].findSome? fun key => match (place.find? descriptor key).map place.follow with | some (.stream entries data) => some (entries, data) | _ => none with
    | some (entries, data) => return some (.refused (← decoded place entries data limits))
    | none => .error (.wrong fault)
  | own => own

end ProgramFile

end Pdf
