import Compression.Brotli.ContainerTest
import Compression.DictionaryCoding

/-!
# Tests of `dcb` and `dcz` (RFC 9842 §4, §5)
-/

namespace Compression.DictionaryCodingTest

open DictionaryCoding

/-- A dictionary, with something in the place of its hash, which nobody here computes. -/
def known : Raw := { content := "able and willing".toUTF8, hash := (List.range 32).map Nat.toUInt8 |>.toByteArray }

/-- What a body decodes to: how it ends, how much of it is used, and the output as a text. -/
def shown {ε : Type} [Repr ε] (d : Decoded (DictionaryCoding.Error ε)) : String × Nat × Option String :=
  (match d.ended with | .done => "done" | .needsInput => "needs input" | .error e => reprStr e | .limit l => reprStr l, d.used,
    String.fromUTF8? d.output)

/-- The stream of a body in `dcb`: "able" from 16 bytes back, which is where the dictionary begins. -/
def stream : ByteArray := Brotli.ContainerTest.oneWord 4 130 20 3 3

/-- And of one in `dcz`: a frame of one block with 4 bytes as they are. -/
def frame : ByteArray := hex "28b5 2ffd 2004 2100 0061 626c 65"

/-- spec 062 FR9: bodies with their headers, cut at each place of the header, with another magic number and with another dictionary. -/
def dcb_and_dcz_bodies : Bool :=
  let first := withHeader Gen.Brotli.dcbMagic known stream
  let second := withHeader Gen.Zstd.dczMagic known frame
  shown (dcb first known) == ("done", first.size, some "able") && shown (dcz second known) == ("done", second.size, some "able") &&
  (List.range 37).all (fun n => (dcb (first.extract 0 n) known).ended == .needsInput) &&
  (List.range 41).all (fun n => (dcz (second.extract 0 n) known).ended == .needsInput) &&
  (dcb second known).ended == .error .magic && (dcz first known).ended == .error .magic &&
  (dcb (first.set! 35 0) known).ended == .error .dictionary && (dcz (second.set! 8 1) known).ended == .error .dictionary &&
  -- Without the header the stream is one, too, and a decoder of Zstandard passes over the header.
  (Zstd.decodeFrames second).whole? second == some "able".toUTF8 &&
  -- A dictionary of fewer than 8 bytes is none for Zstandard.
  (dcz second { known with content := "able".toUTF8 }) == ⟨.empty, 0, .error .unusable⟩

#guard dcb_and_dcz_bodies

/-- spec 062 FR9: the window of `dcz` for dictionaries of any size, and a body that asks for more. -/
theorem windows_of_dcz :
    dczWindow 0 = 2 ^ 23 ∧ dczWindow (2 ^ 23) = 2 ^ 23 + 2 ^ 21 ∧ dczWindow (2 ^ 27) = 2 ^ 27 ∧
    dczWindow (2 ^ 23 * 4 / 5) = 2 ^ 23 ∧ dczWindow (2 ^ 23 * 4 / 5 + 4) = 2 ^ 23 + 4 := by
  decide +kernel

/-- spec 062 FR9, FR2: a frame whose Window_Descriptor says 16 MB is over the limit with this dictionary. -/
def windows_are_limits : Bool :=
  let large := withHeader Gen.Zstd.dczMagic known (hex "28b5 2ffd 0070 2100 0061 626c 65")
  let small := withHeader Gen.Zstd.dczMagic known (hex "28b5 2ffd 0068 2100 0061 626c 65")
  (dcz large known).ended == .limit .window && (dcz small known).ended == .done

#guard windows_are_limits

end Compression.DictionaryCodingTest
