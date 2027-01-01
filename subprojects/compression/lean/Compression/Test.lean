import Compression.Deflate.Laws
import Compression.Gzip

/-!
# Tests of what the formats share
-/

namespace Compression.Test

/-- The bytes of a stream with these fields, each a number and how many bits it has: "Data elements are packed into bytes in order
of increasing bit number within the byte", and "Data elements other than prefix codes are packed starting with the least
significant bit of the data element" (RFC 7932 §1.5.1). GIF's codes are packed in the same way (GIF89a, appendix F). -/
def stream (fields : List (Nat × Nat)) : ByteArray :=
  let (n, size) := fields.foldr (fun (n, size) (rest, all) => (n + rest * 2 ^ size, size + all)) (0, 0)
  ⟨((List.range ((size + 7) / 8)).map fun i => (n / 2 ^ (8 * i)).toUInt8).toArray⟩

/-- spec 062 FR6: bytes in hexadecimal digits, large or small, with white space between them; half a byte and other signs are
none. -/
theorem bytes_are_written_as_digits :
    hex "1f8B 08\n00" = ⟨#[0x1F, 0x8B, 8, 0]⟩ ∧ hex "09af AF" = ⟨#[0x09, 0xAF, 0xAF]⟩ ∧ hex "" = .empty ∧ "/:@G`g".toList.all (digit? · = none) ∧ hex? "1f8" = none ∧ hex? "1g" = none ∧ hex? "0x1f" = none := by
  decide +kernel

/-- What is shown of a result. -/
def shown (d : Decoded Gzip.Error) : String := (repr d).pretty

/-- spec 062 FR6: a result is shown with its output: as a text when it is one, and as numbers when it has bytes that no line
shows. -/
def results_are_shown : Bool :=
  shown ⟨"Hello".toUTF8, 25, .done⟩ == "{ output := \"Hello\".toUTF8, used := 25, ended := Compression.End.done }" &&
  shown ⟨⟨#[10, 65]⟩, 2, .needsInput⟩ == "{ output := [10, 65], used := 2, ended := Compression.End.needsInput }" &&
  shown ⟨⟨#[0xFF]⟩, 1, .limit .ratio⟩ ==
    "{ output := [255], used := 1, ended := Compression.End.limit (Compression.Limit.ratio) }"

#guard results_are_shown

/-- spec 062 FR6: what a line can show begins with the space and ends with `~`: a text with a character below or with the one behind is shown by its numbers, and one with characters above all of these isn't. -/
def texts_are_shown_by_their_characters : Bool :=
  let output (bytes : List UInt8) := ((shown ⟨bytes.toByteArray, 0, .done⟩).splitOn ", used").head?
  output [0x20, 0x7E] == some "{ output := \" ~\".toUTF8" && output [0x1F, 0x41] == some "{ output := [31, 65]" && output [0x41, 0x7F] == some "{ output := [65, 127]" &&
  output [0xC2, 0x80] == some ("{ output := " ++ (repr (String.singleton (Char.ofNat 0x80))).pretty ++ ".toUTF8")

#guard texts_are_shown_by_their_characters

/-- A format in which each bit is a byte, so many times, and whose last element takes none. Its budget is as small as it can be. -/
def bits (count : Nat) : Format Nat Unit where
  start := count
  next left _ := if left = 0 then pure (.last .nothing) else do return .more (.byte (if ← .flag then 1 else 0)) (left - 1)
  budget left _ := left

/-- spec 062 FR4: a run reads every element up to the last one, also where that takes no bit and every other one takes one: forty of five bytes, and then the end. -/
theorem runs_read_every_element :
    let data : ByteArray := ⟨#[0xFF, 0, 0xFF, 0, 0xFF]⟩
    let of (count pos : Nat) := let stop := (bits count).runFrom {} data pos .empty count; (stop.why, stop.pos, stop.out.size)
    [of 40 0, of 41 0, of 2 38, of 0 40] = [(.done, 40, 40), (.needsInput, 40, 40), (.done, 40, 2), (.done, 40, 0)] := by
  decide +kernel

/-- spec 062 FR2: a limit lets through what is just as large as it allows, and says how much that is of what is larger. Of two that are both exceeded the one that allows less says it, and of two that allow the same that of the output. -/
theorem the_lower_limit_says_it :
    let of (output ratio : Option Nat) := ({ output, ratio } : Limits).exceeded 10
    [of none (some 3) 30, of none (some 3) 31, of (some 30) none 30, of (some 30) none 31] = [none, some (.ratio, 30), none, some (.output, 30)] ∧
    [of (some 25) (some 3) 31, of (some 29) (some 3) 31, of (some 30) (some 3) 31, of (some 31) (some 3) 32, of (some 31) (some 3) 31] =
      [some (.output, 25), some (.output, 29), some (.output, 30), some (.ratio, 30), some (.ratio, 30)] ∧
    (({ window := some 8 } : Limits).refuses 8, ({ window := some 8 } : Limits).refuses 9, ({} : Limits).refuses 9) = (false, true, false) := by
  decide +kernel

/-- spec 062 FR1: a reader asks for the bits that it needs and for no more: at the last bit of the input there is one, and behind it none. Bytes begin at the next byte from a position inside of one, and so does what follows padding. -/
theorem readers_at_the_end_of_the_input :
    let data : ByteArray := ⟨#[0x01, 0x80]⟩
    -- What a reader finds from a position on, with the position after it.
    let found {α : Type} (r : Reader Unit α) (pos : Nat) : Option (α × Nat) := match r data pos with | .ok a pos => some (a, pos) | _ => none
    [0, 1, 15, 16].map (found .flag) = [some (true, 1), some (false, 2), some (true, 16), none] ∧ [7, 15, 16].map (bit data) = [false, true, false] ∧
    (found (.skip 3) 13, found (.skip 3) 14, found (.skip 0) 16, found (.skip 1) 16) = (some ((), 16), none, some ((), 16), none) ∧
    -- The bits up to the next byte are 0, 0 and no bits at all, and then one is 1.
    [0, 1, 7, 8, 9, 15].map (found (.zeros ())) = [some ((), 0), some ((), 8), some ((), 8), some ((), 8), none, none] ∧
    found (.branch (.number 0) (.number 0)) 15 = some (0, 16) ∧ found (.branch (.number 0) (.number 1)) 15 = none ∧ found (.branch (.number 0) (.number 0)) 16 = none ∧
    found (.bytes 2) 0 = some (data, 16) ∧ [1, 7, 8, 9].map (found (.bytes 1)) = [some (⟨#[0x80]⟩, 16), some (⟨#[0x80]⟩, 16), some (⟨#[0x80]⟩, 16), none] ∧
    found (.bytes 0) 9 = some (.empty, 16) ∧ [0, 1, 7, 8, 9].map (fun pos => (found .align pos).map (·.2)) = [some 0, some 8, some 8, some 8, some 16] ∧
    found (.bigEndian 2 0) 0 = some (0x0180, 16) ∧ found (.bigEndian 1 2) 8 = some (0x0280, 16) := by
  decide +kernel

/-- A literal byte of 144 or more, and a copy of 258 bytes from one before, by the fixed codes of RFC 1951 §3.2.6: 9 bits that are all ones, and 13. -/
def literal255 : Nat × Nat := (0x1FF, 9)
def zeros258 : List (Nat × Nat) := [(0xA3, 8), (0, 5)]

/-- spec 062 FR2: `ratio` is for each byte of the input that is used, also one of which only a bit is. After a zero byte and a copy the stream is at the end of its third byte; after four copies it has used eight; and after six copies it has one bit of the twelfth. -/
def ratios_are_of_the_bytes_that_are_used : Bool :=
  let bytes (copies : Nat) := stream ([(1, 1), (1, 2), (12, 8)] ++ (List.replicate copies zeros258).flatten ++ [(0, 7)])
  let of (copies ratio : Nat) := let d := Deflate.decode (bytes copies) { ratio := some ratio }; (d.ended, d.used, d.output.size)
  of 1 86 == (.limit .ratio, 3, 3 * 86) && of 1 87 == (.done, 4, 259) && of 6 129 == (.limit .ratio, 8, 8 * 129) && of 6 130 == (.done, 12, 1549)

#guard ratios_are_of_the_bytes_that_are_used

/-- spec 062 FR2, FR6: what is used of an input that ends too early is the elements before its end, with the byte that the last one ends in: here, after six literals of 9 bits, one bit of the eighth byte; and a file counts as a stream does. -/
theorem used_bytes_have_a_bit_that_is :
    let bytes := stream ([(1, 1), (1, 2)] ++ List.replicate 6 literal255 ++ [(0x7F, 7)])
    let head : ByteArray := ⟨#[0x1F, 0x8B, 8, 0, 0, 0, 0, 0, 0, 0xFF]⟩
    let of {ε : Type} (d : Decoded ε) := (d.used, d.output.size, d.ended matches .needsInput)
    of (Deflate.decode bytes) = (8, 6, true) ∧ of (Gzip.decode (head ++ bytes)) = (18, 6, true) ∧ of (Gzip.decodeFile (head ++ bytes)) = (18, 6, true) := by
  decide +kernel

/-- spec 062 FR2: a format that doesn't say how large a window its streams ask for is stopped by no limit of that, also where it is 0: DEFLATE and gzip. -/
theorem formats_without_a_window_have_no_limit_of_it :
    -- A zero byte, and the end of the block.
    let zero := stream [(1, 1), (1, 2), (12, 8), (0, 7)]
    Deflate.decode zero { window := some 0 } = ⟨⟨#[0]⟩, 3, .done⟩ := by
  decide +kernel

/-- spec 062 FR2: the limits of a gzip file are those of all of it. After a member of nothing in 20 bytes, one of 1,033 zero
bytes may have 10 for each byte of the file, and not for each of its own; and it may have what fits into the rest of the
output. -/
def limits_are_of_the_whole_file : Bool :=
  let nothing : ByteArray := ⟨#[0x1F, 0x8B, 8, 0, 0, 0, 0, 0, 0, 0xFF, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
  -- One zero byte, and 258 from one before, four times. Its checksum is not needed: the limits come first.
  let zeros := nothing.extract 0 10 ++ stream [(1, 1), (1, 2), (12, 8), (0xA3, 8), (0, 5), (0xA3, 8), (0, 5), (0xA3, 8), (0, 5),
    (0xA3, 8), (0, 5)]
  let file := nothing ++ nothing ++ zeros
  let whole := Gzip.decodeFile file
  let ratio := Gzip.decodeFile file { ratio := some 10 }
  let output := Gzip.decodeFile file { output := some 1000 }
  whole.ended == .needsInput && whole.output.size == 1033 && whole.output.toList.all (· == 0) &&
  ratio.ended == .limit .ratio && ratio.output.size == 10 * ratio.used && ratio.used > 50 &&
  output.ended == .limit .output && output.output.size == 1000 &&
  (Gzip.decodeFile .empty).ended == .needsInput && (Gzip.decodeFile (nothing ++ nothing)).ended == .done

#guard limits_are_of_the_whole_file

/-- 20,000 zero bytes, in 36. -/
def zeros : ByteArray := ⟨#[0xED, 0xC1, 0x31, 0x01, 0x00, 0x00, 0x00, 0xC2, 0xA0, 0xF5, 0x4F, 0x6D, 0x0D, 0x0F, 0xA0, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x78, 0x30]⟩

/-- spec 062 FR2: a stream that would give much more than its size stops at a limit by its name, with exactly the output that the
limit allows; and without a limit it gives all of it. -/
def decompression_bombs_stop_at_a_limit : Bool :=
  let all := Deflate.decode zeros
  let few := Deflate.decode zeros { output := some 1000 }
  let ratio := Deflate.decode zeros { ratio := some 100 }
  let exact := Deflate.decode zeros { output := some 20000 }
  all.ended == .done && all.output.size == 20000 && exact == all &&
  few.ended == .limit .output && few.output.size == 1000 && few.output == all.output.extract 0 1000 &&
  ratio.ended == .limit .ratio && ratio.output.size == 100 * ratio.used && ratio.used < 36

#guard decompression_bombs_stop_at_a_limit

end Compression.Test
