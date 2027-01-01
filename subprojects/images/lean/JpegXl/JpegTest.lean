import JpegXl.Jpeg
import JpegXl.ModularTest

/-!
# Tests of JPEG files made again (ISO/IEC 18181-2, annex A)

The packed files are what `libjxl` 0.10.4 makes of the JPEG files beside them.
-/

namespace JpegXl.JpegTest

open HeaderTest (bytes)

/-- The JPEG file in a file of boxes. -/
def again (hex : String) : Except Stop (Option ByteArray) := do Jpeg.of (← File.read (bytes hex))

/-- 15 × 9 samples of gray in three progressive scans, the last one with one more bit for each number. It has a comment, a mark behind three blocks, bits of its own that fill
its bytes, a block with sixteen zeros at its end that it doesn't need, three bytes in front of its end, and two behind it. -/
def small : String := "ffd8fffe00046869ffdb00430010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010ffdd00040003ffc2" ++
  "000b080009000f01011100ffc4004d00000005000000000000000000000000000001020304100000000018000c0000000000000000000102111221223132414251526162717281829192a1a2b1b2001020f0c1d1e1" ++
  "f1c2d2e2f2ffda0008010100000000755164ffd039ffda0008010100013f0104cc2c7809ffd0098f2701ffda0008010100013f10c7635700b844ffd0c049010203ffd90908"

def packed : String := "0000000c4a584c200d0a870a00000014667479706a786c20000000006a786c20000000156a786c7000000000ff0a40001c80a0b811000000766a627264fdad13084dd3fe8c0000840080040000000839fe4f00c6e0" ++
  "060000084d759043863966a083863a6ab0c3863b6ec003873c72d043873d16c43f7e1f78e8c1873ff8e8c38fff1f00000020f80300087e088001002028300050c00f0080244992248b0480fe000468690102030908" ++
  "03000000696a786c7080000001e05b0010005801087808780878feff0e0000180008000100000000008080258c8967b2160e0e02a0508c77278640300c4380d2cc036ac001e00410a330d880032048000000000000" ++
  "005042816d63bb66010000000817103f0000006000"

/-- spec 066 FR16: a JPEG file comes back byte by byte, with everything in it that no picture shows. -/
def files_come_back : Bool := again packed == .ok (some (bytes small))

#guard files_come_back

/-- spec 066 FR16: the file `3x3_jpeg_recompression` of web-platform-tests (3-clause BSD) has colors, whose two others each have a part of the luma, and tables of 256 codes at most. -/
def colors_come_back : Bool :=
  let file := "0000000c4a584c200d0a870a00000014667479706a786c20000000006a786c20000000126a786c7000000000ff0a10101009000000566a627264c06d03088220b40c088050a3401200000000f97f82102601000084" ++
    "c05169baff2b0900000020fe7f29840200000881c31cec7f811f00a82c000b0880e000104a46494600010100000100010000030000011e6a786c7080000001e05b0210002c040a720a720a72feff0e000018000800" ++
    "0100000000008080258934c8bc490f009e66867b000046a4a0402614835563a361b8758c51488dc114d94519f06745ed442007cf1448db00e0a013400c37620040383a0233b3936d059899b93700323333c0e18199" ++
    "999999999999999999999999999999999919761030cb2f32e10098f4502c76e030e820c525451b113108331a280082e5af4fd82062c40805db1b4834764d0b3022f383ac422e23caaec629bfc0ccccbe0e016666f0" ++
    "0082cccc0c600662646666666666666666666666666666666666060000000000a0249116ac8d6df79a104a120550cfce9f3e7dd2dcdfbd986bf5eaa931d0aa3449500548726dca9a4795a809000090080800"
  let jpeg := "ffd8ffe000104a46494600010100000100010000ffdb0043000a07070807060a0808080b0a0a0b0e18100e0d0d0e1d15161118231f2524221f2221262b372f26293429212230413134393b3e3e3e252e4449433c48" ++
    "373d3e3bffdb0043010a0b0b0e0d0e1c10101c3b2822283b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3bffc000110800030003030122" ++
    "00021101031101ffc4001500010100000000000000000000000000000006ffc4001c1000020203010100000000000000000000010200030405061113ffc4001501010100000000000000000000000000000103ffc4" ++
    "001a110101000203000000000000000000000001020003041161ffda000c03010002110311003f0082eead6d776bb4c2c50a945177ceb52818aa80001e9f49888969e46e9099b40f5c3a33ffd9"
  again file == .ok (some (bytes jpeg))

#guard colors_come_back

/-- spec 066 FR16: a file without the box has no JPEG file, and one whose box or codestream ends early makes none. -/
def others_have_none : Bool :=
  let data := bytes packed
  again ModularTest.multiplied == .ok none && (List.range (data.size - 60)).all fun n => match File.read (data.extract 0 (n + 60)) >>= Jpeg.of with
    | .ok (some _) => false
    | _ => true

#guard others_have_none

/-- A scan of blocks of one component, which a file has with codes of 8 bits for each value, in the order of the values. `blocks` are the coefficients of each. -/
def scanned (scan : Jpeg.Scan) (isProgressive : Bool) (blocks : List (Nat → Int)) : Option ByteArray :=
  let codes : Array (Nat × Nat) := (Array.range 256).map fun v => (v, 8)
  match (do for b in blocks do Jpeg.block scan isProgressive 0 codes codes b false 0
            Jpeg.endRun
            Jpeg.fill : Jpeg.W Unit).run { out := .empty, padding? := none } with
  | .ok _ w => some w.out
  | .error .. => none

/-- spec 066 FR16: a run of blocks without coefficients ends with each block where the band has the first coefficient, also in a scan that gives one more bit (A.6), and only with 32,767 blocks elsewhere: the bits that wait for its end have no bound. Here are three
empty blocks, and 17 with 63 numbers that are known already. -/
def runs_end_where_they_must : Bool :=
  let more : Jpeg.Scan := { first := 0, last := 3, low := 0, high := 1, members := #[{ component := 0, ac := 0, dc := 0 }] }
  -- A bit for the first coefficient and then the code of a run, for each.
  scanned more true (.replicate 3 fun _ => 0) == some ⟨#[0, 0, 0, 0x1f]⟩ &&
    (scanned { more with first := 1, last := 63 } true (.replicate 17 fun _ => 2)).map (·.size) == some 136 &&
    scanned { more with high := 0 } true (.replicate 2 fun _ => 0) == some ⟨#[0, 0, 0, 0]⟩

#guard runs_end_where_they_must

/-- The bytes with one other bit. -/
def flipped (data : ByteArray) (bit : Nat) : ByteArray := (data.extract 0 (bit / 8)).push ((data[bit / 8]?.getD 0) ^^^ (1 <<< (bit % 8).toUInt8)) ++ data.extract (bit / 8 + 1) data.size

/-- Some bytes with others from a place on. -/
def replaced (data : ByteArray) (i : Nat) (by_ : List UInt8) : ByteArray := data.extract 0 i ++ ⟨by_.toArray⟩ ++ data.extract (i + by_.length) data.size

/-- spec 066 FR16: the sampling factors of a file are what its frame says of each channel, also where all say the same (A.2): the first file with three times 1 in the header of its frame, which begins at byte 183. And there the blocks go up to a multiple of two, by which 8 × 8
samples have four (part 1, F.2). -/
def factors_are_those_of_the_frame : Bool :=
  let data := [15, 17, 19].foldl (init := bytes packed) fun data bit => flipped data (8 * 183 + bit)
  let blocks (chroma : Array Nat) := let own := Blocks.new { width := 8, height := 8, isYcbcr := true, chroma } none; (own.width, own.height)
  (File.read data >>= Jpeg.of) == .ok (some (replaced (bytes small) 94 [0x22])) && blocks #[1, 1, 1] == (2, 2) && blocks #[2, 2, 2] == (2, 1) && blocks #[0, 0, 0] == (1, 1) && blocks #[0, 1, 0] == (2, 2)

#guard factors_are_those_of_the_frame

/-- spec 066 FR16: the box names a table of quantization by its place, and the file by its number (A.2, A.7): with the number 1 in the box for the only table it stands in front of the table and in the header of the frame. The bit for it is one of the first ones of the
box, whose header ends at byte 61. -/
def tables_have_their_numbers : Bool :=
  let own := replaced (replaced (bytes small) 12 [1]) 95 [1]
  (List.range 200).any fun i => (File.read (flipped (bytes packed) (8 * 61 + i)) >>= Jpeg.of) == .ok (some own)

#guard tables_have_their_numbers

/-- spec 066 FR16: a segment without any table of codes, which the box has as a table without a code (A.3); data with an arithmetic coding, which it has nothing for (A.2); and a scan of a frame that isn't progressive, whose blocks are whole whatever its header says (A.6). -/
def odd_segments_are_written : Bool :=
  let written (markers : Array Nat) (codes : Array Jpeg.Codes) (scan : Jpeg.Scan) : Except Stop ByteArray :=
    Jpeg.written { (default : Jpeg.Data) with markers, codes, scans := #[scan], components := #[(1, 0)], quantization := #[{ precision := 0, index := 0, isLast := true }] }
      { width := 8, height := 8, components := #[{ across := 1, down := 1, numbers := (Array.range 64).map fun k => if k = 20 then 1 else 0 }], quantization := #[none] }
  let member : Jpeg.Member := { component := 0, ac := 0, dc := 0 }
  let whole : Jpeg.Scan := { first := 0, last := 63, low := 0, high := 0, members := #[member] }
  -- Two codes of 8 bits for all that a block needs, and the one that none may use.
  let codes (isAc : Bool) (isLast : Bool) : Jpeg.Codes := { isAc, id := 0, isLast, counts := (Array.range 17).map fun i => if i = 8 then 5 else 0, values := #[0, 0x31, 0xF0, 1, 256] }
  let dataOf (scan : Jpeg.Scan) : Option ByteArray := (written #[0xC0, 0xC4, 0xDA] #[codes false false, codes true true] scan).toOption.map fun own => own.extract (own.size - 4) own.size
  written #[0xC4] #[{ isAc := false, id := 0, isLast := true, counts := .replicate 17 0, values := #[] }] whole == .ok ⟨#[0xFF, 0xD8, 0xFF, 0xC4, 0, 2]⟩ &&
    written #[0xC9] #[] whole == .error (.wrong "A.2") && written #[0xCA] #[] whole == .error (.wrong "A.2") &&
    (dataOf whole).isSome && dataOf whole == dataOf { whole with last := 5 } && dataOf whole == dataOf { whole with first := 1, high := 2, low := 1 }

#guard odd_segments_are_written

/-- spec 066 FR16: a part of the luma is taken in whole numbers, half away upwards: of 16 and 16 as factors and 84 as the share, all of it, and of 21 a quarter. -/
def shares_are_whole : Bool :=
  [-3, 0, 5].map (Jpeg.share 84 16 16) == [-3, 0, 5] && [-3, -2, 0, 2, 3, 6].map (Jpeg.share 21 16 16) == [-1, 0, 0, 1, 1, 2] && Jpeg.share 84 16 8 7 == 4 && Jpeg.share (-84) 8 16 7 == -14

#guard shares_are_whole

end JpegXl.JpegTest
