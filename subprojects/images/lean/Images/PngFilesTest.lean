import Compression.Adler32
import Images.Png.Encode

/-!
# Small PNG files for the tests

They are made by `Image.encode` with a zlib datastream that only stores.
-/

namespace Images.PngFilesTest

open Raster Images.Png Images.Gen.Png

/-- A zlib datastream that only stores: the bytes of a header without a dictionary, blocks of at most 65535 bytes, and the check value. -/
def store (data : ByteArray) : ByteArray :=
  let count := (data.size + 65534) / 65535
  let blocks := (List.range (max 1 count)).map fun i =>
    let part := data.extract (i * 65535) (min data.size ((i + 1) * 65535))
    ⟨#[if i + 1 < count then 0 else 1]⟩ ++ littleEndianBytes .empty 2 part.size ++ littleEndianBytes .empty 2 (65535 - part.size) ++ part
  blocks.foldl (· ++ ·) ⟨#[0x78, 0x01]⟩ ++ bigEndianBytes 4 (Compression.Adler32.of data).toNat

/-- An image of two colors and three pixels: red, blue and red, of which blue is half transparent. -/
def image : Image where
  header := ⟨3, 1, .indexedColor, 1, false⟩
  palette := #[⟨255, 0, 0⟩, ⟨0, 0, 255⟩]
  transparency := some (.colorType3 #[255, 128])
  scanlines := ⟨#[0x40]⟩

/-- The data of its chunks. -/
def data : List ChunkData :=
  [.IHDR image.header.data, .PLTE ⟨image.palette⟩, .tRNS (.colorType3 #[255, 128]), .IDAT ⟨store ⟨#[0, 0x40]⟩⟩, .IEND {}]

/-- The file with these chunks. -/
def fileOf (chunks : List Chunk) : ByteArray := datastream.write chunks.toArray

/-- The chunks with some data, and those of an image of a color type. -/
def chunksOf (data : List ChunkData) (colorType : Nat := 3) : List Chunk := data.map (chunkWith colorType)

/-- One gray pixel, the smallest image. -/
def pixel : Image := { header := ⟨1, 1, .greyscale, 8, false⟩, scanlines := ⟨#[7]⟩ }

/-- The chunks of `image`: the header (0), the palette (1), the alpha table (2), the image data (3) and the end (4). -/
def chunks : List Chunk := chunksOf data

/-- One of them. -/
def chunk (i : Nat) : Chunk := chunks[i]?.getD ⟨.empty, .empty, 0⟩

/-- What is wrong with a file, and how reading it ended. -/
def problems (file : ByteArray) : List Problem × Stopped := ((read file).1.problems.toList, (read file).2)

/-- What is wrong with a file that has more chunks before the chunk `i`, or another one in its place. -/
def insert (i : Nat) (more : List Chunk) : List Problem × Stopped := problems (fileOf (chunks.take i ++ more ++ chunks.drop i))
def replace (i : Nat) (own : Chunk) : List Problem × Stopped := problems (fileOf (chunks.set i own))

end Images.PngFilesTest
