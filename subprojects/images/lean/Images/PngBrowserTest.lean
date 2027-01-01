import Images.Png.Browser.Page
import Images.PngAnimationTest

/-!
# What browsers make of small PNG files

Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 were shown each of these files on Jan 1 2027, in an element and with `ImageDecoder`, and what stands here is what they gave.
-/

namespace Images.PngBrowserTest

open Raster Images.Png Images.Gen.Png Images.PngFilesTest Images.Browser

/-- A file with an image whose filtered rows are `rows`, and chunks between its header and its data. -/
def fileWith (h : Header) (rows : List (List UInt8)) (more : List ChunkData := []) (behind : List ChunkData := []) : ByteArray :=
  fileOf (chunksOf ([.IHDR h.data] ++ more ++ [.IDAT ⟨store ⟨(rows.flatMap (0 :: ·)).toArray⟩⟩] ++ behind ++ [.IEND {}]) h.type.colorType)

def gray (width height : Nat) : Header := ⟨width, height, .greyscale, 8, false⟩

/-- Every file with its name. -/
def files : List (String × ByteArray) :=
  let plain := fileWith (gray 2 3) [[10, 20], [30, 40], [50, 60]]
  let data := store ⟨#[0, 10, 20, 0, 30, 40, 0, 50, 60]⟩
  let animation := PngAnimationTest.animation
  let of (data : List ChunkData) (colorType : Nat := 4) := fileOf (chunksOf data colorType)
  let control (n width x delay den dispose blend : Nat) : ChunkData := .fcTL ⟨n, width, 1, x, 0, delay, den, dispose, blend⟩
  let frame (n : Nat) (pixel : List UInt8) : ChunkData := .fdAT ⟨n, store ⟨(0 :: pixel).toArray⟩⟩
  let withData (d : ByteArray) := fileOf (chunksOf [.IHDR (gray 2 3).data, .IDAT ⟨d⟩, .IEND {}] 0)
  [("gamma", fileWith (gray 3 1) [[64, 128, 200]] [.gAMA ⟨100000⟩]),
    ("primaries", fileWith ⟨2, 1, .truecolor, 8, false⟩ [[200, 100, 50, 10, 240, 90]] [.gAMA ⟨45455⟩, .cHRM ⟨31270, 32900, 70800, 29200, 17000, 79700, 13100, 4600⟩]),
    ("primaries alone", fileWith ⟨2, 1, .truecolor, 8, false⟩ [[200, 100, 50, 10, 240, 90]] [.cHRM ⟨31270, 32900, 70800, 29200, 17000, 79700, 13100, 4600⟩]),
    ("half", fileWith ⟨3, 1, .truecolorWithAlpha, 8, false⟩ [[200, 100, 50, 7, 10, 240, 90, 90, 1, 2, 3, 128]]),
    ("wide", fileWith ⟨3, 1, .greyscale, 16, false⟩ [[0x37, 0xd0, 0x80, 0x7f, 0xff, 0x00]]),
    ("wide gamma", fileWith ⟨3, 1, .greyscale, 16, false⟩ [[0x37, 0xd0, 0x80, 0x7f, 0xff, 0x00]] [.gAMA ⟨100000⟩]),
    ("cut stream", withData (data.extract 0 12)), ("cut file", plain.extract 0 (8 + 25 + 8 + 12)), ("cut in a chunk behind", plain.extract 0 (plain.size - 6)),
    ("wrong sum", plain.extract 0 (plain.size - 13) ++ ⟨#[0]⟩ ++ plain.extract (plain.size - 12) plain.size),
    ("wrong check", withData (data.extract 0 (data.size - 1) ++ ⟨#[data[data.size - 1]?.getD 0 ^^^ 1]⟩)),
    ("no check", withData (data.extract 0 (data.size - 4))),
    ("odd filter", withData (store ⟨#[0, 10, 20, 7, 30, 40, 0, 50, 60]⟩)),
    ("more data", withData (store ⟨#[0, 10, 20, 0, 30, 40, 0, 50, 60, 0, 70, 80]⟩)),
    ("no end", plain.extract 0 (plain.size - 12)),
    ("beyond the palette", fileWith ⟨3, 1, .indexedColor, 8, false⟩ [[0, 1, 2]] [.PLTE ⟨#[⟨255, 0, 0⟩, ⟨0, 0, 255⟩]⟩, .tRNS (.colorType3 #[255, 128])]),
    ("clear gray", fileWith (gray 3 1) [[64, 128, 200]] [.tRNS (.colorType0 128)]),
    ("turned", fileWith (gray 3 1) [[64, 128, 200]] [.eXIf ⟨⟨#[0x4d, 0x4d, 0, 0x2a, 0, 0, 0, 8, 0, 1, 1, 0x12, 0, 3, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 0]⟩⟩]),
    ("animation", of animation), ("wrong number", of (animation.set 5 (.fdAT ⟨3, store ⟨#[0, 200, 128]⟩⟩))), ("frame cut", of (animation.set 7 (.fdAT ⟨4, (store ⟨#[0, 0, 0]⟩).extract 0 8⟩))),
    ("frame with an odd filter", of (animation.set 7 (.fdAT ⟨4, store ⟨#[9, 0, 0]⟩⟩))), ("too few frames", of (animation.set 1 (.acTL ⟨5, 3⟩))), ("too many frames", of (animation.set 1 (.acTL ⟨2, 3⟩))),
    ("static alone", of ([.IHDR ⟨2, 1, 8, 4, 0, 0, 0⟩, .acTL ⟨2, 1⟩, .IDAT ⟨store ⟨#[0, 10, 255, 20, 255]⟩⟩, control 0 1 1 1 10 0 1, frame 1 [200, 128], control 2 2 0 1 10 0 1, frame 3 [90, 128, 70, 64], .IEND {}])),
    ("first frame is small", of (animation.set 2 (control 0 1 0 1 2 0 0))), ("nothing in between", of (animation.set 6 (control 3 1 0 0 0 1 1))), ("interlaced", interlaced 15),
    ("short frames", short 0 1 false), ("short frames with alpha", short 4 2 false), ("short first frame", short 0 1 true), ("short interlaced frame", shortInterlaced 0), ("odd static image", shortInterlaced 7), ("short behind a cleared one", shortCleared)]
where
  /-- An animation of 2 × 2 pixels whose frames have fewer data than they need: one row of two, no row, and one of two. With `isHidden` the static image is none of them. -/
  short (colorType channels : Nat) (isHidden : Bool) : ByteArray :=
    let row (a b : UInt8) : List UInt8 := 0 :: (if channels = 1 then [a, b] else [a, 255, b, 128])
    let frames : List (List UInt8 × Nat × Nat × Nat × Nat) := [(row 50 60, 2, 0, 0, 0), ([0], 1, 1, 1, 1), (row 90 99, 2, 0, 0, 0)]
    let later := (frames.zipIdx (if isHidden then 0 else 1)).flatMap fun ((data, width, x, dispose, blend), i) =>
      let n := if isHidden then 2 * i else 2 * i - 1
      [ChunkData.fcTL ⟨n, width, 2, x, 0, 1, 2, dispose, blend⟩, .fdAT ⟨n + 1, store ⟨data.toArray⟩⟩]
    fileOf (chunksOf ([.IHDR ⟨2, 2, 8, colorType, 0, 0, 0⟩, .acTL ⟨if isHidden then 3 else 4, 0⟩] ++ (if isHidden then [] else [.fcTL ⟨0, 2, 2, 0, 0, 1, 2, 0, 0⟩]) ++ [.IDAT ⟨store ⟨(row 10 20 ++ row 30 40).toArray⟩⟩] ++ later ++ [.IEND {}]) colorType)
  /-- An interlaced frame of 4 × 4 pixels at the right lower corner of 5 × 5, with its first two passes and a part of the next one. It is the only frame, and the second row of the static image has this filter. -/
  shortInterlaced (filter : UInt8) : ByteArray :=
    let sizes : List (Nat × Nat) := [(1, 1), (1, 1), (2, 1), (1, 2), (3, 1), (2, 3), (5, 2)]
    let rows := (sizes.flatMap fun (width, height) => List.replicate height width).zipIdx.flatMap fun (width, i) => (if i = 1 then filter else 0) :: (List.range width).map fun x => (20 * i + 7 * x + 5).toUInt8
    let image := store ⟨rows.toArray⟩
    fileOf (chunksOf [.IHDR ⟨5, 5, 8, 0, 0, 0, 1⟩, .acTL ⟨1, 1⟩, .IDAT ⟨image⟩, .fcTL ⟨0, 4, 4, 1, 1, 1, 2, 0, 0⟩, .fdAT ⟨1, store ⟨#[0, 200, 0, 100, 0]⟩⟩, .IEND {}] 0)
  /-- A frame that is taken away behind itself, and one in the same place that replaces it and has one row of two. -/
  shortCleared : ByteArray :=
    let column (rows : List UInt8) : ByteArray := store ⟨(rows.flatMap fun v => [0, v]).toArray⟩
    fileOf (chunksOf [.IHDR ⟨1, 4, 8, 0, 0, 0, 0⟩, .acTL ⟨3, 1⟩, .fcTL ⟨0, 1, 4, 0, 0, 1, 2, 0, 0⟩, .IDAT ⟨column [10, 20, 30, 40]⟩, .fcTL ⟨1, 1, 2, 0, 1, 1, 2, 1, 0⟩, .fdAT ⟨2, column [50, 60]⟩,
      .fcTL ⟨3, 1, 2, 0, 1, 1, 2, 0, 0⟩, .fdAT ⟨4, column [70]⟩, .IEND {}] 0)
  /-- 8 × 8 samples in seven passes, of which so many bytes of the filtered data are there. -/
  interlaced (n : Nat) : ByteArray :=
    let h : Header := ⟨8, 8, .greyscale, 8, true⟩
    let rows := h.passes.flatMap fun p => (List.range (h.reduced p).rows).flatMap fun y => (0 : UInt8) :: (List.range (p.width 8)).map fun x => (16 * (p.row + y * p.rowStep) + 15 * (p.column + x * p.columnStep)).toUInt8
    let all := store ⟨rows.toArray⟩
    (fileOf (chunksOf [.IHDR h.data, .IDAT ⟨all⟩, .IEND {}] 0)).extract 0 (8 + 25 + 8 + 7 + n)

/-- A picture as hex digits: red, green, blue and alpha of each pixel. -/
def hexOf (p : Images.Bmp.Picture) : String :=
  let digit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
  let byte (b : UInt8) : String := .ofList [digit (b.toNat / 16), digit (b.toNat % 16)]
  p.pixels.foldl (init := "") fun out (c : UInt32) => out ++ byte (c >>> 16).toUInt8 ++ byte (c >>> 8).toUInt8 ++ byte c.toUInt8 ++ byte (c >>> 24).toUInt8

/-- What an element shows of a file: its first frame. -/
def shownIn (profile : Profile) (name : String) : String := match (files.find? (·.1 = name)).bind fun file => Png.Browser.film? profile file.2 with
  | none => "refused"
  | some film => hexOf film.still

/-- spec 066 FR9, FR15: each browser shows these files as it did: a gamma with its own arithmetic, primaries or not, what is left of a file that is cut or whose sums are wrong, and the static image of an animation or its first frame, of which there may be only a part. -/
def small_files_are_shown_as_by_each_browser : Bool :=
  let all : List (String × String × String × String) :=
    [("gamma", "898989ffbcbcbcffe5e5e5ff", "888888ffbababaffe4e4e4ff", "888888ffbababaffe4e4e4ff"),
    ("primaries", "f34b15ff00fe2cff", "f34c15ff00fe2cff", "c86432ff0af05aff"),
    ("primaries alone", "c86432ff0af05aff", "c86432ff0af05aff", "c86432ff0af05aff"),
    ("half", "b66d24070bf15b5a02020480", "b66d24070bf15b5a02020480", "b649240708ee585a00020280"),
    ("wide", "373737ff808080ffffffffff", "383838ff808080fffefefeff", "373737ff808080ffffffffff"),
    ("wide gamma", "808080ffbcbcbcffffffffff", "7f7f7fffbababaffffffffff", "808080ffbababaffffffffff"),
    ("cut stream", "000000000000000000000000000000000000000000000000", "000000000000000000000000000000000000000000000000", "0a0a0aff141414ff00000000000000000000000000000000"),
    ("cut file", "0a0a0aff141414ff00000000000000000000000000000000", "0a0a0aff141414ffffffffffffffffffffffffffffffffff", "0a0a0aff141414ff00000000000000000000000000000000"),
    ("cut in a chunk behind", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff"),
    ("wrong sum", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff"),
    ("wrong check", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff", "0a0a0aff141414ff1e1e1eff282828ffffffffffffffffff", "0a0a0aff141414ff1e1e1eff282828ff0000000000000000"),
    ("no check", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff", "000000000000000000000000000000000000000000000000", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff"),
    ("odd filter", "0a0a0aff141414ff00000000000000000000000000000000", "000000000000000000000000000000000000000000000000", "0a0a0aff141414ff00000000000000000000000000000000"),
    ("more data", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff"),
    ("no end", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff", "0a0a0aff141414ff1e1e1eff282828ff323232ff3c3c3cff"),
    ("beyond the palette", "ff0000ff0000ff800000ff80", "ff0000ff0000ff80000000ff", "ff0000ff0000ff80000000ff"),
    ("clear gray", "404040ff00000000c8c8c8ff", "404040ff00000000c8c8c8ff", "404040ff00000000c8c8c8ff"),
    ("turned", "404040ff808080ffc8c8c8ff", "404040ff808080ffc8c8c8ff", "404040ff808080ffc8c8c8ff"),
    ("animation", "0a0a0aff141414ff", "0a0a0aff141414ff", "0a0a0aff141414ff"),
    ("wrong number", "0a0a0aff141414ff", "0a0a0aff141414ff", "0a0a0aff141414ff"),
    ("frame cut", "0a0a0aff141414ff", "0a0a0aff141414ff", "0a0a0aff141414ff"),
    ("frame with an odd filter", "0a0a0aff141414ff", "0a0a0aff141414ff", "0a0a0aff141414ff"),
    ("too few frames", "0a0a0aff141414ff", "0a0a0aff141414ff", "0a0a0aff141414ff"),
    ("too many frames", "0a0a0aff141414ff", "0a0a0aff141414ff", "0a0a0aff141414ff"),
    ("static alone", "00000000c7c7c780", "00000000c7c7c780", "0a0a0aff6e6e6eff"),
    ("first frame is small", "refused", "00000000c7c7c780", "0a0a0aff141414ff"),
    ("nothing in between", "0a0a0aff141414ff", "0a0a0aff141414ff", "0a0a0aff141414ff"),
    ("short frames", "0a0a0aff141414ff1e1e1eff282828ff", "0a0a0aff141414ff1e1e1eff282828ff", "0a0a0aff141414ff1e1e1eff282828ff"),
    ("short frames with alpha", "0a0a0aff141414801e1e1eff28282880", "0a0a0aff141414801e1e1eff28282880", "0a0a0aff141414801e1e1eff28282880"),
    ("short first frame", "323232ff3c3c3cff0000000000000000", "323232ff3c3c3cffffffffffffffffff", "323232ff3c3c3cff000000ff000000ff"),
    ("short interlaced frame", "000000000000000000000000000000000000000000000000c8c8c8ff00000000646464ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000", "000000000000000000000000000000000000000000000000c8c8c8ffc8c8c8ff646464ff646464ff00000000c8c8c8ff969696ff646464ff646464ff00000000c8c8c8ff969696ff646464ff646464ff00000000c8c8c8ff969696ff646464ff646464ff", "050505ff7d7d7dff414141ff848484ff191919ffb9b9b9ffc8c8c8ffc8c8c8ff646464ff646464ff696969ffc8c8c8ffc8c8c8ff646464ff646464ffcdcdcdffc8c8c8ffc8c8c8ff646464ff646464ff2d2d2dffc8c8c8ffc8c8c8ff646464ff646464ff"),
    ("odd static image", "000000000000000000000000000000000000000000000000c8c8c8ff00000000646464ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000", "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000", "050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff050505ff"),
    ("short behind a cleared one", "0a0a0aff141414ff1e1e1eff282828ff", "0a0a0aff141414ff1e1e1eff282828ff", "0a0a0aff141414ff1e1e1eff282828ff")]
  all.all fun (name, chromium, firefox, webkit) => shownIn .chromium name == chromium && shownIn .firefox name == firefox && shownIn .webkit name == webkit

#guard small_files_are_shown_as_by_each_browser

/-- spec 066 FR12, FR15: each browser plays these animations as it did, with the milliseconds of each frame: no frame is shorter than 11 of them in Firefox and WebKit, which take 100 then. Where a list is empty, `ImageDecoder` gave no frames, or colors that WebKit has multiplied by alpha twice. -/
def small_animations_are_played_as_by_each_browser : Bool :=
  let all : List (String × List (Nat × String) × List (Nat × String) × List (Nat × String)) :=
    [("animation", [(500, "0a0a0aff141414ff"), (30, "0a0a0aff6e6e6eff"), (0, "0000000000000000"), (1000, "0a0a0aff323232ff")], [(500, "0a0a0aff141414ff"), (30, "0a0a0aff6e6e6eff"), (100, "0000000000000000"), (1000, "0a0a0aff323232ff")], [(500, "0a0a0aff141414ff"), (30, "0a0a0aff6e6e6eff"), (100, "0000000000000000"), (1000, "0a0a0aff323232ff")]),
    ("too few frames", [(500, "0a0a0aff141414ff"), (30, "0a0a0aff6e6e6eff"), (0, "0000000000000000"), (1000, "0a0a0aff323232ff")], [], []),
    ("too many frames", [(500, "0a0a0aff141414ff"), (30, "0a0a0aff6e6e6eff")], [(500, "0a0a0aff141414ff"), (30, "0a0a0aff6e6e6eff")], [(500, "0a0a0aff141414ff"), (30, "0a0a0aff6e6e6eff")]),
    ("static alone", [(100, "00000000c7c7c780"), (100, "5a5a5a80949494a0")], [], [(100, "0a0a0aff6e6e6eff"), (100, "323232ff636363ff")]),
    ("first frame is small", [], [], [(500, "0a0a0aff141414ff"), (30, "0a0a0aff6e6e6eff"), (100, "0000000000000000"), (1000, "0a0a0aff323232ff")]),
    ("nothing in between", [(500, "0a0a0aff141414ff"), (30, "0a0a0aff6e6e6eff"), (0, "0a0a0aff00000000"), (1000, "00000000323232ff")], [(500, "0a0a0aff141414ff"), (30, "0a0a0aff6e6e6eff"), (100, "0a0a0aff00000000"), (1000, "00000000323232ff")], [(500, "0a0a0aff141414ff"), (30, "0a0a0aff6e6e6eff"), (100, "0a0a0aff00000000"), (1000, "00000000323232ff")]),
    ("short frames", [], [(500, "0a0a0aff141414ff1e1e1eff282828ff"), (500, "323232ff3c3c3cff0000000000000000"), (500, "323232ff3c3c3cff0000000000000000"), (500, "5a5a5aff636363ff0000000000000000")], [(500, "0a0a0aff141414ff1e1e1eff282828ff"), (500, "323232ff3c3c3cff000000ff000000ff"), (500, "323232ff000000ff000000ff000000ff"), (500, "5a5a5aff636363ff000000ff000000ff")]),
    ("short frames with alpha", [], [(500, "0a0a0aff141414801e1e1eff28282880"), (500, "323232ff3c3c3c800000000000000000"), (500, "323232ff3c3c3c800000000000000000"), (500, "5a5a5aff646464800000000000000000")], []),
    ("short first frame", [], [], [(500, "323232ff3c3c3cff000000ff000000ff"), (500, "323232ff000000ff000000ff000000ff"), (500, "5a5a5aff636363ff000000ff000000ff")]),
    ("short interlaced frame", [], [], [(500, "050505ff7d7d7dff414141ff848484ff191919ffb9b9b9ffc8c8c8ffc8c8c8ff646464ff646464ff696969ffc8c8c8ffc8c8c8ff646464ff646464ffcdcdcdffc8c8c8ffc8c8c8ff646464ff646464ff2d2d2dffc8c8c8ffc8c8c8ff646464ff646464ff")]),
    ("short behind a cleared one", [], [(500, "0a0a0aff141414ff1e1e1eff282828ff"), (500, "0a0a0aff323232ff3c3c3cff282828ff"), (500, "0a0a0aff464646ff3c3c3cff00000000")], [(500, "0a0a0aff141414ff1e1e1eff282828ff"), (500, "0a0a0aff323232ff3c3c3cff282828ff"), (500, "0a0a0aff464646ff000000ff282828ff")])]
  let isAs (profile : Profile) (name : String) (frames : List (Nat × String)) : Bool := frames.isEmpty || match (files.find? (·.1 = name)).bind fun file => Png.Browser.film? profile file.2 with
    | some film => film.frames.map (fun one => (one.milliseconds, (one.picture?.map hexOf).getD "")) == frames
    | none => false
  all.all fun (name, chromium, firefox, webkit) => isAs .chromium name chromium && isAs .firefox name firefox && isAs .webkit name webkit

#guard small_animations_are_played_as_by_each_browser

/-- spec 066 FR8, FR15: an interlaced file that is cut in its fourth pass: Chromium and WebKit show each pixel in all places that only later passes have. Firefox shows colors between those that it takes for final, which are those of a pass later than the one that is read. -/
def interlaced_pictures_that_are_cut_are_filled : Bool :=
  let rows (profile : Profile) : List (List Nat) := match (files.find? (·.1 = "interlaced")).bind fun file => Png.Browser.still? profile file.2 with
    | some p => (List.range 8).map fun y => (List.range 8).map fun x => ((p.pixels[8 * y + x]?.getD 0) &&& 255).toNat
    | none => []
  rows .chromium == [[0, 0, 30, 30, 60, 60, 90, 90], [0, 0, 30, 30, 60, 60, 90, 90], [0, 0, 30, 30, 60, 60, 90, 90], [0, 0, 30, 30, 60, 60, 90, 90], [64, 64, 94, 94, 124, 124, 154, 154], [64, 64, 94, 94, 124, 124, 154, 154], [64, 64, 94, 94, 124, 124, 154, 154], [64, 64, 94, 94, 124, 124, 154, 154]] && rows .webkit == rows .chromium &&
    rows .firefox == [[0, 0, 30, 30, 60, 60, 90, 90], [0, 15, 30, 45, 60, 75, 90, 90], [0, 15, 30, 45, 60, 75, 90, 90], [32, 47, 62, 77, 92, 107, 122, 122], [64, 79, 94, 109, 124, 139, 154, 154], [64, 79, 94, 109, 124, 139, 154, 154], [64, 79, 94, 109, 124, 139, 154, 154], [64, 79, 94, 109, 124, 139, 154, 154]]

#guard interlaced_pictures_that_are_cut_are_filled

end Images.PngBrowserTest
