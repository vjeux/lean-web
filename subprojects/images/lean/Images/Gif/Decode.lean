import Compression.Lzw.Expand
import Images.Gif.Stream
import Images.Limits

/-!
# What a GIF file shows (GIF89a §8, §11, §12, §18 to §25, appendices C to E)

`read` takes a file apart into its blocks, also one that breaks a rule or has no end. `Stream.play` draws its images and texts one after the other on the screen, each with what the control in front of it says, and
gives the screen after each of them, with how long it stays.

A decoder keeps the last Global Color Table for the next file, so `Decoder` goes from one file to the next (§11).
-/

namespace Images.Gif

open Raster
open Images.Gen.Gif (GraphicControlExtension PlainTextExtension LogicalScreenDescriptor passes extensionIntroducer)

/-! ## Reading -/

/-- Why reading ended before the trailer. -/
inductive Stop where
  /-- The file does not begin with the signature. -/
  | signature
  /-- It ends inside of the header, the logical screen or its color table. -/
  | beginning
  /-- It ends behind these, before the trailer or inside of a block. -/
  | end
  /-- A block begins with another byte than any block does. -/
  | block (first : Nat)
deriving Repr, DecidableEq

/-- A file as far as it could be read. -/
structure Reading where
  stream : Stream
  /-- Where what follows the trailer begins, or the place where reading stopped. -/
  next : Nat
  stopped : Option Stop := none
  /-- The labels of extensions that have another form than theirs. Their sub-blocks are `Block.other`. -/
  misshapen : Array Nat := #[]
deriving Repr, Inhabited

/-- An image whose codes end with the file: all of them that are there. -/
def cutImage? (data : ByteArray) (i : Nat) : Option Image := do
  let (descriptor, i) ← Images.Gen.Gif.ImageDescriptor.layout.read data i data.size
  let (colors, i) ← (tableIf descriptor.localColorTableFlag descriptor.sizeOfLocalColorTable).read data i data.size
  let (codeSize, i) ← (Layout.number 1).read data i data.size
  return { descriptor, colors, codeSize, codes := partialBlocks data i }

/-- The blocks from byte `i` on. An extension that has another form than its label says is taken by its sub-blocks: a decoder does what it can (§17). -/
def readBlocks (data : ByteArray) : (fuel i : Nat) → Array Block → Array Nat → Array Block × Nat × Option Stop × Array Nat
  | 0, i, out, misshapen => (out, i, some .end, misshapen)
  | fuel + 1, i, out, misshapen =>
    if data.size ≤ i then (out, i, some .end, misshapen)
    else
      let first := data[i]!.toNat
      if first = labelOf .trailer then (out, i + 1, none, misshapen)
      else match Block.layout.read data i data.size with
        | some (block, j) => readBlocks data fuel j (out.push block) misshapen
        | none =>
          if first = labelOf .imageDescriptor then (match cutImage? data (i + 1) with | some image => out.push (.image image) | none => out, data.size, some .end, misshapen)
          else if first ≠ extensionIntroducer then (out, i, some (.block first), misshapen)
          else
            let label := (data[i + 1]?.getD 0).toNat
            match if i + 1 < data.size then subBlocks.read data (i + 2) data.size else none with
            | some (blocks, j) => readBlocks data fuel j (out.push (.other label blocks)) (misshapen.push label)
            | none => (out, data.size, some .end, misshapen)

/-- A file from byte `i` on. -/
def read (data : ByteArray) (i : Nat := 0) : Except Stop Reading := do
  let size := data.size
  let signature := Images.Gen.Gif.signature.toUTF8
  if data.extract i (i + signature.size) ≠ signature then throw .signature
  let some (header, j) := Images.Gen.Gif.Header.layout.read data i size | throw .beginning
  let some (screen, j) := LogicalScreenDescriptor.layout.read data j size | throw .beginning
  let some (colors, j) := (tableIf screen.globalColorTableFlag screen.sizeOfGlobalColorTable).read data j size | throw .beginning
  let (blocks, next, stopped, misshapen) := readBlocks data (size - j + 1) j #[] #[]
  return { stream := { header, screen, colors, blocks }, next, stopped, misshapen }

/-! ## The screen -/

/-- The logical screen: row by row what is drawn at each pixel, the leftmost one of the top row first. Where nothing is drawn, or was taken away, it has its background. -/
structure Screen where
  width : Nat
  height : Nat
  pixels : Array (Option Color)
deriving Repr, Inhabited

def Screen.start (width height : Nat) : Screen := ⟨width, height, .replicate (width * height) none⟩

/-- Draw a color, if the pixel is on the screen. -/
@[inline] def Screen.put (s : Screen) (x y : Nat) (color : Option Color) : Screen :=
  if x < s.width && y < s.height then { s with pixels := s.pixels.set! (y * s.width + x) color } else s

@[inline] def Screen.at_ (s : Screen) (x y : Nat) : Option Color := if x < s.width && y < s.height then s.pixels[y * s.width + x]! else none

/-- The background color: that of the Global Color Table by its index, and none in a file that has no such table, whose index means nothing (§18). -/
def Stream.background (s : Stream) : Option Color := s.colors.bind fun colors => colors[s.screen.backgroundColorIndex]?

/-- What one sees at a pixel: what is drawn there, or the background color (§18). -/
def Screen.color (s : Screen) (background : Option Color) (x y : Nat) : Option Color := (s.at_ x y).or background

/-- The width of a pixel over its height in the original, by the number that the logical screen says, from 1/4 to 4. 0 says nothing (§18). -/
def aspectRatio (number : Nat) : Option Rat := if number = 0 then none else some (((number : Rat) + 15) / 64)

/-! ## Images -/

/-- Which rows of an image come one after the other: all of them from the top, or those of the four passes (appendix E). -/
def rows (height : Nat) (isInterlaced : Bool) : Array Nat :=
  if isInterlaced then passes.toArray.flatMap fun (first, step) => .ofFn fun k : Fin ((height - first + step - 1) / step) => first + step * k.val
  else .range height

/-- The values of an image, one for each pixel, from the left to the right in each row, and what is wrong with its codes (§22, appendix F). Those behind the last pixel are not looked at. -/
def Image.values (image : Image) : Compression.Decoded Compression.Lzw.Error :=
  Compression.Lzw.decode image.codeSize (joined image.codes) {} .standard #[] (some (image.descriptor.imageWidth * image.descriptor.imageHeight))

/-- Draw a pixel by a value: that of the transparent index leaves it as it is (§23), and so does one that has no color. -/
@[inline] def Screen.draw (s : Screen) (colors : Array (Option Color)) (transparent : Option Nat) (x y value : Nat) : Screen :=
  if transparent == some value then s else match colors[value]? with
    | some color => s.put x y color
    | none => s

/-- Draw an image with the colors of a table, its first pixel in the column and the row of the screen that its descriptor says (§20). What is outside of the screen is not there. -/
def Image.draw (image : Image) (table : ColorTable) (transparent : Option Nat) (s : Screen) : Screen :=
  let d := image.descriptor
  let values := image.values.output
  let colors := table.map some
  let rows := rows d.imageHeight d.interlaceFlag
  Nat.fold (if d.imageWidth = 0 then 0 else (values.size + d.imageWidth - 1) / d.imageWidth) (init := s) fun k _ s =>
    let y := d.imageTopPosition + rows[k]!
    Nat.fold (min d.imageWidth (values.size - k * d.imageWidth)) (init := s) fun x _ s => s.draw colors transparent (d.imageLeftPosition + x) y values[k * d.imageWidth + x]!.toNat

/-! ## Texts -/

/-- A font: of a letter by its number, in a cell of a width and a height, whether it covers the pixel in a column and a row. Which one is taken, and in which size, is up to the decoder (§25). -/
abbrev Font := (letter width height x y : Nat) → Bool

/-- The letter that is shown for a byte: a space for what is none (§25). -/
def letterOf (byte : UInt8) : Nat := if byte < 0x20 || 0xF7 < byte then 0x20 else byte.toNat

/-- How many whole cells a grid has beside each other and below each other. A part of a cell is none (§25). -/
def cells (t : PlainTextExtension) : Nat × Nat := (t.textGridWidth / t.characterCellWidth, t.textGridHeight / t.characterCellHeight)

/-- Draw a text: a letter in each cell, from the upper left one to the right and then down, until there are no more letters or no more cells. A pixel that the letter covers has the one color, and the others of its
cell the other one (§25). -/
def drawText (t : PlainTextExtension) (font : Font) (table : ColorTable) (transparent : Option Nat) (s : Screen) : Screen :=
  let letters := joined t.plainTextData
  let (across, down) := cells t
  let (width, height) := (t.characterCellWidth, t.characterCellHeight)
  let colors := table.map some
  Nat.fold (min letters.size (across * down)) (init := s) fun k _ s =>
    let (left, top) := (t.textGridLeftPosition + k % across * width, t.textGridTopPosition + k / across * height)
    let letter := letterOf letters[k]!
    Nat.fold height (init := s) fun y _ s => Nat.fold width (init := s) fun x _ s =>
      s.draw colors transparent (left + x) (top + y) (if font letter width height x y then t.textForegroundColorIndex else t.textBackgroundColorIndex)

/-! ## One after the other -/

/-- What happens to a graphic after it was shown (§23). -/
inductive Disposal where
  /-- The file does not say it. The graphic stays, for a decoder has to do nothing. -/
  | unspecified
  | keep
  /-- Its area gets the background color. -/
  | background
  /-- Its area gets what was there before it. -/
  | previous
deriving Repr, DecidableEq, Inhabited

/-- The one with a number. The others are not defined (§23). -/
def Disposal.of? : Nat → Option Disposal
  | 0 => some .unspecified
  | 1 => some .keep
  | 2 => some .background
  | 3 => some .previous
  | _ => none

/-- A part of the screen: its left column, its top row, how many columns and how many rows. -/
structure Area where
  (left top width height : Nat)
deriving Repr, DecidableEq, Inhabited

/-- Something that is drawn: an image or a text. -/
inductive Graphic where
  | image (own : Image)
  | text (own : PlainTextExtension)
deriving Repr, Inhabited

/-- The area that it uses: all of an image, and the cells of a text. -/
def Graphic.area : Graphic → Area
  | .image x => ⟨x.descriptor.imageLeftPosition, x.descriptor.imageTopPosition, x.descriptor.imageWidth, x.descriptor.imageHeight⟩
  | .text t => ⟨t.textGridLeftPosition, t.textGridTopPosition, (cells t).1 * t.characterCellWidth, (cells t).2 * t.characterCellHeight⟩

/-- An area with what another screen has there, or with the background. -/
def Screen.restored (s : Screen) (area : Area) (from_ : Option Screen) : Screen :=
  Nat.fold (min area.height (s.height - area.top)) (init := s) fun y _ s => Nat.fold (min area.width (s.width - area.left)) (init := s) fun x _ s =>
    s.put (area.left + x) (area.top + y) (from_.bind (·.at_ (area.left + x) (area.top + y)))

/-- What a decoder has from one file to the next, and what it decides itself. -/
structure Decoder where
  /-- The last Global Color Table, which holds for a file without one (§11). -/
  saved : Option ColorTable := none
  /-- The table for a graphic that has none at all: black and white first, and then grays (§11). -/
  own : ColorTable := #[⟨0, 0, 0⟩, ⟨255, 255, 255⟩] ++ Array.ofFn fun i : Fin 254 => ⟨i.val + 1, i.val + 1, i.val + 1⟩
  font : Font := fun _ _ _ _ _ => false

/-- The table that a graphic has its colors from, the active one: an image's own, or else that of the file, of a file before it, or of the decoder (§11, §21, appendix C). -/
def Decoder.active (d : Decoder) (file : Option ColorTable) (graphic : Graphic) : ColorTable :=
  let local_ := match graphic with | .image x => x.colors | .text _ => none
  ((local_.or file).or d.saved).getD d.own

/-- The index that is transparent, if the control in front of a graphic says one (§23). -/
def transparentIndex (control : Option GraphicControlExtension) : Option Nat := control.bind fun c => if c.transparentColorFlag then some c.transparentColorIndex else none

/-- The screen after a graphic, and how long it stays. -/
structure Frame where
  shown : Screen
  /-- For how many hundredths of a second, from the moment at which it is drawn, and 0 for no time at all (§23). -/
  delay : Nat
  waitsForUser : Bool
deriving Repr, Inhabited

/-- When a decoder goes on after it has drawn a frame, in seconds, if the user does something at the time `input`: at once or after the delay, or when the user does it, whichever comes first. Without a delay it waits for the user
as long as it takes (§23). -/
def Frame.end? (f : Frame) (input : Option Rat) : Option Rat :=
  let delay : Rat := (f.delay : Rat) / 100
  if !f.waitsForUser then some delay
  else if f.delay = 0 then input
  else some (match input with | some at_ => min at_ delay | none => delay)

/-- What a file is while it's drawn. -/
structure Play where
  screen : Screen
  /-- The control for the next graphic. -/
  control : Option GraphicControlExtension := none
  frames : Array Frame := #[]
deriving Inhabited

/-- Draw a graphic, show the screen, and do with it what the control says (§8, §23). A control is only for the graphic behind it. -/
def Play.graphic (p : Play) (d : Decoder) (file : Option ColorTable) (graphic : Graphic) : Play :=
  let transparent := transparentIndex p.control
  let table := d.active file graphic
  let before := p.screen
  let drawn := match graphic with
    | .image x => x.draw table transparent before
    | .text t => drawText t d.font table transparent before
  let frame := { shown := drawn, delay := (p.control.map (·.delayTime)).getD 0, waitsForUser := p.control.any (·.userInputFlag) }
  let after := match (p.control.map (·.disposalMethod)).bind Disposal.of? with
    | some .background => drawn.restored graphic.area none
    | some .previous => drawn.restored graphic.area (some before)
    | _ => drawn
  { screen := after, frames := p.frames.push frame }

/-- The next block. One for a special purpose changes nothing, not even what a control is for. A block that nobody knows and that draws something, by its label, ends what the control in front of it is for (§12). -/
def Play.block (p : Play) (d : Decoder) (file : Option ColorTable) (b : Block) : Play := match b with
  | .image x => p.graphic d file (.image x)
  | .text t => p.graphic d file (.text t)
  | .control c => { p with control := some c }
  | _ => if b.kind = .graphicRendering then { p with control := none } else p

/-- A file from its first block to its last one, on a screen without anything (§8), or the limit that the screen is beyond. The decoder that comes back has the table of this file. -/
def Stream.play (s : Stream) (d : Decoder := {}) (limits : Limits := {}) : Except Limit (Play × Decoder) :=
  let (width, height) := (s.screen.logicalScreenWidth, s.screen.logicalScreenHeight)
  match limits.beyond? width height with
  | some which => .error which
  | none => .ok (s.blocks.foldl (fun p b => p.block d s.colors b) { screen := .start width height }, { d with saved := s.colors.or d.saved })

/-! ## How often -/

/-- Whose extension says how often a file is played: an application's identifier and its authentication code, one behind the other. GIF89a has nothing of this (§26). Netscape's browser began with it under the first name, and all
browsers of today take both (`docs/open-points.md`). -/
def loopers : List ByteArray := ["NETSCAPE2.0".toUTF8, "ANIMEXTS1.0".toUTF8]

/-- How many times a file is played again when all of its frames have been there, and 0 for without an end, by the last of these extensions: in a sub-block of 3 bytes, of which the first one is 1 and the others are the number, the
lower one in front. None for a file that is played once. -/
def Stream.repetitions (s : Stream) : Option Nat := s.blocks.foldl (init := none) fun known block => match block with
  | .application a =>
    if loopers.contains (a.applicationIdentifier ++ a.applAuthenticationCode) then
      a.applicationData.foldl (init := known) fun known own => if own.size = 3 && own[0]? = some 1 then some (littleEndian own 1 2) else known
    else known
  | _ => known

end Images.Gif
