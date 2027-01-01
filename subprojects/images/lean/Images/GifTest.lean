import Images.Gif.Check
import Images.Gif.Dialogue

/-!
# GIF files, made and read again

Images through the encoder and the decoder, what a control does with them, texts, and files that break a rule.
-/

namespace Images.GifTest

open Images.Gif
open Images.Gen.Gif (ImageDescriptor GraphicControlExtension PlainTextExtension LogicalScreenDescriptor)

/-- A table whose colors are all different. -/
def table (size : Nat) : ColorTable := .ofFn fun i : Fin (entries size) => ⟨i.val, 255 - i.val, i.val * 7 % 256⟩

def screen (width height : Nat) (size : Nat := 1) : LogicalScreenDescriptor :=
  { logicalScreenWidth := width, logicalScreenHeight := height, globalColorTableFlag := true, colorResolution := 7, sortFlag := false, sizeOfGlobalColorTable := size, backgroundColorIndex := 0, pixelAspectRatio := 0 }

/-- An image without a table of its own, by the value of each pixel. -/
def image (left top width height : Nat) (value : (x y : Nat) → Nat) (isInterlaced : Bool := false) (size : Nat := 1) : Image :=
  let d : ImageDescriptor :=
    { imageLeftPosition := left, imageTopPosition := top, imageWidth := width, imageHeight := height, localColorTableFlag := false, interlaceFlag := isInterlaced, sortFlag := false, reserved := 0, sizeOfLocalColorTable := 0 }
  encoded d none (codeSizeFor (entries size)) ⟨.ofFn fun i : Fin (width * height) => (value (i.val % width) (i.val / width)).toUInt8⟩

def control (disposal : Nat := 0) (transparent : Option Nat := none) (delay : Nat := 0) (waits : Bool := false) : GraphicControlExtension :=
  { reserved := 0, disposalMethod := disposal, userInputFlag := waits, transparentColorFlag := transparent.isSome, delayTime := delay, transparentColorIndex := transparent.getD 0 }

def file (width height : Nat) (blocks : List Block) (size : Nat := 1) : Stream := { screen := screen width height size, colors := some (table size), blocks := blocks.toArray }

/-- Its bytes, and none when there is no such file. -/
def bytesOf (s : Stream) : ByteArray := s.write.getD .empty

/-- The indices that the frames of a file show, row by row, 9 where nothing is drawn. -/
def shown (s : Stream) (d : Decoder := {}) : Option (List (List Nat)) :=
  let index (color : Option Color) : Nat := match color with | none => 9 | some c => c.red
  (s.play d).toOption.map fun (p, _) => p.frames.toList.map (·.shown.pixels.toList.map index)

/-- spec 066 FR2: images of several sizes, with few and with many colors, in order and in four passes, come back from the bytes of their files, each labeled with 87a, and break no rule. -/
def images_come_back : Bool :=
  [(1, 1, 0), (5, 9, 1), (37, 19, 3), (70, 60, 7)].all fun (width, height, size) => [false, true].all fun isInterlaced =>
    let value (x y : Nat) : Nat := (x * x / 3 + y * (x % 7) + y / 2) % entries size
    let s := file width height [.image (image 0 0 width height value isInterlaced size)] size
    match read (bytesOf s) with
    | .ok r => r.isRight && r.stream.header.version = v87 && r.next = (bytesOf s).size &&
      shown r.stream = some [(List.range (width * height)).map fun k => value (k % width) (k / width)]
    | .error _ => false
#guard images_come_back

/-- spec 066 FR2: the rows of an image with 20 rows come as the example of appendix E shows them, and all of any number of rows come once. -/
def rows_come_in_four_passes : Bool :=
  rows 20 true = #[0, 8, 16, 4, 12, 2, 6, 10, 14, 18, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19] && rows 3 false = #[0, 1, 2] &&
    (List.range 30).all fun height => (rows height true).size = height && (List.range height).all (rows height true).contains
#guard rows_come_in_four_passes

/-- spec 066 FR2: a graphic stays, or its area gets the background or what was there before, and a value that is transparent leaves a pixel as it is. What a control says is only for the graphic behind it. -/
def graphics_are_disposed_of : Bool :=
  let first := Block.image (image 0 0 3 1 fun _ _ => 1)
  let second (disposal : Nat) := [Block.control (control disposal (some 2)), Block.image (image 1 0 2 1 fun x _ => 2 + x)]
  let third := Block.image (image 0 0 1 1 fun _ _ => 2)
  let after (disposal : Nat) : Option (List (List Nat)) := shown (file 3 1 ([first] ++ second disposal ++ [third]))
  let drawn := [[1, 1, 1], [1, 1, 3]]
  after 0 = some (drawn ++ [[2, 1, 3]]) && after 1 = after 0 && after 2 = some (drawn ++ [[2, 9, 9]]) && after 3 = some (drawn ++ [[2, 1, 1]]) && after 5 = after 0
#guard graphics_are_disposed_of

/-- spec 066 FR2: comments and applications stand between a control and its graphic and change nothing. A block that nobody knows changes nothing either, unless its label is one of those that draw: then the control was for that. -/
def blocks_are_passed_over : Bool :=
  let first := Block.image (image 0 0 2 1 fun _ _ => 1)
  let last := Block.image (image 0 0 2 1 fun x _ => 2 + x)
  let between (b : Block) : Option (List (List Nat)) := shown (file 2 1 [first, .control (control 0 (some 2)), b, last])
  let comment := Block.comment { commentData := packed "a comment".toUTF8 }
  let seen := some [[1, 1], [1, 3]]
  between comment = seen && between (.application { applicationIdentifier := "NETSCAPE".toUTF8, applAuthenticationCode := "2.0".toUTF8, applicationData := #[⟨#[1, 0, 0]⟩] }) = seen &&
    between (.other 0xF0 #[]) = seen && between (.other 0x20 #[]) = some [[1, 1], [2, 3]] && between (.other 0x3B #[]) = seen &&
    (file 2 1 [.control (control 0 none), comment, last]).isInOrder && !(file 2 1 [.control (control 0 none), .control (control 0 none), last]).isInOrder &&
    !(file 2 1 [last, .control (control 0 none)]).isInOrder
#guard blocks_are_passed_over

/-- spec 066 FR2, FR12: a decoder goes on at once, after the delay in hundredths of a second, or when the user does something, whichever comes first, and without a delay it waits for the user. -/
def frames_have_an_end : Bool :=
  let frame (delay : Nat) (waitsForUser : Bool) : Frame := { shown := .start 1 1, delay, waitsForUser }
  (frame 0 false).end? none = some 0 && (frame 50 false).end? (some (1 / 10)) = some (1 / 2) && (frame 50 true).end? (some (1 / 10)) = some (1 / 10) && (frame 50 true).end? (some 3) = some (1 / 2) &&
    (frame 0 true).end? none = none && (frame 0 true).end? (some 7) = some 7
#guard frames_have_an_end

/-- spec 066 FR2: an image takes its own table, or that of its file, or that of the file before, or the one of the decoder, which begins with black and white. -/
def tables_go_from_file_to_file : Bool :=
  let own : ColorTable := #[⟨7, 0, 0⟩, ⟨8, 0, 0⟩]
  let plain := image 0 0 2 1 fun x _ => x
  let withOwn := { plain with colors := some own, descriptor := { plain.descriptor with localColorTableFlag := true } }
  let bare (b : Image) : Stream := { file 2 1 [.image b] with colors := none, screen := { screen 2 1 with globalColorTableFlag := false } }
  match (file 2 1 []).play with
  | .ok (_, d) => shown (bare plain) d = some [[0, 1]] && shown (bare plain) = some [[0, 255]] && shown (bare withOwn) d = some [[7, 8]] && shown (file 2 1 [.image withOwn, .image plain]) = some [[7, 8], [0, 1]]
  | .error _ => false
#guard tables_go_from_file_to_file

/-- spec 066 FR2: a text has a letter in each whole cell from the left to the right and then down, in two colors, up to its end or to that of the grid, and a byte that is no letter is a space. -/
def texts_are_drawn_in_cells : Bool :=
  let text (letters : List UInt8) (width : Nat := 5) : PlainTextExtension :=
    { textGridLeftPosition := 1, textGridTopPosition := 0, textGridWidth := width, textGridHeight := 2, characterCellWidth := 2, characterCellHeight := 1, textForegroundColorIndex := 2, textBackgroundColorIndex := 1, plainTextData := packed ⟨letters.toArray⟩ }
  -- The letter A covers the left half of its cell, and a space nothing.
  let d : Decoder := { font := fun letter _ _ x _ => letter = 0x41 && x = 0 }
  shown (file 6 2 [.text (text [0x41, 7, 0x41])]) d = some [[9, 2, 1, 1, 1, 9, 9, 2, 1, 9, 9, 9]] &&
    shown (file 6 2 [.text (text [0x41, 0x41, 0x41, 0x41, 0x41])]) d = some [[9, 2, 1, 2, 1, 9, 9, 2, 1, 2, 1, 9]] &&
    (Block.text (text [0x41])).problems (file 6 2 []) = [.grid] && (Block.text (text [0x41, 7] 4)).problems (file 6 2 []) = [.letters]
#guard texts_are_drawn_in_cells

/-- spec 066 FR2, FR9: a file without its end shows what there is of it, and one with something else in the place of a block ends there. -/
def files_can_be_cut : Bool :=
  let whole := bytesOf (file 4 4 [.image (image 0 0 4 4 fun x y => (x + y) % 4)])
  let cut (size : Nat) : Option (Option Stop × Nat) := (read (whole.extract 0 size)).toOption.map fun r => (r.stopped, (r.stream.blocks.toList.map fun | .image x => x.values.output.size | _ => 0).sum)
  cut whole.size = some (none, 16) && cut (whole.size - 1) = some (some .end, 16) && (match cut (whole.size - 5) with | some (some .end, n) => 0 < n && n < 16 | _ => false) && cut 25 = some (some .end, 0) &&
    (match read (whole.extract 0 12) with | .error .beginning => true | _ => false) && (match read "GIB89a".toUTF8 with | .error .signature => true | _ => false) &&
    ((read (whole.extract 0 25 ++ ⟨#[0x99]⟩)).toOption.map (·.problems) = some [.stopped (.block 0x99)])
#guard files_can_be_cut

/-- spec 066 FR2: what an image, a control and a file break of the rules is said by its name. -/
def files_break_rules : Bool :=
  let problems (s : Stream) (version : ByteArray := v89) : List Problem := ((read (Stream.layout.write { s with header := { version } })).toOption.map (·.problems)).getD [.order]
  let one := image 0 0 2 1 fun x _ => x
  let descriptor (change : ImageDescriptor → ImageDescriptor) : Stream := file 2 1 [.image { one with descriptor := change one.descriptor }]
  problems (file 2 1 [.image one]) = [] && problems (descriptor fun d => { d with reserved := 2 }) = [.reserved] && problems (descriptor fun d => { d with imageLeftPosition := 1 }) = [.outside] &&
    problems (descriptor fun d => { d with sizeOfLocalColorTable := 3 }) = [.tableSize] && problems (descriptor fun d => { d with imageHeight := 2 }) = [.outside, .codes none] &&
    problems (file 2 1 [.image (image 0 0 2 1 fun x _ => 3 * x)] 0) = [.index] && problems (file 2 1 [.control (control 0 none 0 true), .image one]) = [.waits] &&
    problems (file 2 1 [.control (control 6), .image one]) = [.reserved] && problems (file 2 1 [.control (control), .image one]) v87 = [.version] &&
    problems { file 2 1 [.image one] with screen := { screen 2 1 with backgroundColorIndex := 4 } } = [.background] && problems (file 2 1 [.other 3 #[]]) = [.unknown 3]
#guard files_break_rules

/-- spec 066 FR2: the version of a file is the earliest one that has its blocks and its fields, and of two files that are put together the later one counts. The years go on behind 99 with 00. -/
def versions_have_an_order : Bool :=
  let one := Block.image (image 0 0 2 1 fun x _ => x)
  (file 2 1 [one]).version = v87 && (file 2 1 [.control (control), one]).version = v89 && { file 2 1 [one] with screen := { screen 2 1 with pixelAspectRatio := 49 } }.version = v89 &&
    isLater v89 v87 && !isLater v87 v89 && isLater "00a".toUTF8 "99z".toUTF8 && isLater "86a".toUTF8 "00a".toUTF8 && isLater "89b".toUTF8 v89 &&
    aspectRatio 0 = none && aspectRatio 49 = some 1 && aspectRatio 1 = some (1 / 4)
#guard versions_have_an_order

/-- spec 066 FR2: two files are one with the blocks of both, the later version also when no block needs it, a screen for both, and the same colors: an image takes the table of its file with it, and a text of the second file
needs its two colors at their places in the first one. -/
def files_are_put_together : Bool :=
  let one := Block.image (image 0 0 2 1 fun x _ => x)
  let text (color : Nat) : Block := .text
    { textGridLeftPosition := 0, textGridTopPosition := 0, textGridWidth := 1, textGridHeight := 1, characterCellWidth := 1, characterCellHeight := 1, textForegroundColorIndex := 0, textBackgroundColorIndex := color, plainTextData := packed "a".toUTF8 }
  let other (blocks : List Block) : Stream := { file 5 1 blocks with colors := some #[⟨0, 255, 0⟩, ⟨102, 0, 0⟩, ⟨103, 0, 0⟩, ⟨104, 0, 0⟩] }
  let later (s : Stream) : Stream := { s with header := { version := v89 } }
  let version (s : Option Stream) : Option ByteArray := (s.bind (·.write)).bind fun data => (read data).toOption.map (·.stream.header.version)
  let seen (s : Option Stream) : Option (List (List Nat)) := s.bind shown
  version ((later (file 2 1 [one])).append (file 5 1 [one])) = some v89 && version ((file 2 1 [one]).append (later (file 5 1 [one]))) = some v89 && version ((file 2 1 [one]).append (file 5 1 [one])) = some v87 &&
    seen ((file 2 1 [one]).append (other [one])) = some [[0, 1, 9, 9, 9], [0, 102, 9, 9, 9]] && seen ((file 2 1 [one]).append (file 5 1 [text 2])) = some [[0, 1, 9, 9, 9], [2, 1, 9, 9, 9]] &&
    ((file 2 1 [one]).append (other [text 1])).isNone && ((file 2 1 [one]).append (other [.text { textOf (text 9) with textForegroundColorIndex := 9 }])).isSome
where
  textOf : Block → PlainTextExtension | .text t => t | _ => default
#guard files_are_put_together

/-- spec 066 FR2: a file that is written says which tables it has and how large they are, has no reserved bit and no background without a table, and there is none when a number is too large for its field. An image has a
code size for all of its values. -/
def an_encoder_says_what_there_is : Bool :=
  let one := image 0 0 2 1 fun x _ => x
  let noted (reserved : Nat) (colors : Option ColorTable) : Image := encoded { one.descriptor with reserved } colors 2 ⟨#[0, 5]⟩
  let own : ColorTable := table 1 ++ #[⟨7, 7, 7⟩, ⟨9, 9, 9⟩]
  let s : Stream := { file 2 1 [.control { control with reserved := 5 }, .image { one with descriptor := { one.descriptor with reserved := 3 } }] with colors := none, screen := { screen 2 1 with backgroundColorIndex := 3 } }
  let back (s : Stream) : Option (List Problem × Stream) := (s.write.bind fun data => (read data).toOption).map fun r => (r.problems, r.stream)
  ((back s).map (·.1)) = some [] && ((back s).map (·.2.screen.globalColorTableFlag)) = some false &&
    (noted 3 (some own)).descriptor = { one.descriptor with localColorTableFlag := true, sizeOfLocalColorTable := 2 } && ((noted 3 (some own)).colors.map (·.toList.drop 4)) = some [⟨7, 7, 7⟩, ⟨9, 9, 9⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩] &&
    ((back { file 2 1 [.image (noted 0 (some own))] with colors := some (table 0 ++ #[⟨1, 2, 3⟩]) }).map fun (problems, s) => (problems, s.screen.sizeOfGlobalColorTable, (s.colors.map (·.size)))) = some ([], 1, some 4) &&
    (noted 0 none).codeSize = 3 && (noted 0 none).values.output = ⟨#[0, 5]⟩ &&
    (file 65536 1 []).write = none && (file 65535 1 []).write.isSome && (file 1 1 [.comment { commentData := #[.empty] }]).write = none
#guard an_encoder_says_what_there_is

/-- spec 066 FR2: End of Information is the last code of an image, and what follows it, in its sub-block or in one more, breaks a rule. So does a color of a text that its table doesn't have. -/
def nothing_follows_the_end : Bool :=
  let one := image 0 0 2 1 fun x _ => x
  let data := joined one.codes
  let problems (codes : Array ByteArray) : List Problem := (Block.image { one with codes }).problems (file 2 1 [])
  let many := encoded { one.descriptor with imageWidth := 100, imageHeight := 100 } none 2 ⟨.replicate 10000 0⟩
  let text (color : Nat) : Block := .text
    { textGridLeftPosition := 0, textGridTopPosition := 0, textGridWidth := 1, textGridHeight := 1, characterCellWidth := 1, characterCellHeight := 1, textForegroundColorIndex := 0, textBackgroundColorIndex := color, plainTextData := packed "a".toUTF8 }
  problems one.codes = [] && problems #[data ++ ⟨#[1, 2, 3]⟩] = [.behind] && problems #[data, ⟨#[0]⟩] = [.behind] && problems many.codes = [.codes none] &&
    (text 3).problems (file 2 1 []) = [] && (text 200).problems (file 2 1 []) = [.index]
#guard nothing_follows_the_end

/-- spec 066 FR2: the answer that appendix G shows is read and written, and a file goes behind the sequence that says where it is to be shown, without its comments unless they are asked for. -/
def terminals_are_asked : Bool :=
  let answer := Images.Gen.Gif.answer
  let own := Dialogue.Capabilities.read? answer
  let sizes := own.map fun c => c.devices.map fun d => (d.isPrinter, d.width, d.height, d.colorBits, d.colorResolution)
  let noted := file 1 1 [.comment { commentData := packed "a comment".toUTF8 }]
  own.map (·.write) = some answer && own.map (·.corrects) = some true && sizes = some [(false, 320, 200, 4, 0), (false, 640, 200, 2, 2), (false, 640, 350, 4, 2)] &&
    (match (Dialogue.sent true noted).bind Dialogue.Order.read? with | some (.show_ true data) => some data = (file 1 1 []).write | _ => false) &&
    (match (Dialogue.sent false noted true).bind Dialogue.Order.read? with | some (.show_ false data) => some data = noted.write | _ => false) &&
    (match Dialogue.Order.read? Images.Gen.Gif.enquiry with | some .enquiry => true | _ => false) && (Dialogue.Capabilities.read? "#87a;2\r").isNone &&
    (Dialogue.Capabilities.read? "#87a;1;0,320,200,4,0\r").isSome && (Dialogue.Capabilities.read? "#87a;1;0,3_2,200,4,0\r").isNone && (Dialogue.Capabilities.read? "#87a;1;0,,200,4,0\r").isNone
#guard terminals_are_asked

/-- spec 066 FR2, FR12: how often a file is played is what the last extension of Netscape or of the makers of ANIMEXTS says, whose sub-block has 3 bytes and begins with 1. Another application's, another sub-block and another size say nothing. -/
def files_say_how_often_they_are_played : Bool :=
  let first := Block.image (image 0 0 1 1 fun _ _ => 1)
  let app (name code : String) (data : List (List UInt8)) : Block := .application { applicationIdentifier := name.toUTF8, applAuthenticationCode := code.toUTF8, applicationData := (data.map fun own => ⟨own.toArray⟩).toArray }
  let of (blocks : List Block) : Option Nat := match read (bytesOf (file 1 1 (first :: blocks))) with | .ok r => r.stream.repetitions | .error _ => some 99
  of [] = none && of [app "NETSCAPE" "2.0" [[1, 2, 1]]] = some 258 && of [app "ANIMEXTS" "1.0" [[1, 0, 0]]] = some 0 && of [app "NETSCAPE" "2.0" [[1, 2, 0], [2, 9, 9, 9, 9]], first, app "ANIMEXTS" "1.0" [[1, 7, 0]], first] = some 7 &&
    of [app "NETSCAPE" "2.1" [[1, 2, 0]]] = none && of [app "NETSCAPE" "2.0" [[2, 2, 0], [1, 2], [1, 2, 0, 0], [0, 1, 0]]] = none
#guard files_say_how_often_they_are_played

end Images.GifTest
