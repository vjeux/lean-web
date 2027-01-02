import Codecs.H264.Held

/-!
# What a stream of H.264 has of all that limits are about

Limits are for vectors, bits, samples, macroblocks, bytes and decisions (§A.3, §E.2.1, §7.4.2.10), and a stream that stays below them says nothing of how these are counted. Another program counts them, too,
and the suite `codecs/held` compares the numbers as they are, before any limit is held to them: an exception that both had made would be one of them then. The program of the text gets counters for that,
under names that no text has; the library has none of them.
-/

namespace Codecs.Run.H264

open Codecs.Notation Codecs.H264

/-- The counters, each the number of something in the whole stream. -/
def sums : List String := [" pictures", " stand-ins", " macroblocks", " vectors", " bits", " samples", " small-pairs", " slices", " tops", " bottoms"]

/-- The counters that have the most of something. -/
def mosts : List String := [" vectors-of-one", " vectors-of-two", " left", " right", " up", " down", " bits-of-one", " samples-of-one", " macroblocks-of-a-slice"]

/-- What is kept of each picture: the bytes of its slices, its decisions, and whether it is a field. -/
def ofPictures : List String := [" bytes", " decisions", " fields"]

/-- The program of the text with these counters. -/
def counting (p : Program) : Program :=
  let v (name : String) : Expr := .name name
  let at_ (name : String) (at_ : Expr) : Expr := .at (v name) at_
  let call (name : String) (own : List Expr) : Expr := .call name own
  let more (name : String) (value : Expr) : Stmt := .assign (v name) .plus value
  let most (name : String) (value : Expr) : Stmt := .assign (v name) .is (call "Max" [v name, value])
  let only (condition : Expr) (all : List Stmt) : Stmt := .branch condition (.block all) .skip
  let two (a : Expr) (mark : Between) (b : Expr) : Expr := .paren (.between mark a b)
  let isNot (e : Expr) : Expr := .before .not (.paren e)
  let p : Program := (sums ++ mosts ++ [" before"]).foldl (fun p name => p.with name 0) p
  let p : Program := { p with shared := p.shared ++ ofPictures.map fun name => { name, levels := 1 } }
  -- The edges of a small block are known behind its last part (§A.3.3, units 9 to 12).
  let parts : Expr := call "NumSubMbPart" [at_ "sub_mb_type" (v "mbPartIdx")]
  let edge (n : Nat) : Expr := at_ "Rect_Of" (two (two (.num 4) .times (v "X")) .plus (.num n))
  let side (n : Nat) : Expr := two (two (edge (n + 1)) .minus (edge n)) .plus (.num 6)
  -- A vector of a list, in quarters of a sample of the frame: a field has half of the lines.
  let vector (list : Nat) (component : Nat) : Expr := .at (at_ "mvL" (.num list)) (.num component)
  let down (list : Nat) : Expr := two (vector list 1) .times (.paren (.choice (at_ "MbIsField" (v "CurrMbAddr")) (.num 2) (.num 1)))
  p |>.also "begin_picture" (after := [
      more " pictures" (.num 1), .assign (at_ " fields" (v " pictures")) .is (v "field_pic_flag"),
      only (isNot (two (v "field_pic_flag") .and (v "bottom_field_flag"))) [more " tops" (v "TopFieldOrderCnt")],
      only (isNot (two (v "field_pic_flag") .and (isNot (v "bottom_field_flag")))) [more " bottoms" (v "BottomFieldOrderCnt")]])
    |>.also "store_missing" (after := [more " stand-ins" (.num 1)])
    |>.also "begin_slice" (after := [more " slices" (.num 1)])
    |>.also "decode_macroblock" (before := [.assign (v " before") .is (v "Mvs_Before")]) (after := [
      more " macroblocks" (.num 1), more " vectors" (v "MvCnt"), most " vectors-of-one" (v "MvCnt"), most " vectors-of-two" (two (v "MvCnt") .plus (v " before")),
      most " macroblocks-of-a-slice" (v "Slice_Size")])
    |>.also "macroblock_layer" (after := [more " bits" (v "Bits_Of_Macroblock"), most " bits-of-one" (v "Bits_Of_Macroblock")])
    |>.also "sub_mb_pred" (after := [only (two (v "mb_type") .eq (v "B_8x8")) <| (List.range 4).map fun n =>
      only (call "has_small_pairs" [at_ "sub_mb_type" (.num n)]) [more " small-pairs" (.num 1)]])
    |>.also "process_8_4_1" (after := (List.range 2).map fun list => only (at_ "predFlagL" (.num list)) [
      most " left" (two (.num 0) .minus (vector list 0)), most " right" (vector list 0), most " up" (two (.num 0) .minus (down list)), most " down" (down list)])
    |>.also "process_8_4_2_2" (after := [only (two (call "HasSubTypes" [v "mb_type"]) .and (two (v "subMbPartIdx") .eq (two parts .minus (.num 1)))) [
      only (two parts .gt (.num 1)) [more " samples" (two (side 0) .times (side 2)), most " samples-of-one" (two (side 0) .times (side 2))]]])
    |>.also "process_8_7" (before := [.assign (at_ " bytes" (v " pictures")) .is (v "Vcl_Bytes"), .assign (at_ " decisions" (v " pictures")) .is (v "Bin_Count")])

/-- What the decoders of a stream have counted, one for each plane where these are coded apart, each number by its name: how many there are in the whole stream, and how many one has at the most. A
picture has the bytes and the decisions of all its planes, and each of them has all pictures. `decisions-beyond-…` is the most by which 96 times the decisions of a picture go beyond 1024 times its bytes
(§7.4.2.10, unit 4). -/
def countedBy (l : Linked) (own : List Notation.State) : List (String × Int) :=
  let of (name : String) : List Int := own.map fun s => (l.number name s).getD 0
  let most (name : String) : Int := (of name).foldl max 0
  let pictures (name : String) : List Int := (List.range (most " pictures").toNat).map fun n => (own.map fun s => max 0 ((l.array name s).number (n + 1 : Nat))).sum
  let all := (pictures " bytes").zip ((pictures " decisions").zip (pictures " fields"))
  let ofKind (isField : Bool) (value : Int × Int × Int → Int) : Int := ((all.filter fun p => (p.2.2 != 0) = isField).map value).foldl max 0
  let beyond (p : Int × Int × Int) : Int := 96 * p.2.1 - 1024 * p.1
  let bare (name : String) : String := (name.drop 1).toString
  -- Each plane has the same pictures, and macroblocks of its own.
  let isOfPictures (name : String) : Bool := [" pictures", " stand-ins", " tops", " bottoms"].contains name
  sums.map (fun name => (bare name, if isOfPictures name then (of name).headD 0 else (of name).sum)) ++ mosts.map (fun name => (bare name, most name)) ++
    [("bytes", (all.map (·.1)).sum), ("decisions", (all.map (·.2.1)).sum), ("bytes-of-a-frame", ofKind false (·.1)), ("bytes-of-a-field", ofKind true (·.1)),
      ("decisions-beyond-of-a-frame", ofKind false beyond), ("decisions-beyond-of-a-field", ofKind true beyond)]

end Codecs.Run.H264
