import Raster.Sdl

/-!
# Tests of reading by classes

Each class here is made up, and has what the language allows: its values are read from bytes, and the same bytes are written from them.
-/

namespace Raster.Sdl.Test

open Raster Raster.Sdl

def u (width : Nat) (name : String) (value : Option Expression := none) : Member := .field { kind := .unsigned (.number width), name, value }
def n (own : Nat) : Expression := .number own
def v (own : String) : Expression := .name own

/-- What a class says of bytes. -/
def read (class_ : Class) (data : List UInt8) (known : Known := {}) (others : List Class := []) (outside : Outside := {}) : Option Fields :=
  class_.read (.of (class_ :: others) outside) ⟨data.toArray⟩ 0 data.length known

/-- Whether it says this of them, and gives them back for it. -/
def is (class_ : Class) (data : List UInt8) (expected : Fields) (known : Known := {}) (others : List Class := []) (outside : Outside := {}) : Bool :=
  match read class_ data known others outside with
  | none => false
  | some fields => sameFields fields expected && ((class_.write (.of (class_ :: others) outside) fields known).map (·.toList)) == some data

def num (own : Int) : Value := .number own
def bytes (own : List UInt8) : Value := .bytes ⟨own.toArray⟩

/-- spec 066 FR5: fields over the ends of bytes, the most significant bit first, signed ones, and a value that has to be there. -/
def fields_are_bits : Bool :=
  let lid : Class := { name := "Lid", body := [u 2 "a", u 6 "b", .field { kind := .signed (n 12), name := "c" }, u 4 "d" (some (n 5))] }
  is lid [0x9F, 0xFF, 0xE5] [("a", num 2), ("b", num 31), ("c", num (-2)), ("d", num 5)] && is lid [0x1F, 0x7F, 0xF5] [("a", num 0), ("b", num 31), ("c", num 2047), ("d", num 5)] &&
  (read lid [0x9F, 0xFF, 0xE4]).isNone && (read lid [0x9F, 0xFF]).isNone && (read lid [0x9F, 0xFF, 0xE5, 7]).isSome

/-- spec 066 FR5: text ends at a zero byte, an array of bytes with its count or at the end, and one of other numbers is a list. -/
def arrays_have_their_ends : Bool :=
  let lid : Class := { name := "Lid", body := [u 8 "count", .field { kind := .unsigned (n 16), name := "own", size := some (some (v "count")) }, .field { kind := .text "utf8string", name := "name" },
    .field { kind := .unsigned (n 8), name := "rest", size := some none }] }
  is lid [2, 1, 0, 0, 7, 65, 66, 0, 9, 8] [("count", num 2), ("own", .list [num 256, num 7]), ("name", bytes [65, 66]), ("rest", bytes [9, 8])] &&
  is lid [0, 0] [("count", num 0), ("own", .list []), ("name", bytes []), ("rest", bytes [])] && (read lid [1, 0, 7, 65, 66]).isNone && (read lid [3, 1, 0, 0, 7]).isNone

/-- spec 068 FR1 (ISO/IEC 14496-12, 4.2.1): a string of characters with 16 bits begins with a byte order mark and ends with two zeros, which are one character and not parts of two. Only a `utfstring`
can be one. Without the mark, and without its end, it is what it was. -/
def wide_strings_end_with_two_zeros : Bool :=
  let lid (type : String) : Class := { name := "Lid", body := [.field { kind := .text type, name := "name" }, u 8 "end"] }
  let wide : List UInt8 := [0xFE, 0xFF, 0, 65, 1, 0, 0, 66, 0, 0, 7]
  is (lid "utfstring") wide [("name", bytes (wide.take 8)), ("end", num 7)] && is (lid "utfstring") [0xFF, 0xFE, 65, 0, 0, 0, 7] [("name", bytes [0xFF, 0xFE, 65, 0]), ("end", num 7)] &&
  is (lid "utf8string") (wide.take 4) [("name", bytes [0xFE, 0xFF]), ("end", num 65)] && is (lid "utfstring") [65, 0, 7] [("name", bytes [65]), ("end", num 7)] && is (lid "utfstring") [0, 7] [("name", bytes []), ("end", num 7)] &&
  (read (lid "utfstring") [0xFE, 0xFF, 0, 65, 0, 7]).isNone && (read (lid "utfstring") [0xFE, 0xFF, 0]).isNone

/-- spec 066 FR5: what stands in a condition is in a record without a name, and in a loop in one for each round; a number that no bits stand for is asked by its name. -/
def members_have_records : Bool :=
  let lid : Class := { name := "Lid", body := [u 8 "count", .set "size" (.two .times (.two .plus (.two .bitAnd (v "count") (n 1)) (n 1)) (n 8)),
    .for_ "i" (some (n 0)) (some (.two .less (v "i") (v "count"))) (some (.two .plus (v "i") (n 1))) [.field { kind := .unsigned (v "size"), name := "own", place := some (v "i") },
      .if_ (.two .and (.two .more (v "own") (n 9)) (.not (.two .equal (v "i") (n 0)))) [u 8 "more"] [u 4 "less", u 4 "zero" (some (n 0))]]] }
  is lid [2, 200, 0x10, 10, 77] [("count", num 2), ("i", .list [.record [("own", num 200), ("", .record [("less", num 1), ("zero", num 0)])], .record [("own", num 10), ("", .record [("more", num 77)])]])] &&
  -- With an odd count each number has 16 bits.
  is lid [1, 1, 2, 0x30] [("count", num 1), ("i", .list [.record [("own", num 258), ("", .record [("less", num 3), ("zero", num 0)])]])] &&
  ((read lid [2, 200, 0x10, 10, 77]).map fun own => ((own.get (⟨"i"⟩ : Name (List Fields))).map fun one => (one.get? (⟨"more"⟩ : Name Nat)))) == some [none, some 77]

/-- spec 066 FR5: a choice of cases, a loop to the end, one that a `break` ends, one with its condition behind it, and a count of rounds. -/
def loops_end : Bool :=
  let choose : Class := { name := "Lid", body := [u 8 "kind", .switch (v "kind") [(some (n 1), [u 8 "one", .break_]), (some (n 2), [u 16 "two", .break_]), (none, [u 8 "other"])], u 8 "end"] }
  let toEnd : Class := { name := "Lid", body := [.while_ (.call "MoreDataInItem" []) [u 8 "own"]] }
  let broken : Class := { name := "Lid", body := [.for_ "i" (some (n 0)) none none [u 8 "own", .if_ (.two .equal (v "own") (n 0)) [.break_] []], u 8 "end"] }
  let behind : Class := { name := "Lid", body := [.do_ [u 8 "own"] (some (.two .more (v "own") (n 7))), u 8 "end"] }
  let count : Class := { name := "Lid", body := [.repeat_ [u 8 "own"] (n 2), u 8 "end"] }
  let own (all : List Int) : Value := .list (all.map fun n => .record [("own", num n)])
  is choose [1, 5, 9] [("kind", num 1), ("", .record [("one", num 5)]), ("end", num 9)] && is choose [2, 1, 5, 9] [("kind", num 2), ("", .record [("two", num 261)]), ("end", num 9)] &&
  is choose [7, 5, 9] [("kind", num 7), ("", .record [("other", num 5)]), ("end", num 9)] && is toEnd [4, 5, 6] [("", own [4, 5, 6])] && is toEnd [] [("", own [])] &&
  ((read broken [3, 0, 9]).map fun own => (own.get (⟨"end"⟩ : Name Nat), (own.get (⟨"i"⟩ : Name (List Fields))).length)) == some (9, 2) &&
  is behind [8, 9, 7, 1] [("", own [8, 9, 7]), ("end", num 1)] && is count [8, 9, 7] [("[]", own [8, 9]), ("end", num 7)]

/-- spec 066 FR5 (ISO/IEC 14496-12, 8.7.3.3.2): a class whose fields end in the middle of a byte has zeros behind them, and what stands behind it begins with the next byte. -/
def classes_end_with_a_byte : Bool :=
  let lid : Class := { name := "Lid", body := [u 8 "count", .for_ "i" (some (n 0)) (some (.two .less (v "i") (v "count"))) (some (.two .plus (v "i") (n 1))) [u 4 "own"]] }
  let own (all : List Int) : Value := .list (all.map fun n => .record [("own", num n)])
  is lid [3, 0x12, 0x30] [("count", num 3), ("i", own [1, 2, 3])] && is lid [2, 0x12] [("count", num 2), ("i", own [1, 2])] && (read lid [3, 0x12, 0x31]).isNone && (read lid [3, 0x12]).isNone &&
  ((lid.layout (.of [lid])).read ⟨#[3, 0x12, 0x30, 9]⟩ 0 4).map (·.1.2) == some ⟨#[9]⟩

/-- spec 066 FR5: padding goes up to the next whole byte, is nothing at one, and has zeros. -/
def padding_is_zero : Bool :=
  let lid : Class := { name := "Lid", body := [u 8 "count", .field { kind := .unsigned (v "count"), name := "own" }, .field { kind := .padding, name := "trailing_bits" }, u 8 "end"] }
  is lid [3, 0xA0, 9] [("count", num 3), ("own", num 5), ("trailing_bits", num 0), ("end", num 9)] && is lid [8, 0xA0, 9] [("count", num 8), ("own", num 160), ("trailing_bits", num 0), ("end", num 9)] && (read lid [3, 0xA1, 9]).isNone

/-- spec 066 FR5 (ISO/IEC 14496-12, 4.2.2): a class of `FullBox` has version and flags in front, is none of other bytes when it names its version, and calls them what it wants to. -/
def full_boxes_have_versions : Bool :=
  let only : Class := { name := "Only", parent := some ⟨"FullBox", [(none, .code "only"), (some "version", n 1), (none, n 0)]⟩, body := [u 8 "own"] }
  let any : Class := { name := "Any", parent := some ⟨"FullBox", [(none, .code "anyy"), (none, v "version"), (none, v "own_flags")]⟩, body := [.if_ (.two .equal (v "version") (n 0)) [u 8 "own"] [u 16 "own"],
    .if_ (.two .bitAnd (v "own_flags") (n 2)) [u 8 "more"] []] }
  is only [1, 0, 0, 5, 9] [("version", num 1), ("flags", num 5), ("own", num 9)] && (read only [0, 0, 0, 5, 9]).isNone && (read only [1, 0, 0]).isNone &&
  is any [0, 0, 0, 0, 9] [("version", num 0), ("flags", num 0), ("", .record [("own", num 9)]), ("", .record [])] &&
  is any [1, 0, 0, 2, 1, 9, 8] [("version", num 1), ("flags", num 2), ("", .record [("own", num 265)]), ("", .record [("more", num 8)])]

/-- spec 066 FR5: a class in another one with what it is given, one that extends another, and a box, which is only its bytes. -/
def classes_stand_in_others : Bool :=
  let inner : Class := { name := "Inner", parameters := ["width"], body := [.field { kind := .unsigned (v "width"), name := "own" }] }
  let box : Class := { name := "Boxed", parent := some ⟨"Box", [(none, .code "boxd")]⟩, body := [u 8 "own"] }
  let outer : Class := { name := "Outer", body := [u 8 "size", .field { kind := .class_ ⟨"Inner", [(none, v "size")]⟩, name := "first" }, .field { kind := .class_ ⟨"Boxed", []⟩, name := "second", isOptional := true }, u 8 "end"] }
  let more : Class := { name := "More", parent := some ⟨"Inner", [(none, n 16)]⟩, body := [u 8 "end"] }
  let boxed : List UInt8 := [0, 0, 0, 9, 98, 111, 120, 100, 7]
  is outer ([8, 5] ++ boxed ++ [1]) [("size", num 8), ("first", .record [("own", num 5)]), ("second", bytes boxed), ("end", num 1)] {} [inner, box] &&
  -- Another box stands where the optional one would be.
  ((read outer [8, 5, 1, 0, 0, 9, 98, 111, 120, 101, 7] {} [inner, box]).map fun own => ((own.get? (⟨"second"⟩ : Name ByteArray)).isNone, own.get (⟨"end"⟩ : Name Nat))) == some (true, 1) &&
  is more [1, 2, 3] [("own", num 258), ("end", num 3)] {} [inner] &&
  -- A number of the inner one is known behind it by both names.
  let asks : Class := { name := "Asks", body := [.field { kind := .class_ ⟨"Inner", [(none, n 8)]⟩, name := "first" }, .if_ (.two .equal (v "first.own") (n 5)) [u 8 "more"] []] }
  is asks [5, 9] [("first", .record [("own", num 5)]), ("", .record [("more", num 9)])] {} [inner] && is asks [6] [("first", .record [("own", num 6)]), ("", .record [])] {} [inner]

/-- spec 066 FR5: what stands beside the classes: numbers by their names, functions, and what somebody knows who reads. A name that nobody knows stops the reader. -/
def names_are_given : Bool :=
  let lid : Class := { name := "Lid", body := [.field { kind := .unsigned (.call "half" [v "LIDS"]), name := "own" }, .field { kind := .unsigned (n 8), name := "all", size := some (some (v "count")) }] }
  let outside : Outside := { numbers := [("LIDS", 16)], functions := [("half", fun | [n] => some (n / 2) | _ => none)] }
  is lid [5, 6, 7] [("own", num 5), ("all", bytes [6, 7])] { numbers := [("count", 2)] } [] outside && (read lid [5, 6, 7] {} [] outside).isNone && (read lid [5, 6, 7] { numbers := [("count", 2)] }).isNone

/-- spec 066 FR5: numbers of expressions: division toward zero, shifts, what decides alone, a choice, and one of an array by its place. -/
def expressions_are_numbers : Bool :=
  let of (own : Expression) (known : Known := {}) : Option Int := own.of {} known true
  let two (sign : Sign) (a b : Int) : Option Int := sign.of a b
  [two .over 7 2, two .over (-7) 2, two .over 7 0, two .rest 7 4, two .rest 7 0, two .left 3 4, two .right 48 4, two .left 1 5000, two .bitXor 12 10] == [some 3, some (-3), none, some 3, none, some 48, some 3, none, some 6] &&
  of (.two .or (n 1) (v "nobody")) == some 1 && of (.two .and (n 0) (v "nobody")) == some 0 && of (.two .or (n 0) (v "nobody")) == none && of (.choice (n 0) (n 1) (.negative (n 2))) == some (-2) && of (.code "meta") == some 0x6D657461 &&
  of (.at_ "own" (n 1)) { arrays := [("own", 0, 5), ("own", 1, 6)] } == some 6 && of (.words "some") == none

/-- spec 066 FR5: a round that takes no bits and has no step would come for ever, so it is none, and a value that a class cannot have is not written. -/
def readers_stop : Bool :=
  let empty : Class := { name := "Lid", body := [.while_ (n 1) []] }
  let small : Class := { name := "Lid", body := [u 4 "a", u 4 "b" (some (n 3))] }
  let write (fields : Fields) := (small.write (.of [small]) fields).map (·.toList)
  (read empty [1, 2]).isNone && write [("a", num 2), ("b", num 3)] == some [0x23] && (write [("a", num 2)]).isNone && (write [("a", num 2), ("b", num 4)]).isNone

end Raster.Sdl.Test

open Raster.Sdl.Test

#guard fields_are_bits
#guard arrays_have_their_ends
#guard wide_strings_end_with_two_zeros
#guard members_have_records
#guard loops_end
#guard classes_end_with_a_byte
#guard padding_is_zero
#guard full_boxes_have_versions
#guard classes_stand_in_others
#guard names_are_given
#guard expressions_are_numbers
#guard readers_stop
