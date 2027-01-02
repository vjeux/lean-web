import Codecs.C.Gen.Own.Index

/-!
# Tests of the machine that programs in C run on

`codecs-c` makes Lean of a program of our own, `given/own.c`, in which C means something that is easily read otherwise. Every number here is what gcc 14.4.1 makes of the same
program, without and with its optimizations (`-O0` and `-O2`), on Dec 30 2026 and, for numbers with a point, 64 bits, `va_arg`, `memmove` and a function that calls itself, on Jan 2 2027.
-/

namespace Codecs.C.MachineTest

open Codecs.C.Own

/-- Where the memory for the variables of functions begins. -/
def stack : UInt32 := first + ((statics.size + 15) / 16 * 16).toUInt32

/-- What a function gives in a memory with the variables that stay, or why it ends. -/
def run {α : Type} (own : M α) : Except Stop α := match own (statics ++ zeros (place (stack + most) - statics.size)) with
  | .ok value _ => .ok value
  | .error why _ => .error why

def numbers : List Int32 := [0, 1, 2, 3, 5, 9, -1, -7, 40000, 100000, 2147483647, -2147483648]
def small : List Int32 := [0, 1, 2, 3, 4, 5]

/-- Whether a function gives these numbers. -/
def gives (own : Int32 → M Int32) (inputs outputs : List Int32) : Bool :=
  inputs.length == outputs.length && (inputs.zip outputs).all fun (a, b) => match run (own a) with
    | .ok value => value == b
    | .error _ => false

/-- spec 068 FR8: numbers go round where their bits end, a shift and a quotient have the sign that C gives them, and a number beside one without a sign has none. -/
def numbers_are_those_of_c : Bool :=
  gives (fun a => rounds a (a + 60).toUInt32.toUInt8) numbers [4, 1005, 2006, 3007, 5009, 9013, -997, -6747, -25535932, -31071836, -997, 4] &&
  gives (fun a => (·.toInt32) <$> shifts a) numbers [8, 8, 8, 8, 9, 10, -8, -7, 10008, 24992, 536870896, -536870912] &&
  gives (divides · 7) numbers [0, 1, 2, 3, 5, 102, -1, -100, 571402, 1428505, 613566729, -613566730] &&
  gives (divides · (-3)) numbers [0, 1, 2, -100, -98, -300, -1, 199, -1333299, -3333299, 1431655833, -1431655834] &&
  gives (mixed · 5) numbers [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]
#guard numbers_are_those_of_c

/-- spec 068 FR8: a comparison is a number, also one that reads memory, and a value of `? :` has the type of both sides, whichever is taken. -/
def values_have_the_type_of_both : Bool :=
  gives (reads stack) small [0, 10, 0, 1, 7, 7] && gives unsigned_all_the_same small [1, 1, 0, 0, 0, 0]
#guard values_have_the_type_of_both

/-- spec 068 FR8: a field of some bits has only these, a record is copied whole, and one that a function gives back has a place of its own. -/
def records_have_their_places : Bool :=
  gives (spots stack) numbers [-7, 13, 33, 53, 54, 95, 76, -5, -255351, -310687, 76, -7] && gives (pairs stack) small [501, 511, 521, 531, 541, 551]
#guard records_have_their_places

/-- spec 068 FR8: what stands behind `&&`, `||` and `?` is done only where C gets to it, and `++` gives the number of before or of after. -/
def things_are_done_in_their_order : Bool :=
  gives decides small [1, 11, 11, 11, 11, 11] && gives one_of small [-9, -9, -9, 21, 21, 21] &&
  gives (orders stack) small [10010, 20121, 30231, 40341, 50451, 60561]
#guard things_are_done_in_their_order

/-- spec 068 FR8: loops, with `break` and `continue`, `goto`, `switch` and `longjmp`. -/
def ways_lead_where_c_says : Bool :=
  gives walks (small ++ [9]) [0, 1001, 1001, 2005, 3018, 4304, 4304] && gives jumps small [101, 101, 102, 103, 4, 5] &&
  gives chooses small [-1, 12, 12, 30, -1, -1] && gives (leaves stack) small [8, 8, 8, 7, 7, 7]
#guard ways_lead_where_c_says

/-- spec 068 FR11: a `float` is rounded to the digits of its type and a `double` is not, a quotient of whole numbers is whole first, and both have their places in records, rows and tables,
beside numbers of 64 bits. -/
def real_numbers_are_those_of_c : Bool :=
  gives reals numbers [1000, 0, 101, 202, 1304, 608, 0, -404, 1000, 1000, 258663, -258764] &&
  gives (real_places stack) numbers [8, 9, 1011, 1013, 2018, 4031, 127390, 124387, 200032104, 1250080249, 127389, 536870913]
#guard real_numbers_are_those_of_c

/-- spec 068 FR11: what `math.h` has is the number nearest to what the function is in mathematics, and so is gcc's to six digits. -/
def mathematics_is_that_of_c : Bool :=
  gives mathematics numbers [-652175, -2097416, -2374733, 254307, -1781798, -1761057, 376012, -1761057, -652175, -652175, 376012, -652175]
#guard mathematics_is_that_of_c

/-- spec 068 FR11: a function that calls itself, one whose last argument is open, and bytes that go to where some of them are. Calls that go deeper than any program here does end, and say so. -/
def calls_are_those_of_c : Bool :=
  gives (falls 8) [0, 1, 2, 3, 4, 5, 6, 7] [1, 3, 8, 19, 42, 89, 184, 375] && gives (asks stack) numbers [3, 7, 5, 7, 7, 7, 7, 7, 40003, 100003, 7, -2147483645] &&
  gives (moved stack) [3, -1] [234346, 234346] && (run (falls 8 9) matches .error .tooDeep)
#guard calls_are_those_of_c

/-- spec 068 FR16: where C has no value a run ends, and says why: at the end of a function without one, a quotient by zero, an `assert`, and a place where no memory is. The
last place that is there can be read. -/
def ends_have_names : Bool :=
  let why (a : Int32) : Option Stop := match run (ends a) with
    | .ok _ => none
    | .error why => some why
  let own := stack + ((most + 15) / 16 * 16)
  [why 0, why 1, why 2, why 3, why 4, why 5] == [some .noValue, some .byZero, some .notMeant, some (.outside (own + 8)), some (.outside 0), none]
#guard ends_have_names

/-- spec 068 FR8: new memory is zero, begins at a multiple of 16, and is never where other memory is. -/
def memory_is_apart : Bool :=
  let two : M (UInt32 × UInt32 × Int32) := do
    let a ← alloc 5
    put8 (a + 4) 9
    let b ← alloc 3
    return (a, b, ← u8 b)
  match two (zeros 7) with
  | .ok (a, b, value) memory => (place a, place b, value, memory.size) == (16, 32, 0, 35) && a % 16 == 0
  | .error .. => false
#guard memory_is_apart

end Codecs.C.MachineTest
