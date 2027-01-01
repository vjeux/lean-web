import Node.Cpp.Library

/-! What C's library does, on the memory that Node's C and C++ run on (spec 021 FR25). What a line expects is what glibc 2.28 and later give. -/

namespace Node.Cpp.LibraryTest
open Node.Cpp Library

local instance : Surroundings := alone

/-- Something behind `...`: each has eight bytes. -/
inductive Behind where
  | number (n : Int)
  | double (d : Double)
  | text (s : String)
  | null

/-- A text of C: its bytes and a zero. -/
def textOf (s : String) : M Ptr := allocWith ((s.toUTF8.toList ++ [0]).map Byte.number).toArray

/-- `snprintf` with 100 bytes: what it gives, and what stands there then. -/
def shown (format : String) (behind : List Behind) : Option (Int × String) :=
  let program : M (Int × String) := do
    let rest ← alloc (8 * behind.length)
    for (one, i) in behind.zipIdx do
      match one with
      | .number n => store (rest +ₚ 8 * i) (Int64.ofInt n)
      | .double d => store (rest +ₚ 8 * i) d
      | .text s => store (rest +ₚ 8 * i) (← textOf s)
      | .null => store (rest +ₚ 8 * i) Ptr.null
    let to_ ← alloc 100
    let n ← snprintf to_ 100 (← textOf format) rest
    return (toInt n, String.fromUTF8! ⟨(← bytesAt to_).toArray⟩)
  match program.run default with
  | .ok all _ => some all
  | .error _ _ => none

/-- spec 021 FR25: `printf` as the manual says, with glibc's answer where C leaves it open. -/
def printf_as_the_manual_says : Bool :=
  shown "%d%% of %u" [.number 40, .number 7] == some (8, "40% of 7")
    && shown "%d %i" [.number (-40), .number (-2147483648)] == some (15, "-40 -2147483648")
    && shown "[%5d] [%-5d] [%05d] [%+d] [% d]" [.number 42, .number 42, .number (-42), .number 42, .number 42] == some (35, "[   42] [42   ] [-0042] [+42] [ 42]")
    && shown "[%.3d] [%8.3d] [%-8.3d] [%08.3d] [%.0d]" [.number 7, .number 7, .number 7, .number 7, .number 0] == some (41, "[007] [     007] [007     ] [     007] []")
    && shown "%x %X %#x %#x %04x %08lx" [.number 0xabc, .number 0xabc, .number 0xabc, .number 0, .number 0x1f, .number 0xdeadbeef] == some (29, "abc ABC 0xabc 0 001f deadbeef")
    && shown "%hhd %hd %ld %zu %hhu %hu" [.number 300, .number 70000, .number (-5000000000), .number 4, .number 300, .number 70000] == some (29, "44 4464 -5000000000 4 44 4464")
    && shown "%c%c%3c%-3c|" [.number 97, .number 98, .number 99, .number 100] == some (9, "ab  cd  |")
    && shown "%s [%6s] [%-6s] [%.2s] [%6.2s]" [.text "one", .text "two", .text "three", .text "four", .text "five"] == some (35, "one [   two] [three ] [fo] [    fi]")
    && shown "[%*d] [%*d] [%.*s] [%.*s]" [.number 5, .number 42, .number (-5), .number 42, .number 2, .text "abc", .number (-1), .text "abc"] == some (26, "[   42] [42   ] [ab] [abc]")
    && shown "%s %.3s" [.null, .null] == some (7, "(null) ")

#guard printf_as_the_manual_says

-- spec 021 FR25: of two numbers that are as near, the even one, and a sign also for zero.
#guard shown "%f %.0f %.0f %.0f %.1f" [.double (.ofFraction 3 2), .double (.ofFraction 1 2), .double (.ofFraction 3 2), .double (.ofFraction 5 2), .double (.ofFraction 1 4)] == some (18, "1.500000 0 2 2 0.2")
#guard shown "%5.1f|%-7.2f|%07.2f|%+.1f" [.double (.ofFraction 314 100), .double (.ofFraction (-5) 2), .double (.ofFraction (-5) 2), .double (.ofFraction 0 1)] == some (26, "  3.1|-2.50  |-002.50|+0.0")

/-- What a program gives, or why it stops. -/
def after {α : Type} (program : M α) : Except Stop α := (program default).value

-- spec 021 FR25: `strcmp` reads up to the first byte that differs, and no further.
#guard (after do strcmp (← textOf "one") (← textOf "ones")).toOption == some (-1)
#guard (after do strncmp (← textOf "one") (← textOf "ones") 3).toOption == some 0
#guard (after do strncmp (← allocWith #[.number 98]) (← textOf "abc") 3).toOption == some 1
#guard (after do strncmp (← allocWith #[.number 97]) (← textOf "abc") 3) matches .error (.undefined "a read outside of an object")

-- spec 021 FR25: `memchr` reads up to the first byte that it looks for.
#guard (after do memchr (← allocWith #[.number 1, .number 2]) 2 10).toOption == some (.to 0 1)
#guard (after do memchr (← allocWith #[.number 1, .number 2]) 3 2).toOption == some .null
#guard (after do memchr (← allocWith #[.number 1, .number 2]) 3 10) matches .error (.undefined "a read outside of an object")

/-- spec 021 FR25: a bit field is read with its own bits only, also as a `bool`: those above belong to its neighbors. 128 bits have the lowest byte first. -/
def fields_have_their_own_bits : Bool :=
  (after do loadBits Bool 1 1 (← allocWith #[.number 0b101])).toOption == some false
    && (after do loadBits UInt8 2 3 (← allocWith #[.number 0b10110100])).toOption == some 5
    && (after do let p ← alloc 16; store p (2 ^ 64 + 3 : UInt128); load UInt64 (p +ₚ 8)).toOption == some 1

#guard fields_have_their_own_bits

/-- spec 021 FR25: `strtol` gives the nearest number when there is no room, and `fabs` has no sign for zero. -/
def numbers_as_the_manual_says : Bool :=
  (after do strtol (← textOf " -99999999999999999999x") .null 10).toOption == some (-9223372036854775808)
    && (after do strtol (← textOf "99999999999999999999") .null 10).toOption == some 9223372036854775807
    && ((after (fabs (Double.ofFraction 0 1).neg)).toOption.map EcmaEngine.Binary64.toBits) == some 0

#guard numbers_as_the_manual_says

-- spec 021 FR25: a program on x86-64 has 2 ^ 47 bytes of addresses, and what a machine has no room for nobody knows.
#guard (after (malloc (2 ^ 63))).toOption == some .null
#guard (after (malloc (2 ^ 47))).toOption == some .null
#guard (after (calloc (2 ^ 32) (2 ^ 32))).toOption == some .null
#guard after (malloc (2 ^ 40)) matches .error (.missing _)

-- spec 021 FR25, DEC-9: the bytes of a number are those of the machine, the lowest first, and a union is the same bytes twice.
#guard (after do let p ← alloc 4; store p (0x01020304 : UInt32); load UInt8 p).toOption == some 4
#guard (after do let p ← alloc 8; store p (.ofFraction 1 1 : Double); load UInt64 p).toOption == some 0x3ff0000000000000

-- spec 021 FR25: what C leaves open stops: a read of what nobody wrote, and one behind an object or after its end.
#guard after (do let p ← alloc 4; load UInt32 p) matches .error (.undefined _)
#guard after (do let p ← allocWith #[.number 1]; load UInt32 p) matches .error (.undefined _)
#guard after (do let p ← allocWith #[.number 1]; free p; load UInt8 p) matches .error (.undefined _)

end Node.Cpp.LibraryTest
