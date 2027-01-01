import Node.Cpp.Std.Digits

/-!
# `std::ostream`, `std::ostringstream` and `std::ofstream`

[output.streams]: a stream keeps how the next thing is written ([ios.base]) and gives its bytes to somebody else. In memory a stream has the size that GNU's library has, and all that is
common to them stands at its beginning, so that a stream and its bases have one place: the flags of its format, its precision, its width, the character that fills it, its state, how many
characters it has written and what becomes of them: null for a text that it keeps, or the number of a file. A text stands behind that, at 64.

The locale is always that of C: Node sets no other one for a stream.
-/

variable [Node.Cpp.Surroundings]

namespace Node.Cpp.Std.Stream

/-! ## The state ([ios.base], [basic.ios.members]) -/

/-- `ios_base::fmtflags`: the numbers that the compiler's headers have for them, which only a program that prints them sees. -/
def boolalpha : UInt32 := 0x1
def dec : UInt32 := 0x2
def fixed : UInt32 := 0x4
def hex : UInt32 := 0x8
def internal : UInt32 := 0x10
def left : UInt32 := 0x20
def oct : UInt32 := 0x40
def scientific : UInt32 := 0x100
def showbase : UInt32 := 0x200
def showpos : UInt32 := 0x800
def uppercase : UInt32 := 0x4000

def flags (this : Ptr) : M UInt32 := load UInt32 this
def width (this : Ptr) : M Nat := return (← load UInt64 (this +ₚ 16)).toNat
def fillOf (this : Ptr) : M UInt8 := load UInt8 (this +ₚ 24)
def stateOf (this : Ptr) : M UInt32 := load UInt32 (this +ₚ 28)
def target (this : Ptr) : M Ptr := load Ptr (this +ₚ 32)
/-- Where the text of a stream is that keeps it. -/
def text (this : Ptr) : Ptr := this +ₚ 64

/-- [basic.ios.cons]: `skipws` and `dec`, a precision of 6, no width, and blanks to fill. -/
def begin (this to_ : Ptr) : M Unit := do
  store this (0x1002 : UInt32)
  store (this +ₚ 8) (6 : Int64)
  store (this +ₚ 16) (0 : Int64)
  store (this +ₚ 24) (32 : UInt8)
  store (this +ₚ 28) (0 : UInt32)
  store (this +ₚ 32) to_

/-- `ios_base::flags()`, `ios_base::flags(fmtflags)`, `ios_base::precision()` and the others ([fmtflags.state]). -/
def setFlags (this : Ptr) (bits mask : UInt32) : M UInt32 := do
  let old ← flags this
  store this ((old &&& ~~~mask) ||| (bits &&& mask))
  return old
/-- `ios_base::flags()`: [fmtflags.state] -/
def flags_ (this : Ptr) : M UInt32 := flags this
/-- `ios_base::setf(fmtflags)` -/
def setf (this : Ptr) (bits : UInt32) : M UInt32 := setFlags this bits bits
/-- `ios_base::setf(fmtflags, fmtflags)` -/
def setfIn (this : Ptr) (bits mask : UInt32) : M UInt32 := setFlags this bits mask
/-- `ios_base::unsetf(fmtflags)` -/
def unsetf (this : Ptr) (mask : UInt32) : M Unit := discard (setFlags this 0 mask)
/-- `ios_base::width(streamsize)` -/
def setWidth (this : Ptr) (n : Int64) : M Int64 := do
  let old ← load Int64 (this +ₚ 16)
  store (this +ₚ 16) n
  return old
/-- `ios_base::precision(streamsize)` -/
def setPrecision (this : Ptr) (n : Int64) : M Int64 := do
  let old ← load Int64 (this +ₚ 8)
  store (this +ₚ 8) n
  return old
/-- `basic_ios::copyfmt(const basic_ios &)`: [basic.ios.members]: all but the state and where the bytes go. -/
def copyfmt (this other : Ptr) : M Ptr := do
  copy 28 this other
  return this
/-- `basic_ios::basic_ios(basic_streambuf *)`: [basic.ios.cons] -/
def bare (this _buffer : Ptr) : M Unit := begin this .null
/-- `basic_ios::~basic_ios()` -/
def bareEnd (_this : Ptr) : M Unit := pure ()

/-- `basic_ios::rdstate()`, `ios_base::rdstate()`: [iostate.flags] -/
def rdstate (this : Ptr) : M UInt32 := stateOf this
/-- `basic_ios::clear(iostate)`, `ios_base::clear(iostate)` -/
def clear (this : Ptr) (state : UInt32) : M Unit := store (this +ₚ 28) state
/-- `basic_ios::good()`, `ios_base::good()` -/
def good (this : Ptr) : M Bool := return (← stateOf this) == 0

/-! ## What goes out -/

/-- Bytes go into the text of a stream: its own one, or that of the stream for a file, from where they go on ([ostream.unformatted]). -/
def out (this : Ptr) (bytes : List UInt8) : M Unit := do
  if (← stateOf this) ≠ 0 ∨ bytes.isEmpty then return
  if (← target this) ≠ .null then missing "a stream to a file"
  let p ← allocWith (bytes.map Byte.number).toArray
  Text.append 1 (text this) ⟨p, bytes.length⟩
  free p

/-- [ostream.formatted.reqmts]: filled up to the width, which is 0 then. `sign` stands before the filling when that is between. -/
def padded (this : Ptr) (sign bytes : List UInt8) : M Ptr := do
  let (n, f, c) := (← width this, ← flags this, ← fillOf this)
  let more := List.replicate (n - (sign.length + bytes.length)) c
  store (this +ₚ 16) (0 : Int64)
  out this <| if f &&& left ≠ 0 then sign ++ bytes ++ more else if f &&& internal ≠ 0 then sign ++ more ++ bytes else more ++ sign ++ bytes
  return this

/-- A whole number, as `num_put` writes one ([facet.num.put.virtuals]): in base 8 or 16 one below zero is that with the same bits of its type. -/
def number {α : Type} [Whole α] (this : Ptr) (value : α) : M Ptr := do
  let f ← flags this
  let base := f &&& (oct ||| hex)
  let n := toInt value
  if base = oct ∨ base = hex then
    let bits := (n % (2 ^ (8 * Whole.bytes α) : Nat)).toNat
    let digits := Library.digitsOf (if base = hex then 16 else 8) bits 1 (f &&& uppercase ≠ 0)
    let head : List UInt8 := if f &&& showbase = 0 ∨ bits = 0 then [] else if base = hex then [48, if f &&& uppercase ≠ 0 then 88 else 120] else [48]
    padded this head digits
  else padded this (if n < 0 then [45] else if Whole.isSigned α && f &&& showpos ≠ 0 then [43] else []) (Library.digitsOf 10 n.natAbs 1)

/-- `basic_ostream::operator<<(short)`, `basic_ostream::operator<<(unsigned short)`, `basic_ostream::operator<<(int)`, `basic_ostream::operator<<(unsigned int)`, `basic_ostream::operator<<(long)`, `basic_ostream::operator<<(unsigned long)`, `basic_ostream::operator<<(long long)`, `basic_ostream::operator<<(unsigned long long)`: [ostream.inserters.arithmetic] -/
def whole {α : Type} [Whole α] (this : Ptr) (value : α) : M Ptr := number this value
/-- `basic_ostream::operator<<(bool)`: a number, or a word when `boolalpha` is set. -/
def truth (this : Ptr) (value : Bool) : M Ptr := do
  if (← flags this) &&& boolalpha = 0 then number this (cast Int32 value) else padded this [] (if value then "true" else "false").toUTF8.toList
/-- `basic_ostream::operator<<(double)` -/
def double (this : Ptr) (value : Double) : M Ptr := do
  let f ← flags this
  if f &&& (fixed ||| scientific) ≠ 0 then missing "a number in a stream with `fixed` or `scientific`"
  if f &&& (uppercase ||| 0x400) ≠ 0 then missing "a number in a stream with `uppercase` or `showpoint`"
  match ← Digits.general value (← load Int64 (this +ₚ 8)).toInt.toNat with
  | 45 :: rest => padded this [45] rest
  | all => padded this (if f &&& showpos ≠ 0 then [43] else []) all
/-- `basic_ostream::operator<<(float)` -/
def single (this : Ptr) (value : Single) : M Ptr := double this value.double
/-- `basic_ostream::operator<<(const void *)`: C's `%p`, which GNU's library writes as `0x` with the digits of the address, and null as 0. -/
def address (this p : Ptr) : M Ptr := do
  let n ← numberOf p
  if n = 0 then padded this [] [48] else padded this [48, 120] (Library.digitsOf 16 n.toNat 1)

/-- `operator<<(basic_ostream &, const basic_string &)`: [string.io] -/
def string (this value : Ptr) : M Ptr := do
  let v ← Text.view value
  padded this [] (← Library.bytesFrom v.data v.size)
/-- `operator<<(basic_ostream &, basic_string_view)`: [string.view.io] -/
def view (this value : Ptr) : M Ptr := do
  let v ← View.read value
  padded this [] (← Library.bytesFrom v.data v.size)
/-- `operator<<(basic_ostream &, const char *)`: [ostream.inserters.character]. GNU's library sets `badbit` for null, which C++ gives no meaning. -/
def chars (this value : Ptr) : M Ptr := do
  if value = .null then undefined "null as a text in a stream"
  padded this [] (← Library.bytesAt value)
/-- `operator<<(basic_ostream &, char)`, `operator<<(basic_ostream &, signed char)`, `operator<<(basic_ostream &, unsigned char)` -/
def char {α : Type} [Whole α] (this : Ptr) (value : α) : M Ptr := padded this [] [cast UInt8 value]

/-- `basic_ostream::write(const char_type *, streamsize)`: [ostream.unformatted] -/
def write (this p : Ptr) (n : Int64) : M Ptr := do
  out this (← Library.bytesFrom p n.toInt.toNat)
  return this
/-- `basic_ostream::put(char_type)` -/
def put (this : Ptr) (c : Int8) : M Ptr := do
  out this [cast UInt8 c]
  return this
/-- `basic_ostream::seekp(off_type, ios_base::seekdir)`: [ostream.seeks], [stringbuf.virtuals]: Node only goes one back from the end, to write over a blank, so what's behind that place goes. -/
def seek (this : Ptr) (n : Int64) (way : UInt32) : M Ptr := do
  let all ← Text.size (text this)
  if way ≠ 1 ∨ n > 0 ∨ all < n.toInt.natAbs then missing "a place in a stream"
  Text.setSize 1 (text this) (all - n.toInt.natAbs)
  return this
/-- `basic_ostream::flush()`: nothing is kept back here. -/
def flush (this : Ptr) : M Ptr := pure this

/-! ## Manipulators ([ostream.manip], [std.manip], [basefield.manip]) -/

/-- `basic_ios::fill(char_type)`: [basic.ios.members]: the character that was there before. -/
def setFill (this : Ptr) (c : Int8) : M Int8 := do
  let old ← load Int8 (this +ₚ 24)
  store (this +ₚ 24) c
  return old
/-- `endl(basic_ostream &)` -/
def endl (this : Ptr) : M Ptr := put this 10
/-- `flush(basic_ostream &)` -/
def flushed (this : Ptr) : M Ptr := flush this
/-- `basic_ostream::operator<<(basic_ostream &(*)(basic_ostream &))`, `basic_ostream::operator<<(ostream &(*)(ostream &))`, `basic_ostream::operator<<(ios_base &(*)(ios_base &))`: a manipulator, which is called with the stream. -/
def manipulate (calls : (f this : Ptr) → M Ptr) (this f : Ptr) : M Ptr := do
  discard (calls f this)
  return this
/-- `hex(ios_base &)`: [basefield.manip] -/
def setHex (this : Ptr) : M Ptr := do
  discard (setFlags this hex (dec ||| oct ||| hex))
  return this
/-- `dec(ios_base &)` -/
def setDec (this : Ptr) : M Ptr := do
  discard (setFlags this dec (dec ||| oct ||| hex))
  return this
/-- `setw(int)`, `setprecision(int)`, `iom_t6::iom_t6(int)`, `iom_t5::iom_t5(int)`: [std.manip]: an object with the number. -/
def manipulator (result : Ptr) (n : Int32) : M Unit := store result n
/-- `setfill(CharT)`, `iom_t4::iom_t4(CharT)` -/
def filler (result : Ptr) (c : Int8) : M Unit := store result c
/-- `operator<<(basic_ostream &, const iom_t6 &)`: `setw` -/
def bySetw (this x : Ptr) : M Ptr := do
  store (this +ₚ 16) (cast Int64 (← load Int32 x))
  return this
/-- `operator<<(basic_ostream &, const iom_t5 &)`: `setprecision` -/
def bySetprecision (this x : Ptr) : M Ptr := do
  store (this +ₚ 8) (cast Int64 (← load Int32 x))
  return this
/-- `operator<<(basic_ostream &, const iom_t4 &)`: `setfill` -/
def bySetfill (this x : Ptr) : M Ptr := do
  copy 1 (this +ₚ 24) x
  return this

/-! ## `std::ostringstream` ([ostringstream]) -/

/-- `basic_ostringstream::basic_ostringstream()`, `basic_stringstream::basic_stringstream()`: [ostringstream.cons] -/
def ofNothing (this : Ptr) : M Unit := do
  begin this .null
  Text.begin 1 (text this)
/-- `basic_ostringstream::~basic_ostringstream()`, `basic_stringstream::~basic_stringstream()` -/
def finish (this : Ptr) : M Unit := Text.finish (text this)
/-- `basic_ostringstream::str()`, `basic_stringstream::str()`: [ostringstream.members]: a copy of what has been written. -/
def str (result this : Ptr) : M Unit := do Text.ofView 1 result (← Text.view (text this))
/-- `basic_ostringstream::str(const string_type &)`, `basic_stringstream::str(const string_type &)` -/
def setStr (this value : Ptr) : M Unit := Text.assignCopy 1 (text this) value
/-- `basic_ostringstream::str(string_type &&)`, `basic_stringstream::str(string_type &&)` -/
def moveStr (this value : Ptr) : M Unit := Text.assignMoved 1 (text this) value
/-- `basic_ostringstream::basic_ostringstream(const string_type &, ios_base::openmode)`: [ostringstream.cons]: with that text, over which it writes, unless `ate` is set. -/
def ofText (this value : Ptr) (mode : UInt32) : M Unit := do
  if mode &&& 2 = 0 then missing "a stream that writes over its text"
  begin this .null
  Text.ofView 1 (text this) (← Text.view value)

/-! ## `std::ofstream` ([ofstream])

[filebuf.members] says all of it by C's `fopen`, `fwrite` and `fclose`, which come from outside here: `opens` and the others. In memory the `FILE *` stands where the text of another stream
is, null when none is open. -/

/-- `basic_ofstream::basic_ofstream()`: [ofstream.cons] -/
def ofNoFile (this : Ptr) : M Unit := do
  begin this (this +ₚ 64)
  store (this +ₚ 64) Ptr.null
/-- `basic_ofstream::is_open()`: [ofstream.members] -/
def isOpen (this : Ptr) : M Bool := return (← load Ptr (this +ₚ 64)) != .null

/-- `sizeof(basic_ofstream)` -/
def size_of_file : Nat := 512
/-- `sizeof(basic_ostringstream)` -/
def size_of : Nat := 376
/-- `sizeof(basic_stringstream)` -/
def size_of_both : Nat := 392
/-- `sizeof(basic_iostream)` -/
def size_of_iostream : Nat := 288
/-- `sizeof(basic_istream)` -/
def size_of_istream : Nat := 280
/-- `sizeof(basic_ostream)` -/
def size_of_ostream : Nat := 272
/-- `sizeof(basic_ios)` -/
def size_of_ios : Nat := 264
/-- `sizeof(ios_base)` -/
def size_of_base : Nat := 216

end Node.Cpp.Std.Stream

namespace Node.Cpp.Std.Locale

/-! ## `toupper` and `tolower` ([conversions.character])

Of the locale of C, the only one that Node has: the 26 letters of ASCII ([locale.statics], and C17, 7.4.2). -/

/-- `locale::classic()`: [locale.statics]: there is one, and nobody looks into it. -/
def classic : M Ptr := pure (.address 1)
/-- `toupper(CharT, const locale &)`: [conversions.character] -/
def toUpper (c : Int8) (_locale : Ptr) : M Int8 := pure (if 97 ≤ c ∧ c ≤ 122 then c - 32 else c)
/-- `tolower(CharT, const locale &)` -/
def toLower (c : Int8) (_locale : Ptr) : M Int8 := pure (if 65 ≤ c ∧ c ≤ 90 then c + 32 else c)

end Node.Cpp.Std.Locale
