import Node.Cpp.Std.All

/-! `crates/node-source/tests/joined/library`, two files as one program, as `cargo run -p node-source -- forms` makes it: change these files or the calls, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace Node.Cpp.Forms.JoinedLibraryTest

open Node.Cpp

local instance : Surroundings := alone

/-- The place of `std::array::__elems_` of <std::pair<int, long>, 2>. -/
@[simp] abbrev at_std_array_pair_2___elems : Nat := 0

/-- The place of `std::pair::first` of <int, long>. -/
@[simp] abbrev at_std_pair_int_long_first : Nat := 0

/-- The place of `std::pair::second` of <int, long>. -/
@[simp] abbrev at_std_pair_int_long_second : Nat := 8

/-- The place of `std::pair::first` of <int, std::string>. -/
@[simp] abbrev at_std_pair_int_string_first : Nat := 0

/-- The place of `std::pair::second` of <int, std::string>. -/
@[simp] abbrev at_std_pair_int_string_second : Nat := 8

/-- The place of `std::pair::first` of <std::string, unsigned long>. -/
@[simp] abbrev at_std_pair_string_unsigned_long_first : Nat := 0

/-- The place of `std::pair::first` of <const std::string, unsigned long>. -/
@[simp] abbrev at_std_pair_string_unsigned_long_first_2 : Nat := 0

/-- The place of `std::pair::second` of <std::string, unsigned long>. -/
@[simp] abbrev at_std_pair_string_unsigned_long_second : Nat := 32

/-- The place of `std::pair::second` of <const std::string, unsigned long>. -/
@[simp] abbrev at_std_pair_string_unsigned_long_second_2 : Nat := 32

/-- How many bytes a `std::array<std::pair<int, long>, 2>` has. -/
@[simp] abbrev size_of_std_array_pair_2 : Nat := 32

/-- How many bytes a `std::array<std::pair<std::string_view, std::string_view>, 3>` has. -/
@[simp] abbrev size_of_std_array_pair_3 : Nat := 96

/-- How many bytes a `std::basic_string<char, std::char_traits<char>, std::allocator<char>>` has. -/
@[simp] abbrev size_of_std_basic_string_char_char_traits_allocator : Nat := 32

/-- How many bytes a `std::basic_string_view<char, std::char_traits<char>>` has. -/
@[simp] abbrev size_of_std_basic_string_view_char_char_traits : Nat := 16

/-- How many bytes a `std::__hash_map_iterator<std::__hash_iterator<std::__hash_node<std::__hash_value_type<std::string, unsigned long>, void *> *>>` has. -/
@[simp] abbrev size_of_std_hash_map_iterator___hash_iterator : Nat := 8

/-- How many bytes a `std::pair<int, long>` has. -/
@[simp] abbrev size_of_std_pair_int_long : Nat := 16

/-- How many bytes a `std::pair<int, std::string>` has. -/
@[simp] abbrev size_of_std_pair_int_string : Nat := 40

/-- How many bytes a `std::pair<std::string, unsigned long>` has. -/
@[simp] abbrev size_of_std_pair_string_unsigned_long : Nat := 40

/-- How many bytes a `std::pair<const std::string, unsigned long>` has. -/
@[simp] abbrev size_of_std_pair_string_unsigned_long_2 : Nat := 40

/-- How many bytes a `std::pair<std::string_view, std::string_view>` has. -/
@[simp] abbrev size_of_std_pair_string_view_string_view : Nat := 32

/-- How many bytes a `std::unordered_multimap<std::string, unsigned long, std::hash<std::string>, std::equal_to<std::string>, std::allocator<std::pair<const std::string, unsigned long>>>` has. -/
@[simp] abbrev size_of_std_unordered_multimap : Nat := 56

/-- The place of `sample::Large::n`. -/
@[simp] abbrev at_sample_Large_n : Nat := 32

/-- The place of `sample::Large::name`. -/
@[simp] abbrev at_sample_Large_name : Nat := 0

/-- The place of `sample::Small::n`. -/
@[simp] abbrev at_sample_Small_n : Nat := 0

/-- The place of `std::pair::first` of <std::string, sample::Large>. -/
@[simp] abbrev at_std_pair_string_Large_first : Nat := 0

/-- The place of `std::pair::second` of <std::string, sample::Large>. -/
@[simp] abbrev at_std_pair_string_Large_second : Nat := 32

/-- The place of `std::pair::second` of <const std::string, sample::Large>. -/
@[simp] abbrev at_std_pair_string_Large_second_2 : Nat := 32

/-- The place of `std::pair::first` of <std::string, sample::Small>. -/
@[simp] abbrev at_std_pair_string_Small_first : Nat := 0

/-- The place of `std::pair::second` of <std::string, sample::Small>. -/
@[simp] abbrev at_std_pair_string_Small_second : Nat := 32

/-- How many bytes a `sample::Large` has. -/
@[simp] abbrev size_of_sample_Large : Nat := 40

/-- How many bytes a `sample::Small` has. -/
@[simp] abbrev size_of_sample_Small : Nat := 4

/-- How many bytes a `std::__hash_map_iterator<std::__hash_iterator<std::__hash_node<std::__hash_value_type<std::string, sample::Large>, void *> *>>` has. -/
@[simp] abbrev size_of_std_hash_map_iterator___hash_iterator_2 : Nat := 8

/-- How many bytes a `std::pair<std::string, sample::Large>` has. -/
@[simp] abbrev size_of_std_pair_string_Large : Nat := 72

/-- How many bytes a `std::pair<const std::string, sample::Large>` has. -/
@[simp] abbrev size_of_std_pair_string_Large_2 : Nat := 72

/-- How many bytes a `std::pair<std::string, sample::Small>` has. -/
@[simp] abbrev size_of_std_pair_string_Small : Nat := 40

/-- How many bytes a `std::unordered_multimap<std::string, sample::Large, std::hash<std::string>, std::equal_to<std::string>, std::allocator<std::pair<const std::string, sample::Large>>>` has. -/
@[simp] abbrev size_of_std_unordered_multimap_2 : Nat := 56

/-- What is called here and stands elsewhere, by whose it is. -/
structure Outside where

/-- The calls that a pointer or an object decides. -/
structure Through where

/-- The places from 0 on. -/
def cells_0 : List Object := [
  Node.Cpp.text 1 "ab",
  Node.Cpp.text 1 "cde",
  Node.Cpp.text 1 "four",
  Node.Cpp.text 1 "xy",
  Node.Cpp.text 1 "one",
  Node.Cpp.text 1 "abc",
  Node.Cpp.text 1 "xyz",
  Node.Cpp.text 1 "large",
  Node.Cpp.text 1 "larger"]

/-- The variables of the program, and its texts. -/
def variables : Store := (List.flatten [cells_0]).toArray

/-- `std::basic_string::basic_string`, string:1006 -/
def std.basic_string_char_char_traits_allocator.basic_string_1006 (this : Ptr) : M Unit := do
  Std.StringOf.empty (unit := 1) this

/-- `std::basic_string::basic_string`, string:1022 -/
def std.basic_string_char_char_traits_allocator.basic_string_1022 (this : Ptr) (a0 : Ptr) : M Unit := do
  Std.StringOf.ofString (unit := 1) this a0

/-- `std::basic_string::basic_string`, string:1042 -/
def std.basic_string_char_char_traits_allocator.basic_string_1042 (this : Ptr) (a0 : Ptr) : M Unit := do
  Std.StringOf.ofMoved (unit := 1) this a0

/-- `std::basic_string::operator=`, string:1237 -/
def std.basic_string_char_char_traits_allocator.operatorIs_1237 (this : Ptr) (a0 : Ptr) : M Ptr := do
  return (← Std.StringOf.assign (unit := 1) this a0)

/-- `std::basic_string::operator=`, string:1250 -/
def std.basic_string_char_char_traits_allocator.operatorIs_1250 (this : Ptr) (a0 : Ptr) : M Ptr := do
  return (← Std.StringOf.assignMoved (unit := 1) this a0)

/-- `std::basic_string::~basic_string`, string:1226 -/
def std.basic_string_char_char_traits_allocator.end_basic_string (this : Ptr) : M Unit := do
  Std.StringOf.finish this

/-- `std::basic_string::size`, string:1300 -/
def std.basic_string_char_char_traits_allocator.size (this : Ptr) : M UInt64 := do
  return (← Std.StringOf.size this)

/-- `std::basic_string::basic_string`, string:1082 -/
def std.basic_string_char_char_traits_allocator.basic_string_1082 (this : Ptr) (a0 : Ptr) : M Unit := do
  Std.StringOf.text (unit := 1) this a0

/-- `std::operator==`, string:3840 -/
def std.operatorIsIs (a0 : Ptr) (a1 : Ptr) : M Bool := do
  return (← Std.StringOf.equal (unit := 1) a0 a1)

/-- `std::basic_string_view::basic_string_view`, string_view:310 -/
def std.basic_string_view_char_char_traits.basic_string_view_310 (this : Ptr) : M Unit := do
  Std.StringView.empty this

/-- `std::basic_string_view::basic_string_view`, string_view:351 -/
def std.basic_string_view_char_char_traits.basic_string_view_351 (this : Ptr) (a0 : Ptr) : M Unit := do
  Std.StringView.text (unit := 1) this a0

/-- `std::basic_string_view::size`, string_view:396 -/
def std.basic_string_view_char_char_traits.size (this : Ptr) : M UInt64 := do
  return (← Std.StringView.size this)

/-- `sample::Large::~Large`, joined/library/shared.h:9 -/
def sample.Large.end_Large (this : Ptr) : M Unit := do
  std.basic_string_char_char_traits_allocator.end_basic_string (this +ₚ at_sample_Large_name) -- :9

/-- `sample::Small::Small`, joined/library/shared.h:8 -/
def sample.Small.Small_8 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  let t1 : Int32 ← load Int32 (unnamed' +ₚ at_sample_Small_n)
  store (this +ₚ at_sample_Small_n) t1

/-- `sample::Large::Large`, joined/library/shared.h:9 -/
def sample.Large.Large_9 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  std.basic_string_char_char_traits_allocator.basic_string_1042 (this +ₚ at_sample_Large_name) (unnamed' +ₚ at_sample_Large_name)
  let t1 : Int32 ← load Int32 (unnamed' +ₚ at_sample_Large_n)
  store (this +ₚ at_sample_Large_n) t1

/-- `sample::Large::Large`, joined/library/shared.h:9 -/
def sample.Large.Large_9_2 (this : Ptr) (unnamed' : Ptr) : M Unit := do
  std.basic_string_char_char_traits_allocator.basic_string_1022 (this +ₚ at_sample_Large_name) (unnamed' +ₚ at_sample_Large_name)
  let t1 : Int32 ← load Int32 (unnamed' +ₚ at_sample_Large_n)
  store (this +ₚ at_sample_Large_n) t1

/-- `std::basic_string`, as an element -/
def element_std_basic_string_char_char_traits_allocator : Std.Element :=
  Std.Element.mk size_of_std_basic_string_char_char_traits_allocator false (fun p => std.basic_string_char_char_traits_allocator.basic_string_1006 p) (fun p q => std.basic_string_char_char_traits_allocator.basic_string_1022 p q) (fun p q => std.basic_string_char_char_traits_allocator.basic_string_1042 p q) (fun p q => discard (std.basic_string_char_char_traits_allocator.operatorIs_1237 p q)) (fun p q => discard (std.basic_string_char_char_traits_allocator.operatorIs_1250 p q)) (fun p => std.basic_string_char_char_traits_allocator.end_basic_string p)

/-- `std::basic_string_view`, as an element -/
def element_std_basic_string_view_char_char_traits : Std.Element :=
  Std.Element.mk size_of_std_basic_string_view_char_char_traits true (fun p => std.basic_string_view_char_char_traits.basic_string_view_310 p) (fun p q => copy size_of_std_basic_string_view_char_char_traits p q) (fun p q => copy size_of_std_basic_string_view_char_char_traits p q) (fun p q => copy size_of_std_basic_string_view_char_char_traits p q) (fun p q => copy size_of_std_basic_string_view_char_char_traits p q) (fun _ => pure ())

/-- `a part of an object, from its arguments`, made here -/
def Std.made (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  std.basic_string_view_char_char_traits.basic_string_view_351 p u1

/-- `a part of an object, from its arguments`, made here -/
def Std.made_2 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  std.basic_string_view_char_char_traits.basic_string_view_351 p u2

/-- `a part of an object, from its arguments`, made here -/
def Std.made_5 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  std.basic_string_char_char_traits_allocator.basic_string_1042 p u1

/-- `a part of an object, from its arguments`, made here -/
def Std.made_6 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  let t1 : UInt64 ← load UInt64 u2
  store p t1

/-- `a part of an object, from its arguments`, made here -/
def Std.made_3 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  std.basic_string_char_char_traits_allocator.basic_string_1082 p u1

/-- `a part of an object, from its arguments`, made here -/
def Std.made_4 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  let t1 : Int32 ← load Int32 u2
  store p (cast UInt64 t1)

/-- `a part of an object, from its arguments`, made here -/
def Std.made_13 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  std.basic_string_char_char_traits_allocator.basic_string_1042 p u1

/-- `a part of an object, from its arguments`, made here -/
def Std.made_14 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  sample.Small.Small_8 p u2

/-- `sample::Large`, as an element -/
def element_sample_Large : Std.Element :=
  Std.Element.mk size_of_sample_Large false (fun _ => Std.noSuch "`sample::Large::Large`, which nobody uses") (fun p q => sample.Large.Large_9_2 p q) (fun p q => sample.Large.Large_9 p q) (fun _ _ => Std.noSuch "`sample::Large::operator=`, which nobody uses") (fun _ _ => Std.noSuch "`sample::Large::operator=`, which nobody uses") (fun p => sample.Large.end_Large p)

/-- `std::basic_string`, as an element -/
def element_std_basic_string_char_char_traits_allocator_2 : Std.Element :=
  Std.Element.mk size_of_std_basic_string_char_char_traits_allocator false (fun p => std.basic_string_char_char_traits_allocator.basic_string_1006 p) (fun p q => std.basic_string_char_char_traits_allocator.basic_string_1022 p q) (fun p q => std.basic_string_char_char_traits_allocator.basic_string_1042 p q) (fun p q => discard (std.basic_string_char_char_traits_allocator.operatorIs_1237 p q)) (fun p q => discard (std.basic_string_char_char_traits_allocator.operatorIs_1250 p q)) (fun p => std.basic_string_char_char_traits_allocator.end_basic_string p)

/-- `a part of an object, from its arguments`, made here -/
def Std.made_11 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  std.basic_string_char_char_traits_allocator.basic_string_1082 p u1

/-- `a part of an object, from its arguments`, made here -/
def Std.made_12 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  sample.Large.Large_9 p u2

/-- `sample::Small`, as an element -/
def element_sample_Small : Std.Element :=
  Std.Element.mk size_of_sample_Small true (fun p => zero size_of_sample_Small p) (fun p q => copy size_of_sample_Small p q) (fun p q => copy size_of_sample_Small p q) (fun p q => copy size_of_sample_Small p q) (fun p q => copy size_of_sample_Small p q) (fun _ => pure ())

/-- `a part of an object, from its arguments`, made here -/
def Std.made_10 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  let t1 : UInt64 ← load UInt64 u2
  store p t1

/-- `a part of an object, from its arguments`, made here -/
def Std.made_9 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  std.basic_string_char_char_traits_allocator.basic_string_1082 p u1

/-- `a part of an object, from its arguments`, made here -/
def Std.made_7 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  std.basic_string_char_char_traits_allocator.basic_string_1082 p u1

/-- `a part of an object, from its arguments`, made here -/
def Std.made_8 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  let t1 : UInt64 ← load UInt64 u2
  store p t1

/-- `a part of an object, from its arguments`, made here -/
def Std.made_17 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  std.basic_string_char_char_traits_allocator.basic_string_1082 p u1

/-- `a part of an object, from its arguments`, made here -/
def Std.made_18 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  sample.Large.Large_9_2 p u2

/-- `a part of an object, from its arguments`, made here -/
def Std.made_15 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  std.basic_string_char_char_traits_allocator.basic_string_1082 p u1

/-- `a part of an object, from its arguments`, made here -/
def Std.made_16 (p : Ptr) (u1 : Ptr) (u2 : Ptr) : M Unit := do
  sample.Large.Large_9 p u2

/-- `std::__hash_map_iterator::operator==`, unordered_map:957 -/
def std.hash_map_iterator___hash_iterator.operatorIsIs (a0 : Ptr) (a1 : Ptr) : M Bool := do
  return (← Std.TableIterator.equal a0 a1)

/-- `std::__hash_map_iterator::operator++`, unordered_map:947 -/
def std.hash_map_iterator___hash_iterator.operatorPlusPlus_947 (this : Ptr) : M Ptr := do
  return (← Std.TableIterator.next this)

/-- `std::__hash_map_iterator::operator*`, unordered_map:944 -/
def std.hash_map_iterator___hash_iterator.operatorStar (this : Ptr) : M Ptr := do
  return (← Std.TableIterator.value this)

/-- `std::unordered_multimap::begin`, unordered_map:2032 -/
def std.unordered_multimap.begin_2032 (result : Ptr) (this : Ptr) : M Unit := do
  Std.Table.begin_ result this

/-- `std::unordered_multimap::end`, unordered_map:2033 -/
def std.unordered_multimap.end__2033 (result : Ptr) (this : Ptr) : M Unit := do
  Std.Table.end_ result this

/-- `std::unordered_multimap::unordered_multimap`, unordered_map:1908 -/
def std.unordered_multimap.unordered_multimap_1908 (this : Ptr) : M Unit := do
  Std.Table.empty this

/-- `std::equal_to::operator()`, __functional/operations.h:298 -/
def std.equal_to_string.operatorCall (this : Ptr) (x : Ptr) (y : Ptr) : M Bool := do
  let t1 : Bool ← std.operatorIsIs x y -- :299
  return t1

/-- `std::pair::pair`, __utility/pair.h:158 -/
def std.pair_string_Small.pair_158 (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Pair.ofBoth (second := 32) (make_first := fun p => Std.made_13 p a0 a1) (make_second := fun p => Std.made_14 p a0 a1) this

/-- `std::pair::~pair`, __utility/pair.h:63 -/
def std.pair_string_Large.end_pair (this : Ptr) : M Unit := do
  Std.Pair.finish (T1 := element_std_basic_string_char_char_traits_allocator_2) (T2 := element_sample_Large) (second := 32) this

/-- `std::pair::pair`, __utility/pair.h:158 -/
def std.pair_string_Large.pair_158 (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Pair.ofBoth (second := 32) (make_first := fun p => Std.made_11 p a0 a1) (make_second := fun p => Std.made_12 p a0 a1) this

/-- `std::pair::~pair`, __utility/pair.h:63 -/
def std.pair_string_Small.end_pair (this : Ptr) : M Unit := do
  Std.Pair.finish (T1 := element_std_basic_string_char_char_traits_allocator_2) (T2 := element_sample_Small) (second := 32) this

/-- `std::pair::~pair`, __utility/pair.h:63 -/
def std.pair_string_unsigned_long.end_pair_2 (this : Ptr) : M Unit := do
  Std.Pair.finish (T1 := element_std_basic_string_char_char_traits_allocator) (T2 := Std.Element.plain 8 "UInt64") (second := 32) this

/-- `std::pair::pair`, __utility/pair.h:79 -/
def std.pair_string_unsigned_long.pair_79 (this : Ptr) (a0 : Ptr) : M Unit := do
  Std.Pair.ofPair (T1 := element_std_basic_string_char_char_traits_allocator) (T2 := Std.Element.plain 8 "UInt64") (second := 32) this a0

/-- `std::pair::pair`, __utility/pair.h:80 -/
def std.pair_string_unsigned_long.pair_80 (this : Ptr) (a0 : Ptr) : M Unit := do
  Std.Pair.ofMoved (T1 := element_std_basic_string_char_char_traits_allocator) (T2 := Std.Element.plain 8 "UInt64") (second := 32) this a0

/-- `std::pair::pair`, __utility/pair.h:158 -/
def std.pair_string_unsigned_long.pair_158_4 (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Pair.ofBoth (second := 32) (make_first := fun p => Std.made_9 p a0 a1) (make_second := fun p => Std.made_10 p a0 a1) this

/-- `std::pair::pair`, __utility/pair.h:158 -/
def std.pair_string_unsigned_long.pair_158_3 (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Pair.ofBoth (second := 32) (make_first := fun p => Std.made_7 p a0 a1) (make_second := fun p => Std.made_8 p a0 a1) this

/-- `std::pair::~pair`, __utility/pair.h:63 -/
def std.pair_string_Large.end_pair_2 (this : Ptr) : M Unit := do
  Std.Pair.finish (T1 := element_std_basic_string_char_char_traits_allocator_2) (T2 := element_sample_Large) (second := 32) this

/-- `std::pair::pair`, __utility/pair.h:79 -/
def std.pair_string_Large.pair_79 (this : Ptr) (a0 : Ptr) : M Unit := do
  Std.Pair.ofPair (T1 := element_std_basic_string_char_char_traits_allocator_2) (T2 := element_sample_Large) (second := 32) this a0

/-- `std::pair::pair`, __utility/pair.h:80 -/
def std.pair_string_Large.pair_80 (this : Ptr) (a0 : Ptr) : M Unit := do
  Std.Pair.ofMoved (T1 := element_std_basic_string_char_char_traits_allocator_2) (T2 := element_sample_Large) (second := 32) this a0

/-- `std::pair::pair`, __utility/pair.h:158 -/
def std.pair_string_Large.pair_158_3 (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Pair.ofBoth (second := 32) (make_first := fun p => Std.made_17 p a0 a1) (make_second := fun p => Std.made_18 p a0 a1) this

/-- `std::pair::pair`, __utility/pair.h:158 -/
def std.pair_string_Large.pair_158_2 (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Pair.ofBoth (second := 32) (make_first := fun p => Std.made_15 p a0 a1) (make_second := fun p => Std.made_16 p a0 a1) this

/-- `std::pair::pair`, __utility/pair.h:136 -/
def std.pair_int_string.pair_136 (this : Ptr) : M Unit := do
  Std.Pair.empty (T1 := Std.Element.plain 4 "Int32") (T2 := element_std_basic_string_char_char_traits_allocator) (second := 8) this

/-- `std::pair::pair`, __utility/pair.h:136 -/
def std.pair_int_long.pair_136 (this : Ptr) : M Unit := do
  Std.Pair.empty (T1 := Std.Element.plain 4 "Int32") (T2 := Std.Element.plain 8 "Int64") (second := 8) this

/-- `std::pair::operator=`, __utility/pair.h:226 -/
def std.pair_int_long.operatorIs_226 (this : Ptr) (a0 : Ptr) : M Ptr := do
  return (← Std.Pair.assign (T1 := Std.Element.plain 4 "Int32") (T2 := Std.Element.plain 8 "Int64") (second := 8) this a0)

/-- `std::pair::operator=`, __utility/pair.h:235 -/
def std.pair_int_long.operatorIs_235 (this : Ptr) (a0 : Ptr) : M Ptr := do
  return (← Std.Pair.assignMoved (T1 := Std.Element.plain 4 "Int32") (T2 := Std.Element.plain 8 "Int64") (second := 8) this a0)

/-- `std::pair::~pair`, __utility/pair.h:63 -/
def std.pair_int_string.end_pair (this : Ptr) : M Unit := do
  Std.Pair.finish (T1 := Std.Element.plain 4 "Int32") (T2 := element_std_basic_string_char_char_traits_allocator) (second := 8) this

/-- `std::pair::operator=`, __utility/pair.h:226 -/
def std.pair_string_view_string_view.operatorIs_226 (this : Ptr) (a0 : Ptr) : M Ptr := do
  return (← Std.Pair.assign (T1 := element_std_basic_string_view_char_char_traits) (T2 := element_std_basic_string_view_char_char_traits) (second := 16) this a0)

/-- `std::pair::operator=`, __utility/pair.h:235 -/
def std.pair_string_view_string_view.operatorIs_235 (this : Ptr) (a0 : Ptr) : M Ptr := do
  return (← Std.Pair.assignMoved (T1 := element_std_basic_string_view_char_char_traits) (T2 := element_std_basic_string_view_char_char_traits) (second := 16) this a0)

/-- `std::pair::pair`, __utility/pair.h:158 -/
def std.pair_string_view_string_view.pair_158 (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Pair.ofBoth (second := 16) (make_first := fun p => Std.made p a0 a1) (make_second := fun p => Std.made_2 p a0 a1) this

/-- `std::get`, __utility/pair.h:615 -/
def std.get (a0 : Ptr) : M Ptr := do
  return (← Std.Pair.get (Ip := 0) (second := 16) a0)

/-- `std::get`, __utility/pair.h:615 -/
def std.get_2 (a0 : Ptr) : M Ptr := do
  return (← Std.Pair.get (Ip := 1) (second := 16) a0)

/-- `std::pair::pair`, __utility/pair.h:158 -/
def std.pair_string_unsigned_long.pair_158_2 (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Pair.ofBoth (second := 32) (make_first := fun p => Std.made_5 p a0 a1) (make_second := fun p => Std.made_6 p a0 a1) this

/-- `std::pair::~pair`, __utility/pair.h:63 -/
def std.pair_string_unsigned_long.end_pair (this : Ptr) : M Unit := do
  Std.Pair.finish (T1 := element_std_basic_string_char_char_traits_allocator) (T2 := Std.Element.plain 8 "UInt64") (second := 32) this

/-- `std::pair::pair`, __utility/pair.h:158 -/
def std.pair_string_unsigned_long.pair_158 (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Pair.ofBoth (second := 32) (make_first := fun p => Std.made_3 p a0 a1) (make_second := fun p => Std.made_4 p a0 a1) this

/-- `what `std::make_pair` calls`, made here -/
def Std.called_2 (result : Ptr) (t1' : Ptr) (t2' : Ptr) : M Unit := do
  std.pair_string_Small.pair_158 result t1' t2' -- :537
  return ()

/-- `std::pair`, as an element -/
def element_std_pair_string_unsigned_long_2 : Std.Element :=
  Std.Element.mk size_of_std_pair_string_unsigned_long_2 false (fun p => Std.Pair.empty (T1 := element_std_basic_string_char_char_traits_allocator) (T2 := (Std.Element.plain 8 "UInt64")) (second := 32) p) (fun p q => std.pair_string_unsigned_long.pair_79 p q) (fun p q => std.pair_string_unsigned_long.pair_80 p q) (fun _ _ => Std.noSuch "`pair` has none for `assign`") (fun _ _ => Std.noSuch "`pair` has none for `moveAssign`") (fun p => std.pair_string_unsigned_long.end_pair_2 p)

/-- `std::pair`, as an element -/
def element_std_pair_string_Large_2 : Std.Element :=
  Std.Element.mk size_of_std_pair_string_Large_2 false (fun p => Std.Pair.empty (T1 := element_std_basic_string_char_char_traits_allocator_2) (T2 := element_sample_Large) (second := 32) p) (fun p q => std.pair_string_Large.pair_79 p q) (fun p q => std.pair_string_Large.pair_80 p q) (fun _ _ => Std.noSuch "`pair` has none for `assign`") (fun _ _ => Std.noSuch "`pair` has none for `moveAssign`") (fun p => std.pair_string_Large.end_pair_2 p)

/-- `std::construct_at`, __memory/construct_at.h:38 -/
def std.construct_at_4 (location : Ptr) (args : Ptr) (args' : Ptr) : M Ptr := do
  let mut location' : Ptr := location
  let t1 : Ptr := location' -- :40
  blankOut size_of_std_pair_string_unsigned_long_2 t1
  std.pair_string_unsigned_long.pair_158_4 t1 args args'
  return t1

/-- `std::__construct_at`, __memory/construct_at.h:46 -/
def std.construct_at_3 (location : Ptr) (args : Ptr) (args' : Ptr) : M Ptr := do
  let mut location' : Ptr := location
  let t1 : Ptr ← std.construct_at_4 location' args args' -- :48
  return t1

/-- `std::construct_at`, __memory/construct_at.h:38 -/
def std.construct_at_2 (location : Ptr) (args : Ptr) (args' : Ptr) : M Ptr := do
  let mut location' : Ptr := location
  let t1 : Ptr := location' -- :40
  blankOut size_of_std_pair_string_unsigned_long_2 t1
  std.pair_string_unsigned_long.pair_158_3 t1 args args'
  return t1

/-- `std::__construct_at`, __memory/construct_at.h:46 -/
def std.construct_at (location : Ptr) (args : Ptr) (args' : Ptr) : M Ptr := do
  let mut location' : Ptr := location
  let t1 : Ptr ← std.construct_at_2 location' args args' -- :48
  return t1

/-- `std::construct_at`, __memory/construct_at.h:38 -/
def std.construct_at_8 (location : Ptr) (args : Ptr) (args' : Ptr) : M Ptr := do
  let mut location' : Ptr := location
  let t1 : Ptr := location' -- :40
  blankOut size_of_std_pair_string_Large_2 t1
  std.pair_string_Large.pair_158_3 t1 args args'
  return t1

/-- `std::__construct_at`, __memory/construct_at.h:46 -/
def std.construct_at_7 (location : Ptr) (args : Ptr) (args' : Ptr) : M Ptr := do
  let mut location' : Ptr := location
  let t1 : Ptr ← std.construct_at_8 location' args args' -- :48
  return t1

/-- `std::construct_at`, __memory/construct_at.h:38 -/
def std.construct_at_6 (location : Ptr) (args : Ptr) (args' : Ptr) : M Ptr := do
  let mut location' : Ptr := location
  let t1 : Ptr := location' -- :40
  blankOut size_of_std_pair_string_Large_2 t1
  std.pair_string_Large.pair_158_2 t1 args args'
  return t1

/-- `std::__construct_at`, __memory/construct_at.h:46 -/
def std.construct_at_5 (location : Ptr) (args : Ptr) (args' : Ptr) : M Ptr := do
  let mut location' : Ptr := location
  let t1 : Ptr ← std.construct_at_6 location' args args' -- :48
  return t1

/-- `std::pair`, as an element -/
def element_std_pair_int_long : Std.Element :=
  Std.Element.mk size_of_std_pair_int_long false (fun p => Std.Pair.empty (T1 := (Std.Element.plain 4 "Int32")) (T2 := (Std.Element.plain 8 "Int64")) (second := 8) p) (fun p q => copy size_of_std_pair_int_long p q) (fun p q => copy size_of_std_pair_int_long p q) (fun p q => discard (std.pair_int_long.operatorIs_226 p q)) (fun p q => discard (std.pair_int_long.operatorIs_235 p q)) (fun _ => pure ())

/-- `std::pair`, as an element -/
def element_std_pair_string_view_string_view : Std.Element :=
  Std.Element.mk size_of_std_pair_string_view_string_view false (fun p => Std.Pair.empty (T1 := element_std_basic_string_view_char_char_traits) (T2 := element_std_basic_string_view_char_char_traits) (second := 16) p) (fun p q => copy size_of_std_pair_string_view_string_view p q) (fun p q => copy size_of_std_pair_string_view_string_view p q) (fun p q => discard (std.pair_string_view_string_view.operatorIs_226 p q)) (fun p q => discard (std.pair_string_view_string_view.operatorIs_235 p q)) (fun _ => pure ())

/-- `what `std::make_pair` calls`, made here -/
def Std.called (result : Ptr) (t1' : Ptr) (t2' : Ptr) : M Unit := do
  std.pair_string_unsigned_long.pair_158_2 result t1' t2' -- :537
  return ()

/-- `std::make_pair`, __utility/pair.h:536 -/
def std.make_pair_2 (result : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Choice.pair (call := Std.called_2 result a0 a1)

/-- `std::unordered_multimap::emplace`, unordered_map:2076 -/
def std.unordered_multimap.emplace (result : Ptr) (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Table.emplaceMulti (value_type := element_std_pair_string_unsigned_long_2) (Hash := Std.Hash.text 1) (Pred := fun a0 a1 => do std.equal_to_string.operatorCall Ptr.null a0 a1) (make := fun p => discard (std.construct_at_3 p a0 a1)) (isText := true) result this

/-- `std::unordered_multimap::emplace`, unordered_map:2076 -/
def std.unordered_multimap.emplace_2 (result : Ptr) (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Table.emplaceMulti (value_type := element_std_pair_string_unsigned_long_2) (Hash := Std.Hash.text 1) (Pred := fun a0 a1 => do std.equal_to_string.operatorCall Ptr.null a0 a1) (make := fun p => discard (std.construct_at p a0 a1)) (isText := true) result this

/-- `std::unordered_multimap::~unordered_multimap`, unordered_map:1999 -/
def std.unordered_multimap.end_unordered_multimap (this : Ptr) : M Unit := do
  Std.Table.finish (value_type := element_std_pair_string_unsigned_long_2) this

/-- `std::unordered_multimap::emplace`, unordered_map:2076 -/
def std.unordered_multimap.emplace_3 (result : Ptr) (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Table.emplaceMulti (value_type := element_std_pair_string_Large_2) (Hash := Std.Hash.text 1) (Pred := fun a0 a1 => do std.equal_to_string.operatorCall Ptr.null a0 a1) (make := fun p => discard (std.construct_at_7 p a0 a1)) (isText := true) result this

/-- `std::unordered_multimap::emplace`, unordered_map:2076 -/
def std.unordered_multimap.emplace_4 (result : Ptr) (this : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Table.emplaceMulti (value_type := element_std_pair_string_Large_2) (Hash := Std.Hash.text 1) (Pred := fun a0 a1 => do std.equal_to_string.operatorCall Ptr.null a0 a1) (make := fun p => discard (std.construct_at_5 p a0 a1)) (isText := true) result this

/-- `std::unordered_multimap::~unordered_multimap`, unordered_map:1999 -/
def std.unordered_multimap.end_unordered_multimap_2 (this : Ptr) : M Unit := do
  Std.Table.finish (value_type := element_std_pair_string_Large_2) this

/-- `std::array::operator[]`, array:268 -/
def std.array_pair_2.operatorAt_268 (this : Ptr) (a0 : UInt64) : M Ptr := do
  return (← Std.Array.index (Tp := element_std_pair_int_long) (N := 2) this a0)

/-- `std::array::array`, array:175 -/
def std.array_pair_3.array_175 (this : Ptr) : M Unit := do
  Std.Array.empty (Tp := element_std_pair_string_view_string_view) (N := 3) this

/-- `std::array::operator[]`, array:268 -/
def std.array_pair_3.operatorAt_268 (this : Ptr) (a0 : UInt64) : M Ptr := do
  return (← Std.Array.index (Tp := element_std_pair_string_view_string_view) (N := 3) this a0)

/-- `std::array::begin`, array:213 -/
def std.array_pair_3.begin_213 (this : Ptr) : M Ptr := do
  return (← Std.Array.data this)

/-- `std::array::end`, array:227 -/
def std.array_pair_3.end__227 (this : Ptr) : M Ptr := do
  return (← Std.Array.end_ (Tp := element_std_pair_string_view_string_view) (N := 3) this)

/-- `std::make_pair`, __utility/pair.h:536 -/
def std.make_pair (result : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  Std.Choice.pair (call := Std.called result a0 a1)

/-- `sample::pairs`, joined/library/two.cc:5 -/
def sample.pairs_2 (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let p : Ptr ← alloc size_of_std_pair_string_Large -- :5
  let t1 : Ptr ← alloc size_of_sample_Large
  std.basic_string_char_char_traits_allocator.basic_string_1082 (t1 +ₚ at_sample_Large_name) (Ptr.to 5 0)
  store (t1 +ₚ at_sample_Large_n) n'
  std.pair_string_Large.pair_158 p (Ptr.to 2 0) t1
  sample.Large.end_Large t1
  let q : Ptr ← alloc size_of_std_pair_string_Small
  let t2 : Ptr ← alloc size_of_std_basic_string_char_char_traits_allocator
  std.basic_string_char_char_traits_allocator.basic_string_1082 t2 (Ptr.to 6 0)
  let t3 : Ptr ← alloc size_of_sample_Small
  store (t3 +ₚ at_sample_Small_n) (3 : Int32)
  std.make_pair_2 q t2 t3
  std.basic_string_char_char_traits_allocator.end_basic_string t2
  let t4 : UInt64 ← std.basic_string_char_char_traits_allocator.size (p +ₚ at_std_pair_string_Large_first)
  let t5 : Int32 ← load Int32 ((p +ₚ at_std_pair_string_Large_second) +ₚ at_sample_Large_n)
  let t6 : Int32 ← mul (cast Int32 t4) t5
  let t7 : UInt64 ← std.basic_string_char_char_traits_allocator.size ((p +ₚ at_std_pair_string_Large_second) +ₚ at_sample_Large_name)
  let t8 : Int32 ← add t6 (cast Int32 t7)
  let t9 : UInt64 ← std.basic_string_char_char_traits_allocator.size (q +ₚ at_std_pair_string_Small_first)
  let t10 : Int32 ← load Int32 ((q +ₚ at_std_pair_string_Small_second) +ₚ at_sample_Small_n)
  let t11 : Int32 ← mul (cast Int32 t9) t10
  let t12 : Int32 ← add t8 t11
  let t13 : Int32 := t12
  std.pair_string_Small.end_pair q
  std.pair_string_Large.end_pair p
  return t13

/-- `sample::pairs_there`, joined/library/two.cc:7 -/
def sample.pairs_there (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← sample.pairs_2 n' -- :7
  return t1

/-- `sample::sizes`, joined/library/two.cc:4 :4 -/
def sample.sizes_2.loop_4 (s₀ : Int32) (begin1 : Ptr) (end1 : Ptr) : M Int32 := do
  let mut s : Int32 := s₀
  for _ in Rounds.mk do -- :4
    let t5 : Bool ← std.hash_map_iterator___hash_iterator.operatorIsIs begin1 end1
    if !(!t5) then
      break
    let t6 : Ptr ← std.hash_map_iterator___hash_iterator.operatorStar begin1
    let p : Ptr := t6
    let t7 : Int32 ← load Int32 ((p +ₚ at_std_pair_string_Large_second_2) +ₚ at_sample_Large_n)
    let t8 : UInt64 ← std.basic_string_char_char_traits_allocator.size ((p +ₚ at_std_pair_string_Large_second_2) +ₚ at_sample_Large_name)
    let t9 : Int32 ← mul t7 (cast Int32 t8)
    let t10 : Int32 ← add s t9
    let t11 : Int32 := t10
    s := t11
    let t12 : Ptr ← std.hash_map_iterator___hash_iterator.operatorPlusPlus_947 begin1
  return s

/-- `sample::sizes`, joined/library/two.cc:4 -/
def sample.sizes_2 (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let all' : Ptr ← alloc size_of_std_unordered_multimap_2 -- :4
  std.unordered_multimap.unordered_multimap_1908 all'
  let k' : Ptr ← alloc size_of_sample_Large
  std.basic_string_char_char_traits_allocator.basic_string_1082 (k' +ₚ at_sample_Large_name) (Ptr.to 7 0)
  store (k' +ₚ at_sample_Large_n) n'
  let t1 : Ptr ← alloc size_of_std_hash_map_iterator___hash_iterator_2
  std.unordered_multimap.emplace_3 t1 all' (Ptr.to 4 0) k'
  let t2 : Ptr ← alloc size_of_std_hash_map_iterator___hash_iterator_2
  let t3 : Ptr ← alloc size_of_sample_Large
  std.basic_string_char_char_traits_allocator.basic_string_1082 (t3 +ₚ at_sample_Large_name) (Ptr.to 8 0)
  let t4 : Int32 ← add n' (1 : Int32)
  store (t3 +ₚ at_sample_Large_n) t4
  std.unordered_multimap.emplace_4 t2 all' (Ptr.to 4 0) t3
  sample.Large.end_Large t3
  let mut s : Int32 := (0 : Int32)
  let range1 : Ptr := all'
  let begin1 : Ptr ← alloc size_of_std_hash_map_iterator___hash_iterator_2
  std.unordered_multimap.begin_2032 begin1 range1
  let end1 : Ptr ← alloc size_of_std_hash_map_iterator___hash_iterator_2
  std.unordered_multimap.end__2033 end1 range1
  let loop_4 : Int32 ← sample.sizes_2.loop_4 s begin1 end1 -- :4
  s := loop_4
  let t13 : Int32 := s
  sample.Large.end_Large k'
  std.unordered_multimap.end_unordered_multimap_2 all'
  return t13

/-- `sample::sizes_there`, joined/library/two.cc:6 -/
def sample.sizes_there (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← sample.sizes_2 n' -- :6
  return t1

/-- `pair_of_numbers_without_values`, joined/library/one.cc:11 -/
def pair_of_numbers_without_values : M Int32 := do
  let p : Ptr ← alloc size_of_std_pair_int_string -- :11
  std.pair_int_string.pair_136 p
  let all' : Ptr ← alloc size_of_std_array_pair_2
  std.pair_int_long.pair_136 (all' +ₚ at_std_array_pair_2___elems)
  std.pair_int_long.pair_136 ((all' +ₚ at_std_array_pair_2___elems) +ₚ 16)
  let t1 : Int32 ← load Int32 (p +ₚ at_std_pair_int_string_first)
  let t2 : UInt64 ← std.basic_string_char_char_traits_allocator.size (p +ₚ at_std_pair_int_string_second)
  let t3 : Int32 ← add t1 (cast Int32 t2)
  let t4 : Ptr ← std.array_pair_2.operatorAt_268 all' (cast UInt64 (1 : Int32))
  let t5 : Int32 ← load Int32 (t4 +ₚ at_std_pair_int_long_first)
  let t6 : Int32 ← add t3 t5
  let t7 : Ptr ← std.array_pair_2.operatorAt_268 all' (cast UInt64 (0 : Int32))
  let t8 : Int64 ← load Int64 (t7 +ₚ at_std_pair_int_long_second)
  let t9 : Int32 ← add t6 (cast Int32 t8)
  let t10 : Int32 ← add t9 (5 : Int32)
  let t11 : Int32 := t10
  std.pair_int_string.end_pair p
  return t11

/-- `pairs_without_values`, joined/library/one.cc:10 :10 -/
def pairs_without_values.loop_10 (s₀ : Int32) (begin1₀ : Ptr) (end1 : Ptr) : M (Int32 × Ptr) := do
  let mut s : Int32 := s₀
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :10
    if !(begin1 != end1) then
      break
    let unnamed' : Ptr := begin1
    let t6 : Ptr ← std.get unnamed'
    let a : Ptr := t6
    let t7 : Ptr ← std.get_2 unnamed'
    let b : Ptr := t7
    let t8 : Int32 ← mul s (100 : Int32)
    let t9 : UInt64 ← std.basic_string_view_char_char_traits.size a
    let t10 : UInt64 ← std.basic_string_view_char_char_traits.size b
    let t11 : Int32 ← add t8 (cast Int32 ((t9 * (cast UInt64 (10 : Int32))) + t10))
    let t12 : Int32 := t11
    s := t12
    let t13 : Ptr := begin1
    let t14 : Ptr ← forward t13 1 32
    let t15 : Ptr := t14
    begin1 := t15
  return (s, begin1)

/-- `pairs_without_values`, joined/library/one.cc:10 -/
def pairs_without_values : M Int32 := do
  let all' : Ptr ← alloc size_of_std_array_pair_3 -- :10
  std.array_pair_3.array_175 all'
  let t1 : Ptr ← alloc size_of_std_pair_string_view_string_view
  std.pair_string_view_string_view.pair_158 t1 (Ptr.to 0 0) (Ptr.to 1 0)
  let t2 : Ptr ← std.array_pair_3.operatorAt_268 all' (cast UInt64 (1 : Int32))
  let t3 : Ptr ← std.pair_string_view_string_view.operatorIs_235 t2 t1
  let mut s : Int32 := (0 : Int32)
  let range1 : Ptr := all'
  let t4 : Ptr ← std.array_pair_3.begin_213 range1
  let mut begin1 : Ptr := t4
  let t5 : Ptr ← std.array_pair_3.end__227 range1
  let mut end1 : Ptr := t5
  let loop_10 : (Int32 × Ptr) ← pairs_without_values.loop_10 s begin1 end1 -- :10
  s := loop_10.1
  begin1 := loop_10.2
  return s

/-- `sample::pairs`, joined/library/one.cc:5 -/
def sample.pairs (n : Int32) : M Int32 := do
  let at_n : Ptr ← alloc 4
  store at_n n
  let p : Ptr ← alloc size_of_std_pair_string_unsigned_long -- :5
  std.pair_string_unsigned_long.pair_158 p (Ptr.to 2 0) at_n
  let q : Ptr ← alloc size_of_std_pair_string_unsigned_long
  let t1 : Ptr ← alloc size_of_std_basic_string_char_char_traits_allocator
  std.basic_string_char_char_traits_allocator.basic_string_1082 t1 (Ptr.to 3 0)
  let t2 : Ptr ← alloc 8
  store t2 (cast UInt64 (3 : Int32))
  std.make_pair q t1 t2
  std.basic_string_char_char_traits_allocator.end_basic_string t1
  let t3 : UInt64 ← std.basic_string_char_char_traits_allocator.size (p +ₚ at_std_pair_string_unsigned_long_first)
  let t4 : UInt64 ← load UInt64 (p +ₚ at_std_pair_string_unsigned_long_second)
  let t5 : UInt64 ← std.basic_string_char_char_traits_allocator.size (q +ₚ at_std_pair_string_unsigned_long_first)
  let t6 : UInt64 ← load UInt64 (q +ₚ at_std_pair_string_unsigned_long_second)
  let t7 : Int32 := (cast Int32 ((t3 * t4) + (t5 * t6)))
  std.pair_string_unsigned_long.end_pair q
  std.pair_string_unsigned_long.end_pair p
  return t7

/-- `pairs_of_both`, joined/library/one.cc:9 -/
def pairs_of_both (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← sample.pairs n' -- :9
  let t2 : Int32 ← mul t1 (1000 : Int32)
  let t3 : Int32 ← sample.pairs_there n'
  let t4 : Int32 ← add t2 t3
  return t4

/-- `sample::sizes`, joined/library/one.cc:4 :4 -/
def sample.sizes.loop_4 (s₀ : Int32) (begin1 : Ptr) (end1 : Ptr) : M Int32 := do
  let mut s : Int32 := s₀
  for _ in Rounds.mk do -- :4
    let t5 : Bool ← std.hash_map_iterator___hash_iterator.operatorIsIs begin1 end1
    if !(!t5) then
      break
    let t6 : Ptr ← std.hash_map_iterator___hash_iterator.operatorStar begin1
    let p : Ptr := t6
    let t7 : UInt64 ← load UInt64 (p +ₚ at_std_pair_string_unsigned_long_second_2)
    let t8 : UInt64 ← std.basic_string_char_char_traits_allocator.size (p +ₚ at_std_pair_string_unsigned_long_first_2)
    let t9 : Int32 ← mul (cast Int32 t7) (cast Int32 t8)
    let t10 : Int32 ← add s t9
    let t11 : Int32 := t10
    s := t11
    let t12 : Ptr ← std.hash_map_iterator___hash_iterator.operatorPlusPlus_947 begin1
  return s

/-- `sample::sizes`, joined/library/one.cc:4 -/
def sample.sizes (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let all' : Ptr ← alloc size_of_std_unordered_multimap -- :4
  std.unordered_multimap.unordered_multimap_1908 all'
  let k' : Ptr ← alloc 8
  store k' (cast UInt64 n')
  let t1 : Ptr ← alloc size_of_std_hash_map_iterator___hash_iterator
  std.unordered_multimap.emplace t1 all' (Ptr.to 4 0) k'
  let t2 : Ptr ← alloc size_of_std_hash_map_iterator___hash_iterator
  let t3 : Ptr ← alloc 8
  let t4 : UInt64 ← load UInt64 k'
  store t3 (t4 + (cast UInt64 (1 : Int32)))
  std.unordered_multimap.emplace_2 t2 all' (Ptr.to 4 0) t3
  let mut s : Int32 := (0 : Int32)
  let range1 : Ptr := all'
  let begin1 : Ptr ← alloc size_of_std_hash_map_iterator___hash_iterator
  std.unordered_multimap.begin_2032 begin1 range1
  let end1 : Ptr ← alloc size_of_std_hash_map_iterator___hash_iterator
  std.unordered_multimap.end__2033 end1 range1
  let loop_4 : Int32 ← sample.sizes.loop_4 s begin1 end1 -- :4
  s := loop_4
  let t13 : Int32 := s
  std.unordered_multimap.end_unordered_multimap all'
  return t13

/-- `filled_in_twice`, joined/library/one.cc:8 -/
def filled_in_twice (n : Int32) : M Int32 := do
  let mut n' : Int32 := n
  let t1 : Int32 ← sample.sizes n' -- :8
  let t2 : Int32 ← mul t1 (1000 : Int32)
  let t3 : Int32 ← sample.sizes_there n'
  let t4 : Int32 ← add t2 t3
  return t4

/-- One that is too deep never ends. -/
def never : Through where

/-- What they do, with the same for the calls in them. -/
def decided (outside : Outside) (through : Thunk Through) : Through where

/-- The calls with so many of them one in the other. -/
def deep (outside : Outside) : Nat → Thunk Through
  | 0 => Thunk.pure never
  | n + 1 => Thunk.mk fun _ => decided outside (deep outside n)

def through (outside : Outside) : Through := (deep outside 1099511627776).get

/-- What is done before `main`. -/
def begin_ (outside : Outside) : M Unit := do
  let through := through outside
  pure ()

/-- The calls, each with what the compiled program gives. -/
def calls (outside : Outside) : List (String × M String × String) := let through := through outside; [
  ("filled_in_twice 4", do return shown (← filled_in_twice (4 : Int32)), "0 27050")
  , ("filled_in_twice 7", do return shown (← filled_in_twice (7 : Int32)), "0 45083")
  , ("pairs_of_both 5", do return shown (← pairs_of_both (5 : Int32)), "0 26032")
  , ("pairs_without_values", do return shown (← pairs_without_values), "0 2300")
  , ("pair_of_numbers_without_values", do return shown (← pair_of_numbers_without_values), "0 5")
]

/-- What a call through a pointer does that leads to none of the program's own functions. -/
def others : Outside := {}

/-- spec 021 FR25: each call gives what the program gives that g++ makes of the two files. -/
def are_as_compiled : Bool := (calls others).all fun (_, call, wanted) => given variables (begin_ others) call == wanted

#guard are_as_compiled

end Node.Cpp.Forms.JoinedLibraryTest
