import NodeHost.Printed

/-! `crates/node-source/tests/openssl/memory.cc` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace NodeHost.Calls.MemoryTest

open Node.Cpp

section
variable [Surroundings]

/-- The place of `buf_mem_st::data`. -/
@[simp] abbrev at_buf_mem_st_data : Nat := 8

/-- The place of `buf_mem_st::flags`. -/
@[simp] abbrev at_buf_mem_st_flags : Nat := 24

/-- How many bytes a `buf_mem_st` has. -/
@[simp] abbrev size_of_buf_mem_st : Nat := 32

/-- How many bytes a `std::initializer_list<const char *>` has. -/
@[simp] abbrev size_of_std_initializer_list : Nat := 16

/-- How many bytes a `std::initializer_list<char *>` has. -/
@[simp] abbrev size_of_std_initializer_list_2 : Nat := 16

/-- How many bytes a `std::initializer_list<int>` has. -/
@[simp] abbrev size_of_std_initializer_list_int : Nat := 16

/-- What is called here and stands elsewhere, of `c`. -/
structure OutsideC where
  /-- `fflush` -/
  fflush : Ptr → M Int32
  /-- `stdout` -/
  place_of_stdout : M Ptr
  /-- `printf` -/
  printf : Ptr → Ptr → M Int32
  /-- `strstr` -/
  strstr : Ptr → Ptr → M Ptr

/-- What is called here and stands elsewhere, of `given`. -/
structure OutsideGiven where
  /-- `a function that others gave` -/
  byPointer_Int32_Int32_Ptr_Int32 : Ptr → Int32 → Int32 → Ptr → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Int32 : Ptr → Ptr → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Int32_Int32_Ptr_Int32 : Ptr → Ptr → Int32 → Int32 → Ptr → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Int32_Int64_Ptr_Int64 : Ptr → Ptr → Int32 → Int64 → Ptr → M Int64
  /-- `a function that others gave` -/
  byPointer_Ptr_Ptr_Int32 : Ptr → Ptr → Ptr → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Ptr_Int32_Int32 : Ptr → Ptr → Ptr → Int32 → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Ptr_Ptr_Ptr_Unit : Ptr → Ptr → Ptr → Ptr → Ptr → M Unit
  /-- `a function that others gave` -/
  byPointer_Ptr_Ptr_Unit : Ptr → Ptr → Ptr → M Unit
  /-- `a function that others gave` -/
  byPointer_Ptr_UInt64_Ptr_Int32 : Ptr → Ptr → UInt64 → Ptr → M Int32
  /-- `a function that others gave` -/
  byPointer_Ptr_Unit : Ptr → Ptr → M Unit
  /-- `a function that others gave` -/
  byPointer__Unit : Ptr → M Unit

/-- What is called here and stands elsewhere, of `openssl`. -/
structure OutsideOpenssl where
  /-- `BIO_ctrl` -/
  BIO_ctrl : Ptr → Int32 → Int64 → Ptr → M Int64
  /-- `BIO_free_all` -/
  BIO_free_all : Ptr → M Unit
  /-- `BIO_new` -/
  BIO_new : Ptr → M Ptr
  /-- `BIO_s_secmem` -/
  BIO_s_secmem : M Ptr
  /-- `BIO_write` -/
  BIO_write : Ptr → Ptr → Int32 → M Int32
  /-- `CRYPTO_clear_free` -/
  CRYPTO_clear_free : Ptr → UInt64 → Ptr → Int32 → M Unit
  /-- `CRYPTO_free` -/
  CRYPTO_free : Ptr → Ptr → Int32 → M Unit
  /-- `CRYPTO_malloc` -/
  CRYPTO_malloc : UInt64 → Ptr → Int32 → M Ptr
  /-- `CRYPTO_memcmp` -/
  CRYPTO_memcmp : Ptr → Ptr → UInt64 → M Int32
  /-- `CRYPTO_memdup` -/
  CRYPTO_memdup : Ptr → UInt64 → Ptr → Int32 → M Ptr
  /-- `CRYPTO_realloc` -/
  CRYPTO_realloc : Ptr → UInt64 → Ptr → Int32 → M Ptr
  /-- `CRYPTO_secure_allocated` -/
  CRYPTO_secure_allocated : Ptr → M Int32
  /-- `CRYPTO_secure_clear_free` -/
  CRYPTO_secure_clear_free : Ptr → UInt64 → Ptr → Int32 → M Unit
  /-- `CRYPTO_secure_malloc_init` -/
  CRYPTO_secure_malloc_init : UInt64 → UInt64 → M Int32
  /-- `CRYPTO_secure_malloc_initialized` -/
  CRYPTO_secure_malloc_initialized : M Int32
  /-- `CRYPTO_secure_used` -/
  CRYPTO_secure_used : M UInt64
  /-- `CRYPTO_secure_zalloc` -/
  CRYPTO_secure_zalloc : UInt64 → Ptr → Int32 → M Ptr
  /-- `CRYPTO_zalloc` -/
  CRYPTO_zalloc : UInt64 → Ptr → Int32 → M Ptr
  /-- `ERR_print_errors_cb` -/
  ERR_print_errors_cb : Ptr → Ptr → M Unit
  /-- `OBJ_nid2obj` -/
  OBJ_nid2obj : Int32 → M Ptr
  /-- `OBJ_nid2sn` -/
  OBJ_nid2sn : Int32 → M Ptr
  /-- `OBJ_obj2nid` -/
  OBJ_obj2nid : Ptr → M Int32
  /-- `OBJ_obj2txt` -/
  OBJ_obj2txt : Ptr → Int32 → Ptr → Int32 → M Int32
  /-- `OBJ_sn2nid` -/
  OBJ_sn2nid : Ptr → M Int32
  /-- `OPENSSL_cleanse` -/
  OPENSSL_cleanse : Ptr → UInt64 → M Unit
  /-- `OPENSSL_sk_delete` -/
  OPENSSL_sk_delete : Ptr → Int32 → M Ptr
  /-- `OPENSSL_sk_new_null` -/
  OPENSSL_sk_new_null : M Ptr
  /-- `OPENSSL_sk_num` -/
  OPENSSL_sk_num : Ptr → M Int32
  /-- `OPENSSL_sk_pop` -/
  OPENSSL_sk_pop : Ptr → M Ptr
  /-- `OPENSSL_sk_pop_free` -/
  OPENSSL_sk_pop_free : Ptr → Ptr → M Unit
  /-- `OPENSSL_sk_push` -/
  OPENSSL_sk_push : Ptr → Ptr → M Int32
  /-- `OPENSSL_sk_value` -/
  OPENSSL_sk_value : Ptr → Int32 → M Ptr

/-- What is called here and stands elsewhere, by whose it is. -/
structure Outside where
  c : OutsideC
  given : OutsideGiven
  openssl : OutsideOpenssl

/-- The calls that a pointer or an object decides. -/
structure Through where
  byPointer_Int32_Int32_Ptr_Int32 : Ptr → Int32 → Int32 → Ptr → M Int32
  byPointer_Ptr_Int32 : Ptr → Ptr → M Int32
  byPointer_Ptr_Int32_Int32_Ptr_Int32 : Ptr → Ptr → Int32 → Int32 → Ptr → M Int32
  byPointer_Ptr_Int32_Int64_Ptr_Int64 : Ptr → Ptr → Int32 → Int64 → Ptr → M Int64
  byPointer_Ptr_Ptr_Int32 : Ptr → Ptr → Ptr → M Int32
  byPointer_Ptr_Ptr_Int32_Int32 : Ptr → Ptr → Ptr → Int32 → M Int32
  byPointer_Ptr_Ptr_Ptr_Ptr_Unit : Ptr → Ptr → Ptr → Ptr → Ptr → M Unit
  byPointer_Ptr_Ptr_Unit : Ptr → Ptr → Ptr → M Unit
  byPointer_Ptr_UInt64_Ptr_Int32 : Ptr → Ptr → UInt64 → Ptr → M Int32
  byPointer_Ptr_Unit : Ptr → Ptr → M Unit
  byPointer__Unit : Ptr → M Unit

/-- The places from 0 on. -/
def cells_0 : List Object := [
  Node.Cpp.zeros 4,
  Node.Cpp.text 1 "objects",
  Node.Cpp.text 1 "NULL",
  Node.Cpp.text 1 "null",
  Node.Cpp.text 1 "UNDEF",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 "sha256",
  Node.Cpp.text 1 "SHA256",
  Node.Cpp.text 1 "AES-128-GCM",
  Node.Cpp.text 1 "id-aes128-GCM",
  Node.Cpp.text 1 "sha256 ",
  Node.Cpp.text 1 "stacks",
  Node.Cpp.text 1 "a",
  Node.Cpp.text 1 "b",
  Node.Cpp.text 1 "c",
  Node.Cpp.text 1 "d",
  Node.Cpp.text 1 "|%s",
  Node.Cpp.text 1 "BIO",
  Node.Cpp.text 1 "no heap",
  Node.Cpp.text 1 "crates/node-source/tests/openssl/memory.cc",
  Node.Cpp.text 1 "heap",
  Node.Cpp.text 1 "sizes",
  Node.Cpp.text 1 "halves",
  Node.Cpp.text 1 "plain",
  Node.Cpp.text 1 "abc",
  Node.Cpp.text 1 "abcdef",
  Node.Cpp.text 1 "compare",
  Node.Cpp.text 1 "aBcdefghijklmnopqrstuvwxyz",
  Node.Cpp.text 1 "aXcdefghijklmnopqrstuvwxyz",
  Node.Cpp.text 1 "abcdefghijklmnopqrstuvwxyz",
  Node.Cpp.text 1 "\n",
  Node.Cpp.text 1 ":error:",
  Node.Cpp.text 1 " (%.8s",
  Node.Cpp.text 1 "%s%.*s)",
  Node.Cpp.text 1 " ",
  Node.Cpp.text 1 "%02x",
  Node.Cpp.text 1 " %s",
  Node.Cpp.text 1 " %ld"]

/-- The variables of the program, and its texts. -/
def variables : Store := (List.flatten [cells_0]).toArray

/-- `std::initializer_list::begin`, initializer_list:83 -/
def std.initializer_list.begin (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.begin this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_int.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 4 "Int32") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "Ptr") this)

/-- `(anonymous namespace)::End`, openssl/said.h:31 -/
def unnamed.End (outside : Outside) : M Unit := do
  outside.openssl.ERR_print_errors_cb (Ptr.code 1) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 30 0) t1
  let t3 : Ptr ← outside.c.place_of_stdout -- :34
  let t4 : Ptr ← load Ptr t3
  let t5 : Int32 ← outside.c.fflush t4

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 37 0) t1

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 3 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 36 0) t2

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 :17 -/
def unnamed.Bytes.loop_17 (outside : Outside) (p' : Ptr) (n' : UInt64) (i₀ : UInt64) : M UInt64 := do
  let mut i : UInt64 := i₀
  for _ in Rounds.mk do -- :17
    if !(decide (i < n')) then
      break
    let t3 : Ptr ← forward p' (toInt i) 1
    let t4 : UInt8 ← load UInt8 t3
    let t5 : Ptr ← alloc 8
    store t5 (cast Int32 t4)
    let t6 : Int32 ← outside.c.printf (Ptr.to 35 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 34 0) t1
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :17
  let loop_17 : UInt64 ← unnamed.Bytes.loop_17 outside p' n' i -- :17
  i := loop_17

/-- `(anonymous namespace)::Error`, openssl/said.h:21 :24 -/
def unnamed.Error.loop_24 (p₀ : Ptr) (colons₀ : Int32) : M (Ptr × Int32) := do
  let mut p : Ptr := p₀
  let mut colons : Int32 := colons₀
  for _ in Rounds.mk do -- :24
    if !(decide (colons < (6 : Int32))) then
      break
    let t5 : Int8 ← load Int8 p
    let t6 : Int32 ← add colons (cast Int32 ((cast Int32 t5) == (cast Int32 (58 : Int8))))
    let t7 : Int32 := t6
    colons := t7
    let t8 : Ptr := p
    let t9 : Ptr ← forward t8 1 1
    let t10 : Ptr := t9
    p := t10
  return (p, colons)

/-- `(anonymous namespace)::Error`, openssl/said.h:21 -/
def unnamed.Error (outside : Outside) (line : Ptr) (size : UInt64) (unnamed' : Ptr) : M Int32 := do
  let mut line' : Ptr := line
  let mut size' : UInt64 := size
  let mut unnamed'2 : Ptr := unnamed'
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 31 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 32 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 5 0) else (Ptr.to 34 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 33 0) t15
  return (1 : Int32) -- :27

/-- `(anonymous namespace)::Finish`, openssl/memory.cc:141 -/
def unnamed.Finish (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let t1 : Int32 ← load Int32 (Ptr.to 0 0) -- :142
  let t2 : Int32 ← add t1 (1 : Int32)
  let t3 : Int32 := t2
  store (Ptr.to 0 0) t3
  let t4 : Ptr ← alloc 8 -- :143
  store t4 own'
  let t5 : Int32 ← outside.c.printf (Ptr.to 16 0) t4

/-- `a call through a pointer`, made here -/
def called.byPointer_Int32_Int32_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Int32) (a1 : Int32) (a2 : Ptr) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Int32_Int32_Ptr_Int32 f a0 a1 a2)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32 f a0)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Int32_Int32_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Int32) (a2 : Int32) (a3 : Ptr) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32_Int32_Ptr_Int32 f a0 a1 a2 a3)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Int32_Int64_Ptr_Int64 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Int32) (a2 : Int64) (a3 : Ptr) : M Int64 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Int32_Int64_Ptr_Int64 f a0 a1 a2 a3)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Ptr_Int32 f a0 a1)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Int32_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) (a2 : Int32) : M Int32 := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Ptr_Int32_Int32 f a0 a1 a2)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Ptr_Ptr_Unit (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) (a2 : Ptr) (a3 : Ptr) : M Unit := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Ptr_Ptr_Ptr_Unit f a0 a1 a2 a3)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Ptr_Unit (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : Ptr) : M Unit := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Ptr_Unit f a0 a1)

/-- `a call through a pointer`, made here -/
def called.byPointer__Unit (outside : Outside) (f : Ptr) : M Unit := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer__Unit f)

/-- `(anonymous namespace)::InBio`, openssl/memory.cc:118 :125 -/
def unnamed.InBio.loop_125 (outside : Outside) (before_ : UInt64) (bio : Ptr) (text : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :125
    if !(begin1 != end1) then
      break
    let t10 : Int32 ← load Int32 begin1
    let mut n : Int32 := t10
    let t11 : Int32 ← outside.openssl.BIO_write bio text n -- :126
    unnamed.N outside (cast Int64 t11)
    let t12 : UInt64 ← outside.openssl.CRYPTO_secure_used -- :127
    unnamed.N outside (cast Int64 (t12 - before_))
    let t13 : Int64 ← outside.openssl.BIO_ctrl bio (10 : Int32) (cast Int64 (0 : Int32)) Ptr.null -- :128
    unnamed.N outside (cast Int64 (cast Int32 t13))
    let t14 : Ptr := begin1
    let t15 : Ptr ← forward t14 1 4
    let t16 : Ptr := t15
    begin1 := t16
  return begin1

/-- `(anonymous namespace)::InBio`, openssl/memory.cc:118 -/
def unnamed.InBio (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 17 0) -- :119
  let t1 : UInt64 ← outside.openssl.CRYPTO_secure_used -- :120
  let mut before_ : UInt64 := t1
  let t2 : Ptr ← outside.openssl.BIO_s_secmem -- :121
  let t3 : Ptr ← outside.openssl.BIO_new t2
  let mut bio : Ptr := t3
  let t4 : UInt64 ← outside.openssl.CRYPTO_secure_used -- :122
  unnamed.N outside (cast Int64 (t4 - before_))
  let text : Ptr ← alloc 40 -- :123
  let t5 : Ptr ← Library.memset text (cast Int32 (116 : Int8)) (40 : UInt64) -- :124
  let t6 : Ptr ← alloc size_of_std_initializer_list_int -- :125
  let t7 : Ptr ← alloc 40
  store t7 (1 : Int32)
  store (t7 +ₚ 4) (20 : Int32)
  store (t7 +ₚ 8) (3 : Int32)
  store (t7 +ₚ 12) (40 : Int32)
  store (t7 +ₚ 16) (40 : Int32)
  store (t7 +ₚ 20) (40 : Int32)
  store (t7 +ₚ 24) (40 : Int32)
  store (t7 +ₚ 28) (40 : Int32)
  store (t7 +ₚ 32) (40 : Int32)
  store (t7 +ₚ 36) (40 : Int32)
  store t6 t7
  store (t6 +ₚ 8) (10 : UInt64)
  let range1 : Ptr := t6
  let t8 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t8
  let t9 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t9
  let loop_125 : Ptr ← unnamed.InBio.loop_125 outside before_ bio text begin1 end1 -- :125
  begin1 := loop_125
  unnamed.End outside -- :130
  let memory : Ptr ← alloc 8 -- :131
  store memory Ptr.null
  let t17 : Int64 ← outside.openssl.BIO_ctrl bio (115 : Int32) (cast Int64 (0 : Int32)) memory -- :132
  unnamed.N outside t17
  let t18 : Ptr ← load Ptr memory -- :133
  let t19 : Ptr ← load Ptr (t18 +ₚ at_buf_mem_st_data)
  let t20 : Int32 ← outside.openssl.CRYPTO_secure_allocated t19
  unnamed.N outside (cast Int64 t20)
  let t21 : Ptr ← load Ptr memory -- :134
  let t22 : UInt64 ← load UInt64 (t21 +ₚ at_buf_mem_st_flags)
  unnamed.N outside (cast Int64 t22)
  outside.openssl.BIO_free_all bio -- :135
  let t23 : UInt64 ← outside.openssl.CRYPTO_secure_used -- :136
  unnamed.N outside (cast Int64 (t23 - before_))
  unnamed.End outside -- :137

/-- `(anonymous namespace)::Objects`, openssl/memory.cc:177 :189 -/
def unnamed.Objects.loop_189 (outside : Outside) (out'2 : Ptr) (size : Int32) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :189
    if !(begin2 != end2) then
      break
    let t31 : Int32 ← load Int32 begin2
    let mut onlyNumbers : Int32 := t31
    let t32 : Ptr ← Library.memset out'2 (cast Int32 (120 : Int8)) (20 : UInt64) -- :190
    let t33 : Ptr ← outside.openssl.OBJ_nid2obj (672 : Int32) -- :191
    let t34 : Int32 ← outside.openssl.OBJ_obj2txt out'2 size t33 onlyNumbers
    unnamed.N outside (cast Int64 t34)
    unnamed.Bytes outside out'2 (cast UInt64 (20 : Int32)) -- :192
    let t35 : Ptr := begin2
    let t36 : Ptr ← forward t35 1 4
    let t37 : Ptr := t36
    begin2 := t37
  return begin2

/-- `(anonymous namespace)::Objects`, openssl/memory.cc:177 :188 -/
def unnamed.Objects.loop_188 (outside : Outside) (out'2 : Ptr) (begin1'2₀ : Ptr) (end1'2 : Ptr) : M Ptr := do
  let mut begin1'2 : Ptr := begin1'2₀
  for _ in Rounds.mk do -- :188
    if !(begin1'2 != end1'2) then
      break
    let t26 : Int32 ← load Int32 begin1'2
    let mut size : Int32 := t26
    let t27 : Ptr ← alloc size_of_std_initializer_list_int -- :189
    let t28 : Ptr ← alloc 8
    store t28 (0 : Int32)
    store (t28 +ₚ 4) (1 : Int32)
    store t27 t28
    store (t27 +ₚ 8) (2 : UInt64)
    let range2 : Ptr := t27
    let t29 : Ptr ← std.initializer_list.begin range2
    let mut begin2 : Ptr := t29
    let t30 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t30
    let loop_189 : Ptr ← unnamed.Objects.loop_189 outside out'2 size begin2 end2 -- :189
    begin2 := loop_189
    let t38 : Ptr := begin1'2
    let t39 : Ptr ← forward t38 1 4
    let t40 : Ptr := t39
    begin1'2 := t40
  return begin1'2

/-- `(anonymous namespace)::Objects`, openssl/memory.cc:177 :186 -/
def unnamed.Objects.from_186 (outside : Outside) : M Unit := do
  unnamed.End outside -- :186
  let out'2 : Ptr ← alloc 20 -- :187
  let t22 : Ptr ← alloc size_of_std_initializer_list_int -- :188
  let t23 : Ptr ← alloc 16
  store t23 (20 : Int32)
  store (t23 +ₚ 4) (4 : Int32)
  store (t23 +ₚ 8) (1 : Int32)
  store (t23 +ₚ 12) (0 : Int32)
  store t22 t23
  store (t22 +ₚ 8) (4 : UInt64)
  let range1'2 : Ptr := t22
  let t24 : Ptr ← std.initializer_list.begin range1'2
  let mut begin1'2 : Ptr := t24
  let t25 : Ptr ← std.initializer_list_int.end_ range1'2
  let mut end1'2 : Ptr := t25
  let loop_188 : Ptr ← unnamed.Objects.loop_188 outside out'2 begin1'2 end1'2 -- :188
  begin1'2 := loop_188
  let t41 : Ptr ← outside.openssl.OBJ_nid2obj (672 : Int32) -- :195
  let t42 : Int32 ← outside.openssl.OBJ_obj2txt Ptr.null (20 : Int32) t41 (1 : Int32)
  unnamed.N outside (cast Int64 t42)
  let t43 : Int32 ← outside.openssl.OBJ_obj2txt out'2 (20 : Int32) Ptr.null (1 : Int32) -- :196
  unnamed.N outside (cast Int64 t43)
  let t44 : Ptr ← outside.openssl.OBJ_nid2obj (0 : Int32) -- :197
  let t45 : Int32 ← outside.openssl.OBJ_obj2txt out'2 (20 : Int32) t44 (0 : Int32)
  unnamed.N outside (cast Int64 t45)
  unnamed.End outside -- :198
  return ()

/-- `(anonymous namespace)::Objects`, openssl/memory.cc:177 :179 -/
def unnamed.Objects.loop_179 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :179
    if !(begin1 != end1) then
      break
    let t5 : Ptr ← load Ptr begin1
    let mut name : Ptr := t5
    let t6 : Int32 ← outside.openssl.OBJ_sn2nid name
    unnamed.N outside (cast Int64 t6)
    let t7 : Ptr := begin1
    let t8 : Ptr ← forward t7 1 8
    let t9 : Ptr := t8
    begin1 := t9
  return begin1

/-- `(anonymous namespace)::Objects`, openssl/memory.cc:177 :180 -/
def unnamed.Objects.loop_180 (outside : Outside) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :180
    if !(begin1' != end1') then
      break
    let t15 : Int32 ← load Int32 begin1'
    let mut n : Int32 := t15
    let t16 : Ptr ← outside.openssl.OBJ_nid2obj n -- :181
    unnamed.N outside (cast Int64 (t16 != Ptr.null))
    let t17 : Ptr ← outside.openssl.OBJ_nid2sn n -- :182
    unnamed.S outside t17
    let t18 : Ptr := begin1'
    let t19 : Ptr ← forward t18 1 4
    let t20 : Ptr := t19
    begin1' := t20
  return begin1'

/-- `(anonymous namespace)::Objects`, openssl/memory.cc:177 -/
def unnamed.Objects (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 1 0) -- :178
  let t1 : Ptr ← alloc size_of_std_initializer_list -- :179
  let t2 : Ptr ← alloc 72
  store t2 (Ptr.to 2 0)
  store (t2 +ₚ 8) (Ptr.to 3 0)
  store (t2 +ₚ 16) (Ptr.to 4 0)
  store (t2 +ₚ 24) (Ptr.to 5 0)
  store (t2 +ₚ 32) (Ptr.to 6 0)
  store (t2 +ₚ 40) (Ptr.to 7 0)
  store (t2 +ₚ 48) (Ptr.to 8 0)
  store (t2 +ₚ 56) (Ptr.to 9 0)
  store (t2 +ₚ 64) (Ptr.to 10 0)
  store t1 t2
  store (t1 +ₚ 8) (9 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t4
  let loop_179 : Ptr ← unnamed.Objects.loop_179 outside begin1 end1 -- :179
  begin1 := loop_179
  let t10 : Ptr ← alloc size_of_std_initializer_list_int -- :180
  let t11 : Ptr ← alloc 20
  store t11 (0 : Int32)
  let t12 : Int32 ← negate (1 : Int32)
  store (t11 +ₚ 4) t12
  store (t11 +ₚ 8) (1323 : Int32)
  store (t11 +ₚ 12) (404 : Int32)
  store (t11 +ₚ 16) (100000 : Int32)
  store t10 t11
  store (t10 +ₚ 8) (5 : UInt64)
  let range1' : Ptr := t10
  let t13 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t13
  let t14 : Ptr ← std.initializer_list_int.end_ range1'
  let mut end1' : Ptr := t14
  let loop_180 : Ptr ← unnamed.Objects.loop_180 outside begin1' end1' -- :180
  begin1' := loop_180
  unnamed.End outside -- :184
  let t21 : Int32 ← outside.openssl.OBJ_obj2nid Ptr.null -- :185
  unnamed.N outside (cast Int64 t21)
  let from_186 : Unit ← unnamed.Objects.from_186 outside -- :186
  return from_186

/-- `(anonymous namespace)::Plain`, openssl/memory.cc:13 :44 -/
def unnamed.Plain.loop_44 (outside : Outside) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :44
    if !(begin1' != end1') then
      break
    let t33 : Int32 ← load Int32 begin1'
    let mut n' : UInt64 := (cast UInt64 t33)
    let t34 : Int32 ← outside.openssl.CRYPTO_memcmp (Ptr.to 29 0) (Ptr.to 29 0) n'
    unnamed.N outside (cast Int64 t34)
    let t35 : Ptr := begin1'
    let t36 : Ptr ← forward t35 1 4
    let t37 : Ptr := t36
    begin1' := t37
  return begin1'

/-- `(anonymous namespace)::Plain`, openssl/memory.cc:13 :44 -/
def unnamed.Plain.from_44 (outside : Outside) : M Unit := do
  let t29 : Ptr ← alloc size_of_std_initializer_list_int -- :44
  let t30 : Ptr ← alloc 32
  store t30 (0 : Int32)
  store (t30 +ₚ 4) (1 : Int32)
  store (t30 +ₚ 8) (2 : Int32)
  store (t30 +ₚ 12) (3 : Int32)
  store (t30 +ₚ 16) (15 : Int32)
  store (t30 +ₚ 20) (16 : Int32)
  store (t30 +ₚ 24) (17 : Int32)
  store (t30 +ₚ 28) (20 : Int32)
  store t29 t30
  store (t29 +ₚ 8) (8 : UInt64)
  let range1' : Ptr := t29
  let t31 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t31
  let t32 : Ptr ← std.initializer_list_int.end_ range1'
  let mut end1' : Ptr := t32
  let loop_44 : Ptr ← unnamed.Plain.loop_44 outside begin1' end1' -- :44
  begin1' := loop_44
  unnamed.End outside -- :45
  return ()

/-- `(anonymous namespace)::Plain`, openssl/memory.cc:13 :43 -/
def unnamed.Plain.loop_43 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :43
    if !(begin1 != end1) then
      break
    let t24 : Int32 ← load Int32 begin1
    let mut n : UInt64 := (cast UInt64 t24)
    let t25 : Int32 ← outside.openssl.CRYPTO_memcmp (Ptr.to 27 0) (Ptr.to 28 0) n
    unnamed.N outside (cast Int64 t25)
    let t26 : Ptr := begin1
    let t27 : Ptr ← forward t26 1 4
    let t28 : Ptr := t27
    begin1 := t28
  return begin1

/-- `(anonymous namespace)::Plain`, openssl/memory.cc:13 -/
def unnamed.Plain (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 23 0) -- :14
  let t1 : Ptr ← outside.openssl.CRYPTO_malloc (cast UInt64 (0 : Int32)) (Ptr.to 19 0) (15 : Int32) -- :15
  unnamed.N outside (cast Int64 (t1 == Ptr.null))
  let t2 : Ptr ← outside.openssl.CRYPTO_zalloc (cast UInt64 (0 : Int32)) (Ptr.to 19 0) (16 : Int32) -- :16
  unnamed.N outside (cast Int64 (t2 == Ptr.null))
  unnamed.End outside -- :17
  let t3 : UInt64 ← shiftLeft (cast UInt64 (1 : Int32)) (60 : Int32) -- :18
  let t4 : Ptr ← outside.openssl.CRYPTO_malloc t3 (Ptr.to 19 0) (18 : Int32)
  unnamed.N outside (cast Int64 (t4 == Ptr.null))
  unnamed.End outside -- :19
  let t5 : UInt64 ← shiftLeft (cast UInt64 (1 : Int32)) (60 : Int32) -- :20
  let t6 : Ptr ← outside.openssl.CRYPTO_zalloc t5 (Ptr.to 19 0) (20 : Int32)
  unnamed.N outside (cast Int64 (t6 == Ptr.null))
  unnamed.End outside -- :21
  let t7 : Ptr ← outside.openssl.CRYPTO_memdup Ptr.null (cast UInt64 (3 : Int32)) (Ptr.to 19 0) (22 : Int32) -- :22
  unnamed.N outside (cast Int64 (t7 == Ptr.null))
  let t8 : Ptr ← outside.openssl.CRYPTO_memdup (Ptr.to 24 0) (cast UInt64 (0 : Int32)) (Ptr.to 19 0) (23 : Int32) -- :23
  unnamed.N outside (cast Int64 (t8 == Ptr.null))
  let t9 : Ptr ← outside.openssl.CRYPTO_memdup (Ptr.to 24 0) (cast UInt64 (2147483647 : Int32)) (Ptr.to 19 0) (24 : Int32) -- :24
  unnamed.N outside (cast Int64 (t9 == Ptr.null))
  unnamed.End outside -- :25
  let t10 : Ptr ← outside.openssl.CRYPTO_memdup (Ptr.to 25 0) (cast UInt64 (6 : Int32)) (Ptr.to 19 0) (26 : Int32) -- :26
  let mut own : Ptr := t10
  unnamed.Bytes outside own (cast UInt64 (6 : Int32)) -- :27
  let t11 : Ptr ← outside.openssl.CRYPTO_realloc own (cast UInt64 (4 : Int32)) (Ptr.to 19 0) (28 : Int32) -- :28
  let t12 : Ptr := t11
  own := t12
  unnamed.Bytes outside own (cast UInt64 (4 : Int32)) -- :29
  let t13 : Ptr ← outside.openssl.CRYPTO_realloc own (cast UInt64 (100 : Int32)) (Ptr.to 19 0) (30 : Int32) -- :30
  let t14 : Ptr := t13
  own := t14
  unnamed.Bytes outside own (cast UInt64 (4 : Int32)) -- :31
  let t15 : UInt64 ← shiftLeft (cast UInt64 (1 : Int32)) (60 : Int32) -- :32
  let t16 : Ptr ← outside.openssl.CRYPTO_realloc own t15 (Ptr.to 19 0) (32 : Int32)
  unnamed.N outside (cast Int64 (t16 == Ptr.null))
  unnamed.End outside -- :33
  let t17 : Ptr ← outside.openssl.CRYPTO_realloc own (cast UInt64 (0 : Int32)) (Ptr.to 19 0) (34 : Int32) -- :34
  unnamed.N outside (cast Int64 (t17 == Ptr.null))
  outside.openssl.CRYPTO_free Ptr.null (Ptr.to 19 0) (35 : Int32) -- :35
  outside.openssl.CRYPTO_clear_free Ptr.null (cast UInt64 (3 : Int32)) (Ptr.to 19 0) (36 : Int32) -- :36
  let t18 : Ptr ← outside.openssl.CRYPTO_zalloc (cast UInt64 (5 : Int32)) (Ptr.to 19 0) (37 : Int32) -- :37
  outside.openssl.CRYPTO_clear_free t18 (cast UInt64 (5 : Int32)) (Ptr.to 19 0) (37 : Int32)
  let text : Ptr ← alloc 7 -- :38
  copy 7 text (Ptr.to 25 0)
  let t19 : Ptr ← forward text (toInt (1 : Int32)) 1 -- :39
  outside.openssl.OPENSSL_cleanse t19 (cast UInt64 (3 : Int32))
  unnamed.Bytes outside text (cast UInt64 (7 : Int32)) -- :40
  unnamed.End outside -- :41
  unnamed.S outside (Ptr.to 26 0) -- :42
  let t20 : Ptr ← alloc size_of_std_initializer_list_int -- :43
  let t21 : Ptr ← alloc 32
  store t21 (0 : Int32)
  store (t21 +ₚ 4) (1 : Int32)
  store (t21 +ₚ 8) (2 : Int32)
  store (t21 +ₚ 12) (3 : Int32)
  store (t21 +ₚ 16) (15 : Int32)
  store (t21 +ₚ 20) (16 : Int32)
  store (t21 +ₚ 24) (17 : Int32)
  store (t21 +ₚ 28) (20 : Int32)
  store t20 t21
  store (t20 +ₚ 8) (8 : UInt64)
  let range1 : Ptr := t20
  let t22 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t22
  let t23 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t23
  let loop_43 : Ptr ← unnamed.Plain.loop_43 outside begin1 end1 -- :43
  begin1 := loop_43
  let from_44 : Unit ← unnamed.Plain.from_44 outside -- :44
  return from_44

/-- `(anonymous namespace)::Give`, openssl/memory.cc:55 -/
def unnamed.Give (outside : Outside) (own : Ptr) (n : UInt64) : M Unit := do
  let mut own' : Ptr := own
  let mut n' : UInt64 := n
  outside.openssl.CRYPTO_secure_clear_free own' n' (Ptr.to 19 0) (56 : Int32) -- :56
  let t1 : UInt64 ← outside.openssl.CRYPTO_secure_used -- :57
  unnamed.N outside (cast Int64 t1)

/-- `(anonymous namespace)::Secrets`, openssl/memory.cc:60 :105 -/
def unnamed.Secrets.loop_105 (outside : Outside) (all : Ptr) (begin1'3₀ : Ptr) (end1'3 : Ptr) : M Ptr := do
  let mut begin1'3 : Ptr := begin1'3₀
  for _ in Rounds.mk do -- :105
    if !(begin1'3 != end1'3) then
      break
    let t72 : Int32 ← load Int32 begin1'3
    let mut k'3 : Int32 := t72
    let t73 : Ptr ← forward all (toInt k'3) 8
    let t74 : Ptr ← load Ptr t73
    unnamed.Give outside t74 (cast UInt64 (64 : Int32))
    let t75 : Ptr := begin1'3
    let t76 : Ptr ← forward t75 1 4
    let t77 : Ptr := t76
    begin1'3 := t77
  return begin1'3

/-- `(anonymous namespace)::Take`, openssl/memory.cc:49 -/
def unnamed.Take (outside : Outside) (n : UInt64) : M Ptr := do
  let mut n' : UInt64 := n
  let t1 : Ptr ← outside.openssl.CRYPTO_secure_zalloc n' (Ptr.to 19 0) (50 : Int32) -- :50
  let mut own : Ptr := t1
  unnamed.N outside (cast Int64 (own != Ptr.null)) -- :51
  let t2 : UInt64 ← outside.openssl.CRYPTO_secure_used -- :52
  unnamed.N outside (cast Int64 t2)
  return own -- :53

/-- `(anonymous namespace)::Secrets`, openssl/memory.cc:60 :106 -/
def unnamed.Secrets.loop_106 (outside : Outside) (begin1'4₀ : Ptr) (end1'4 : Ptr) : M Ptr := do
  let mut begin1'4 : Ptr := begin1'4₀
  for _ in Rounds.mk do -- :106
    if !(begin1'4 != end1'4) then
      break
    let t82 : Int32 ← load Int32 begin1'4
    let mut n' : UInt64 := (cast UInt64 t82)
    let t83 : Ptr ← unnamed.Take outside n' -- :107
    let mut own : Ptr := t83
    unnamed.N outside (cast Int64 (own != Ptr.null)) -- :108
    if ((own != Ptr.null) && (n' == (cast UInt64 (256 : Int32)))) then -- :109
      unnamed.Give outside own n'
    let t84 : Ptr := begin1'4
    let t85 : Ptr ← forward t84 1 4
    let t86 : Ptr := t85
    begin1'4 := t86
  return begin1'4

/-- `(anonymous namespace)::Secrets`, openssl/memory.cc:60 :103 -/
def unnamed.Secrets.from_103 (outside : Outside) (all : Ptr) (whole : Ptr) : M Unit := do
  let t65 : Ptr ← unnamed.Take outside (cast UInt64 (128 : Int32)) -- :103
  let t66 : Ptr ← forward all (toInt (1 : Int32)) 8
  let t67 : Ptr := t65
  store t66 t67
  unnamed.End outside -- :104
  let t68 : Ptr ← alloc size_of_std_initializer_list_int -- :105
  let t69 : Ptr ← alloc 12
  store t69 (3 : Int32)
  store (t69 +ₚ 4) (5 : Int32)
  store (t69 +ₚ 8) (0 : Int32)
  store t68 t69
  store (t68 +ₚ 8) (3 : UInt64)
  let range1'3 : Ptr := t68
  let t70 : Ptr ← std.initializer_list.begin range1'3
  let mut begin1'3 : Ptr := t70
  let t71 : Ptr ← std.initializer_list_int.end_ range1'3
  let mut end1'3 : Ptr := t71
  let loop_105 : Ptr ← unnamed.Secrets.loop_105 outside all begin1'3 end1'3 -- :105
  begin1'3 := loop_105
  let t78 : Ptr ← alloc size_of_std_initializer_list_int -- :106
  let t79 : Ptr ← alloc 16
  store t79 (256 : Int32)
  store (t79 +ₚ 4) (128 : Int32)
  store (t79 +ₚ 8) (128 : Int32)
  store (t79 +ₚ 12) (256 : Int32)
  store t78 t79
  store (t78 +ₚ 8) (4 : UInt64)
  let range1'4 : Ptr := t78
  let t80 : Ptr ← std.initializer_list.begin range1'4
  let mut begin1'4 : Ptr := t80
  let t81 : Ptr ← std.initializer_list_int.end_ range1'4
  let mut end1'4 : Ptr := t81
  let loop_106 : Ptr ← unnamed.Secrets.loop_106 outside begin1'4 end1'4 -- :106
  begin1'4 := loop_106
  unnamed.End outside -- :111
  outside.openssl.CRYPTO_secure_clear_free whole (cast UInt64 (1 : Int32)) (Ptr.to 19 0) (112 : Int32) -- :112
  let t87 : UInt64 ← outside.openssl.CRYPTO_secure_used -- :113
  unnamed.N outside (cast Int64 t87)
  unnamed.End outside -- :114
  return ()

/-- `(anonymous namespace)::Secrets`, openssl/memory.cc:60 :100 -/
def unnamed.Secrets.loop_100 (outside : Outside) (all : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :100
    if !(decide (i < (9 : Int32))) then
      break
    let t49 : Ptr ← unnamed.Take outside (cast UInt64 (64 : Int32))
    let t50 : Ptr ← forward all (toInt i) 8
    let t51 : Ptr := t49
    store t50 t51
    let t52 : Int32 := i
    let t53 : Int32 ← add t52 (1 : Int32)
    let t54 : Int32 := t53
    i := t54
  return i

/-- `(anonymous namespace)::Secrets`, openssl/memory.cc:60 :102 -/
def unnamed.Secrets.loop_102 (outside : Outside) (all : Ptr) (begin1'2₀ : Ptr) (end1'2 : Ptr) : M Ptr := do
  let mut begin1'2 : Ptr := begin1'2₀
  for _ in Rounds.mk do -- :102
    if !(begin1'2 != end1'2) then
      break
    let t59 : Int32 ← load Int32 begin1'2
    let mut k'2 : Int32 := t59
    let t60 : Ptr ← forward all (toInt k'2) 8
    let t61 : Ptr ← load Ptr t60
    unnamed.Give outside t61 (cast UInt64 (64 : Int32))
    let t62 : Ptr := begin1'2
    let t63 : Ptr ← forward t62 1 4
    let t64 : Ptr := t63
    begin1'2 := t64
  return begin1'2

/-- `(anonymous namespace)::Secrets`, openssl/memory.cc:60 :93 -/
def unnamed.Secrets.loop_93 (outside : Outside) (all : Ptr) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :93
    if !(begin1' != end1') then
      break
    let t40 : Int32 ← load Int32 begin1'
    let mut k' : Int32 := t40
    let t41 : Ptr ← forward all (toInt k') 8
    let t42 : Ptr ← load Ptr t41
    unnamed.Give outside t42 (cast UInt64 (7 : Int32))
    let t43 : Ptr := begin1'
    let t44 : Ptr ← forward t43 1 4
    let t45 : Ptr := t44
    begin1' := t45
  return begin1'

/-- `(anonymous namespace)::Secrets`, openssl/memory.cc:60 :88 -/
def unnamed.Secrets.from_88 (outside : Outside) (all : Ptr) (i₀ : Int32) : M Unit := do
  let mut i : Int32 := i₀
  unnamed.End outside -- :88
  let t34 : Ptr ← unnamed.Take outside (cast UInt64 (200 : Int32)) -- :89
  unnamed.N outside (cast Int64 (t34 == Ptr.null))
  unnamed.End outside -- :90
  let t35 : Ptr ← unnamed.Take outside (cast UInt64 (1025 : Int32)) -- :91
  unnamed.N outside (cast Int64 (t35 == Ptr.null))
  unnamed.End outside -- :92
  let t36 : Ptr ← alloc size_of_std_initializer_list_int -- :93
  let t37 : Ptr ← alloc 32
  store t37 (3 : Int32)
  store (t37 +ₚ 4) (0 : Int32)
  store (t37 +ₚ 8) (2 : Int32)
  store (t37 +ₚ 12) (1 : Int32)
  store (t37 +ₚ 16) (6 : Int32)
  store (t37 +ₚ 20) (4 : Int32)
  store (t37 +ₚ 24) (5 : Int32)
  store (t37 +ₚ 28) (7 : Int32)
  store t36 t37
  store (t36 +ₚ 8) (8 : UInt64)
  let range1' : Ptr := t36
  let t38 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t38
  let t39 : Ptr ← std.initializer_list_int.end_ range1'
  let mut end1' : Ptr := t39
  let loop_93 : Ptr ← unnamed.Secrets.loop_93 outside all begin1' end1' -- :93
  begin1' := loop_93
  let t46 : Ptr ← unnamed.Take outside (cast UInt64 (1024 : Int32)) -- :94
  unnamed.N outside (cast Int64 (t46 == Ptr.null))
  unnamed.End outside -- :95
  unnamed.S outside (Ptr.to 22 0) -- :97
  let t47 : Ptr ← unnamed.Take outside (cast UInt64 (1 : Int32)) -- :98
  let mut whole : Ptr := t47
  unnamed.End outside -- :99
  let t48 : Int32 := (0 : Int32) -- :100
  i := t48
  let loop_100 : Int32 ← unnamed.Secrets.loop_100 outside all i -- :100
  i := loop_100
  unnamed.End outside -- :101
  let t55 : Ptr ← alloc size_of_std_initializer_list_int -- :102
  let t56 : Ptr ← alloc 12
  store t56 (1 : Int32)
  store (t56 +ₚ 4) (2 : Int32)
  store (t56 +ₚ 8) (4 : Int32)
  store t55 t56
  store (t55 +ₚ 8) (3 : UInt64)
  let range1'2 : Ptr := t55
  let t57 : Ptr ← std.initializer_list.begin range1'2
  let mut begin1'2 : Ptr := t57
  let t58 : Ptr ← std.initializer_list_int.end_ range1'2
  let mut end1'2 : Ptr := t58
  let loop_102 : Ptr ← unnamed.Secrets.loop_102 outside all begin1'2 end1'2 -- :102
  begin1'2 := loop_102
  let from_103 : Unit ← unnamed.Secrets.from_103 outside all whole -- :103
  return from_103

/-- `(anonymous namespace)::Secrets`, openssl/memory.cc:60 :82 -/
def unnamed.Secrets.loop_82 (outside : Outside) (all : Ptr) (i₀ : Int32) (begin1₀ : Ptr) (end1 : Ptr) : M (Int32 × Ptr) := do
  let mut i : Int32 := i₀
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :82
    if !(begin1 != end1) then
      break
    let t17 : Int32 ← load Int32 begin1
    let mut n : UInt64 := (cast UInt64 t17)
    let t18 : Ptr ← unnamed.Take outside n -- :83
    let t19 : Ptr ← forward all (toInt i) 8
    let t20 : Ptr := t18
    store t19 t20
    let t21 : Ptr ← forward all (toInt i) 8 -- :84
    let t22 : Ptr ← load Ptr t21
    let t23 : Int32 ← outside.openssl.CRYPTO_secure_allocated t22
    unnamed.N outside (cast Int64 t23)
    let t24 : Ptr ← forward all (toInt i) 8 -- :85
    let t25 : Ptr ← load Ptr t24
    let t26 : Ptr ← forward t25 (toInt (15 : Int32)) 1
    let t27 : Int32 ← outside.openssl.CRYPTO_secure_allocated t26
    unnamed.N outside (cast Int64 t27)
    let t28 : Int32 := i -- :86
    let t29 : Int32 ← add t28 (1 : Int32)
    let t30 : Int32 := t29
    i := t30
    let t31 : Ptr := begin1
    let t32 : Ptr ← forward t31 1 4
    let t33 : Ptr := t32
    begin1 := t33
  return (i, begin1)

/-- `(anonymous namespace)::Secrets`, openssl/memory.cc:60 -/
def unnamed.Secrets (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 18 0) -- :61
  let t1 : Int32 ← outside.openssl.CRYPTO_secure_malloc_initialized -- :62
  unnamed.N outside (cast Int64 t1)
  let t2 : Ptr ← outside.openssl.CRYPTO_secure_zalloc (cast UInt64 (5 : Int32)) (Ptr.to 19 0) (63 : Int32) -- :63
  let mut before_ : Ptr := t2
  let t3 : Int32 ← outside.openssl.CRYPTO_secure_allocated before_ -- :64
  unnamed.N outside (cast Int64 t3)
  let t4 : Ptr ← outside.openssl.CRYPTO_secure_zalloc (cast UInt64 (0 : Int32)) (Ptr.to 19 0) (65 : Int32) -- :65
  unnamed.N outside (cast Int64 (t4 == Ptr.null))
  unnamed.End outside -- :66
  unnamed.S outside (Ptr.to 20 0) -- :67
  let t5 : Int32 ← outside.openssl.CRYPTO_secure_malloc_init (cast UInt64 (64 : Int32)) (cast UInt64 (32 : Int32)) -- :68
  unnamed.N outside (cast Int64 t5)
  let t6 : Int32 ← outside.openssl.CRYPTO_secure_malloc_initialized -- :69
  unnamed.N outside (cast Int64 t6)
  let t7 : Int32 ← outside.openssl.CRYPTO_secure_malloc_init (cast UInt64 (1024 : Int32)) (cast UInt64 (0 : Int32)) -- :70
  unnamed.N outside (cast Int64 (decide (t7 > (0 : Int32))))
  let t8 : Int32 ← outside.openssl.CRYPTO_secure_malloc_init (cast UInt64 (2048 : Int32)) (cast UInt64 (0 : Int32)) -- :71
  unnamed.N outside (cast Int64 t8)
  let t9 : Int32 ← outside.openssl.CRYPTO_secure_malloc_initialized -- :72
  unnamed.N outside (cast Int64 t9)
  let t10 : UInt64 ← outside.openssl.CRYPTO_secure_used -- :73
  unnamed.N outside (cast Int64 t10)
  let t11 : Int32 ← outside.openssl.CRYPTO_secure_allocated before_ -- :74
  unnamed.N outside (cast Int64 t11)
  let t12 : Int32 ← outside.openssl.CRYPTO_secure_allocated Ptr.null -- :75
  unnamed.N outside (cast Int64 t12)
  unnamed.Give outside before_ (cast UInt64 (5 : Int32)) -- :76
  unnamed.Give outside Ptr.null (cast UInt64 (5 : Int32)) -- :77
  unnamed.End outside -- :78
  let all : Ptr ← alloc 160 -- :79
  store all Ptr.null
  store (all +ₚ 8) Ptr.null
  store (all +ₚ 16) Ptr.null
  store (all +ₚ 24) Ptr.null
  store (all +ₚ 32) Ptr.null
  store (all +ₚ 40) Ptr.null
  store (all +ₚ 48) Ptr.null
  store (all +ₚ 56) Ptr.null
  store (all +ₚ 64) Ptr.null
  store (all +ₚ 72) Ptr.null
  store (all +ₚ 80) Ptr.null
  store (all +ₚ 88) Ptr.null
  store (all +ₚ 96) Ptr.null
  store (all +ₚ 104) Ptr.null
  store (all +ₚ 112) Ptr.null
  store (all +ₚ 120) Ptr.null
  store (all +ₚ 128) Ptr.null
  store (all +ₚ 136) Ptr.null
  store (all +ₚ 144) Ptr.null
  store (all +ₚ 152) Ptr.null
  unnamed.S outside (Ptr.to 21 0) -- :80
  let mut i : Int32 := (0 : Int32) -- :81
  let t13 : Ptr ← alloc size_of_std_initializer_list_int -- :82
  let t14 : Ptr ← alloc 32
  store t14 (0 : Int32)
  store (t14 +ₚ 4) (1 : Int32)
  store (t14 +ₚ 8) (16 : Int32)
  store (t14 +ₚ 12) (17 : Int32)
  store (t14 +ₚ 16) (33 : Int32)
  store (t14 +ₚ 20) (100 : Int32)
  store (t14 +ₚ 24) (128 : Int32)
  store (t14 +ₚ 28) (129 : Int32)
  store t13 t14
  store (t13 +ₚ 8) (8 : UInt64)
  let range1 : Ptr := t13
  let t15 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t15
  let t16 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t16
  let loop_82 : (Int32 × Ptr) ← unnamed.Secrets.loop_82 outside all i begin1 end1 -- :82
  i := loop_82.1
  begin1 := loop_82.2
  let from_88 : Unit ← unnamed.Secrets.from_88 outside all i -- :88
  return from_88

/-- `(anonymous namespace)::Stacks`, openssl/memory.cc:146 :163 -/
def unnamed.Stacks.loop_163 (outside : Outside) (stack : Ptr) (begin1'2₀ : Ptr) (end1'2 : Ptr) : M Ptr := do
  let mut begin1'2 : Ptr := begin1'2₀
  for _ in Rounds.mk do -- :163
    if !(begin1'2 != end1'2) then
      break
    let t33 : Int32 ← load Int32 begin1'2
    let mut i' : Int32 := t33
    let t34 : Ptr ← outside.openssl.OPENSSL_sk_delete stack i' -- :164
    let mut own' : Ptr := t34
    unnamed.S outside own' -- :165
    let t35 : Int32 ← outside.openssl.OPENSSL_sk_num stack -- :166
    unnamed.N outside (cast Int64 t35)
    let t36 : Ptr := begin1'2
    let t37 : Ptr ← forward t36 1 4
    let t38 : Ptr := t37
    begin1'2 := t38
  return begin1'2

/-- `(anonymous namespace)::Stacks`, openssl/memory.cc:146 :163 -/
def unnamed.Stacks.from_163 (outside : Outside) (stack : Ptr) : M Unit := do
  let t28 : Ptr ← alloc size_of_std_initializer_list_int -- :163
  let t29 : Ptr ← alloc 24
  store t29 (3 : Int32)
  store (t29 +ₚ 4) (0 : Int32)
  store (t29 +ₚ 8) (6 : Int32)
  store (t29 +ₚ 12) (6 : Int32)
  let t30 : Int32 ← negate (1 : Int32)
  store (t29 +ₚ 16) t30
  store (t29 +ₚ 20) (2 : Int32)
  store t28 t29
  store (t28 +ₚ 8) (6 : UInt64)
  let range1'2 : Ptr := t28
  let t31 : Ptr ← std.initializer_list.begin range1'2
  let mut begin1'2 : Ptr := t31
  let t32 : Ptr ← std.initializer_list_int.end_ range1'2
  let mut end1'2 : Ptr := t32
  let loop_163 : Ptr ← unnamed.Stacks.loop_163 outside stack begin1'2 end1'2 -- :163
  begin1'2 := loop_163
  let t39 : Ptr ← outside.openssl.OPENSSL_sk_pop stack -- :168
  unnamed.S outside t39
  unnamed.End outside -- :169
  outside.openssl.OPENSSL_sk_pop_free stack (Ptr.code 0) -- :170
  outside.openssl.OPENSSL_sk_pop_free Ptr.null (Ptr.code 0) -- :171
  let t40 : Int32 ← load Int32 (Ptr.to 0 0) -- :172
  unnamed.N outside (cast Int64 t40)
  unnamed.End outside -- :173
  return ()

/-- `(anonymous namespace)::Stacks`, openssl/memory.cc:146 :157 -/
def unnamed.Stacks.loop_157 (outside : Outside) (stack : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :157
    if !(begin1 != end1) then
      break
    let t13 : Ptr ← load Ptr begin1
    let mut p : Ptr := t13
    let t14 : Int32 ← outside.openssl.OPENSSL_sk_push stack p
    unnamed.N outside (cast Int64 t14)
    let t15 : Ptr := begin1
    let t16 : Ptr ← forward t15 1 8
    let t17 : Ptr := t16
    begin1 := t17
  return begin1

/-- `(anonymous namespace)::Stacks`, openssl/memory.cc:146 :159 -/
def unnamed.Stacks.loop_159 (outside : Outside) (stack : Ptr) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :159
    if !(begin1' != end1') then
      break
    let t23 : Int32 ← load Int32 begin1'
    let mut i : Int32 := t23
    let t24 : Ptr ← outside.openssl.OPENSSL_sk_value stack i -- :160
    let mut own : Ptr := t24
    unnamed.S outside own -- :161
    let t25 : Ptr := begin1'
    let t26 : Ptr ← forward t25 1 4
    let t27 : Ptr := t26
    begin1' := t27
  return begin1'

/-- `(anonymous namespace)::Stacks`, openssl/memory.cc:146 -/
def unnamed.Stacks (outside : Outside) : M Unit := do
  unnamed.S outside (Ptr.to 11 0) -- :147
  let t1 : Ptr ← outside.openssl.OPENSSL_sk_new_null -- :148
  let mut stack : Ptr := t1
  let a : Ptr ← alloc 2 -- :149
  copy 2 a (Ptr.to 12 0)
  let b : Ptr ← alloc 2
  copy 2 b (Ptr.to 13 0)
  let c : Ptr ← alloc 2
  copy 2 c (Ptr.to 14 0)
  let d : Ptr ← alloc 2
  copy 2 d (Ptr.to 15 0)
  let t2 : Int32 ← outside.openssl.OPENSSL_sk_num stack -- :150
  unnamed.N outside (cast Int64 t2)
  let t3 : Int32 ← outside.openssl.OPENSSL_sk_num Ptr.null -- :151
  unnamed.N outside (cast Int64 t3)
  let t4 : Int32 ← outside.openssl.OPENSSL_sk_push Ptr.null a -- :152
  unnamed.N outside (cast Int64 t4)
  let t5 : Ptr ← outside.openssl.OPENSSL_sk_pop stack -- :153
  unnamed.N outside (cast Int64 (t5 == Ptr.null))
  let t6 : Ptr ← outside.openssl.OPENSSL_sk_pop Ptr.null -- :154
  unnamed.N outside (cast Int64 (t6 == Ptr.null))
  let t7 : Ptr ← outside.openssl.OPENSSL_sk_value Ptr.null (0 : Int32) -- :155
  unnamed.N outside (cast Int64 (t7 == Ptr.null))
  let t8 : Ptr ← outside.openssl.OPENSSL_sk_delete Ptr.null (0 : Int32) -- :156
  unnamed.N outside (cast Int64 (t8 == Ptr.null))
  let t9 : Ptr ← alloc size_of_std_initializer_list_2 -- :157
  let t10 : Ptr ← alloc 72
  store t10 a
  store (t10 +ₚ 8) Ptr.null
  store (t10 +ₚ 16) b
  store (t10 +ₚ 24) c
  store (t10 +ₚ 32) d
  store (t10 +ₚ 40) a
  store (t10 +ₚ 48) b
  store (t10 +ₚ 56) c
  store (t10 +ₚ 64) d
  store t9 t10
  store (t9 +ₚ 8) (9 : UInt64)
  let range1 : Ptr := t9
  let t11 : Ptr ← std.initializer_list.begin range1
  let mut begin1 : Ptr := t11
  let t12 : Ptr ← std.initializer_list.end_ range1
  let mut end1 : Ptr := t12
  let loop_157 : Ptr ← unnamed.Stacks.loop_157 outside stack begin1 end1 -- :157
  begin1 := loop_157
  unnamed.End outside -- :158
  let t18 : Ptr ← alloc size_of_std_initializer_list_int -- :159
  let t19 : Ptr ← alloc 20
  store t19 (0 : Int32)
  store (t19 +ₚ 4) (1 : Int32)
  store (t19 +ₚ 8) (8 : Int32)
  store (t19 +ₚ 12) (9 : Int32)
  let t20 : Int32 ← negate (1 : Int32)
  store (t19 +ₚ 16) t20
  store t18 t19
  store (t18 +ₚ 8) (5 : UInt64)
  let range1' : Ptr := t18
  let t21 : Ptr ← std.initializer_list.begin range1'
  let mut begin1' : Ptr := t21
  let t22 : Ptr ← std.initializer_list_int.end_ range1'
  let mut end1' : Ptr := t22
  let loop_159 : Ptr ← unnamed.Stacks.loop_159 outside stack begin1' end1' -- :159
  begin1' := loop_159
  let from_163 : Unit ← unnamed.Stacks.from_163 outside stack -- :163
  return from_163

/-- `calls`, openssl/memory.cc:203 -/
def calls_2 (outside : Outside) : M Unit := do
  unnamed.Plain outside -- :204
  unnamed.Secrets outside -- :205
  unnamed.InBio outside -- :206
  unnamed.Stacks outside -- :207
  unnamed.Objects outside -- :208

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_UInt64_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : UInt64) (a2 : Ptr) : M Int32 := do
  if f == Ptr.code 1 then
    return (← unnamed.Error outside a0 a1 a2)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_UInt64_Ptr_Int32 f a0 a1 a2)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Unit (outside : Outside) (f : Ptr) (a0 : Ptr) : M Unit := do
  if f == Ptr.code 0 then
    return (← unnamed.Finish outside a0)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Unit f a0)

/-- One that is too deep never ends. -/
def never : Through where
  byPointer_Int32_Int32_Ptr_Int32 _ _ _ _ := stop .forever
  byPointer_Ptr_Int32 _ _ := stop .forever
  byPointer_Ptr_Int32_Int32_Ptr_Int32 _ _ _ _ _ := stop .forever
  byPointer_Ptr_Int32_Int64_Ptr_Int64 _ _ _ _ _ := stop .forever
  byPointer_Ptr_Ptr_Int32 _ _ _ := stop .forever
  byPointer_Ptr_Ptr_Int32_Int32 _ _ _ _ := stop .forever
  byPointer_Ptr_Ptr_Ptr_Ptr_Unit _ _ _ _ _ := stop .forever
  byPointer_Ptr_Ptr_Unit _ _ _ := stop .forever
  byPointer_Ptr_UInt64_Ptr_Int32 _ _ _ _ := stop .forever
  byPointer_Ptr_Unit _ _ := stop .forever
  byPointer__Unit _ := stop .forever

/-- What they do, with the same for the calls in them. -/
def decided (outside : Outside) (through : Thunk Through) : Through where
  byPointer_Int32_Int32_Ptr_Int32 a0 a1 a2 a3 := called.byPointer_Int32_Int32_Ptr_Int32 outside a0 a1 a2 a3
  byPointer_Ptr_Int32 a0 a1 := called.byPointer_Ptr_Int32 outside a0 a1
  byPointer_Ptr_Int32_Int32_Ptr_Int32 a0 a1 a2 a3 a4 := called.byPointer_Ptr_Int32_Int32_Ptr_Int32 outside a0 a1 a2 a3 a4
  byPointer_Ptr_Int32_Int64_Ptr_Int64 a0 a1 a2 a3 a4 := called.byPointer_Ptr_Int32_Int64_Ptr_Int64 outside a0 a1 a2 a3 a4
  byPointer_Ptr_Ptr_Int32 a0 a1 a2 := called.byPointer_Ptr_Ptr_Int32 outside a0 a1 a2
  byPointer_Ptr_Ptr_Int32_Int32 a0 a1 a2 a3 := called.byPointer_Ptr_Ptr_Int32_Int32 outside a0 a1 a2 a3
  byPointer_Ptr_Ptr_Ptr_Ptr_Unit a0 a1 a2 a3 a4 := called.byPointer_Ptr_Ptr_Ptr_Ptr_Unit outside a0 a1 a2 a3 a4
  byPointer_Ptr_Ptr_Unit a0 a1 a2 := called.byPointer_Ptr_Ptr_Unit outside a0 a1 a2
  byPointer_Ptr_UInt64_Ptr_Int32 a0 a1 a2 a3 := called.byPointer_Ptr_UInt64_Ptr_Int32 outside a0 a1 a2 a3
  byPointer_Ptr_Unit a0 a1 := called.byPointer_Ptr_Unit outside a0 a1
  byPointer__Unit a0 := called.byPointer__Unit outside a0

/-- The calls with so many of them one in the other. -/
def deep (outside : Outside) : Nat → Thunk Through
  | 0 => Thunk.pure never
  | n + 1 => Thunk.mk fun _ => decided outside (deep outside n)

def through (outside : Outside) : Through := (deep outside 1099511627776).get

/-- What is done before `main`. -/
def begin_ (outside : Outside) : M Unit := do
  let through := through outside
  pure ()

/-- Whom it calls. -/
def others (c : NodeProgram.Gen.OutsideC) (openssl : NodeProgram.Gen.OutsideOpenssl) : Outside where
  c := {
    fflush := c.fflush
    place_of_stdout := c.place_of_stdout
    printf := c.printf
    strstr := c.strstr }
  openssl := {
    BIO_ctrl := openssl.BIO_ctrl
    BIO_free_all := openssl.BIO_free_all
    BIO_new := openssl.BIO_new
    BIO_s_secmem := openssl.BIO_s_secmem
    BIO_write := openssl.BIO_write
    CRYPTO_clear_free := openssl.CRYPTO_clear_free
    CRYPTO_free := openssl.CRYPTO_free
    CRYPTO_malloc := openssl.CRYPTO_malloc
    CRYPTO_memcmp := openssl.CRYPTO_memcmp
    CRYPTO_memdup := openssl.CRYPTO_memdup
    CRYPTO_realloc := openssl.CRYPTO_realloc
    CRYPTO_secure_allocated := openssl.CRYPTO_secure_allocated
    CRYPTO_secure_clear_free := openssl.CRYPTO_secure_clear_free
    CRYPTO_secure_malloc_init := openssl.CRYPTO_secure_malloc_init
    CRYPTO_secure_malloc_initialized := openssl.CRYPTO_secure_malloc_initialized
    CRYPTO_secure_used := openssl.CRYPTO_secure_used
    CRYPTO_secure_zalloc := openssl.CRYPTO_secure_zalloc
    CRYPTO_zalloc := openssl.CRYPTO_zalloc
    ERR_print_errors_cb := openssl.ERR_print_errors_cb
    OBJ_nid2obj := openssl.OBJ_nid2obj
    OBJ_nid2sn := openssl.OBJ_nid2sn
    OBJ_obj2nid := openssl.OBJ_obj2nid
    OBJ_obj2txt := openssl.OBJ_obj2txt
    OBJ_sn2nid := openssl.OBJ_sn2nid
    OPENSSL_cleanse := openssl.OPENSSL_cleanse
    OPENSSL_sk_delete := openssl.OPENSSL_sk_delete
    OPENSSL_sk_new_null := openssl.OPENSSL_sk_new_null
    OPENSSL_sk_num := openssl.OPENSSL_sk_num
    OPENSSL_sk_pop := openssl.OPENSSL_sk_pop
    OPENSSL_sk_pop_free := openssl.OPENSSL_sk_pop_free
    OPENSSL_sk_push := openssl.OPENSSL_sk_push
    OPENSSL_sk_value := openssl.OPENSSL_sk_value }
  given := {
    byPointer_Int32_Int32_Ptr_Int32 := fun _ _ _ _ => missing "a function of others"
    byPointer_Ptr_Int32 := fun _ _ => missing "a function of others"
    byPointer_Ptr_Int32_Int32_Ptr_Int32 := fun _ _ _ _ _ => missing "a function of others"
    byPointer_Ptr_Int32_Int64_Ptr_Int64 := fun _ _ _ _ _ => missing "a function of others"
    byPointer_Ptr_Ptr_Int32 := fun _ _ _ => missing "a function of others"
    byPointer_Ptr_Ptr_Int32_Int32 := fun _ _ _ _ => missing "a function of others"
    byPointer_Ptr_Ptr_Ptr_Ptr_Unit := fun _ _ _ _ _ => missing "a function of others"
    byPointer_Ptr_Ptr_Unit := fun _ _ _ => missing "a function of others"
    byPointer_Ptr_UInt64_Ptr_Int32 := fun _ _ _ _ => missing "a function of others"
    byPointer_Ptr_Unit := fun _ _ => missing "a function of others"
    byPointer__Unit := fun _ => missing "a function of others" }

end

/-- What of it is called back. -/
def back (c : NodeProgram.Gen.OutsideC) (openssl : NodeProgram.Gen.OutsideOpenssl) : Asked :=
  let through := through (others c openssl)
  { nobody with
    run := through.byPointer__Unit
    finish := through.byPointer_Ptr_Unit
    choose := through.byPointer_Ptr_Int32
    compare := through.byPointer_Ptr_Ptr_Int32
    each := through.byPointer_Ptr_Ptr_Unit
    eachByName := through.byPointer_Ptr_Ptr_Ptr_Ptr_Unit
    line := through.byPointer_Ptr_UInt64_Ptr_Int32
    bytes := through.byPointer_Ptr_Ptr_Int32_Int32
    control := through.byPointer_Ptr_Int32_Int64_Ptr_Int64
    password := through.byPointer_Ptr_Int32_Int32_Ptr_Int32
    progress := through.byPointer_Int32_Int32_Ptr_Int32 }

/-- What the release prints. -/
def wanted : List String := [
  " plain 1 1",
  " 1 (078C0100)",
  " 1 (078C0100)",
  " 1 1 1",
  " 616263646566 61626364 61626364 1",
  " 1 61000000656600",
  " compare 0 0 1 1 1 1 1 1 0 0 0 0 0 0 0 0",
  " no heap 0 0 1",
  " heap 0 0 1 0 1 0 0 0 0 0",
  " sizes 1 16 1 1 1 32 1 1 1 48 1 1 1 80 1 1 1 144 1 1 1 272 1 1 1 400 1 1 1 656 1 1",
  " 1 912 0",
  " 0 912 1 (0780006F)",
  " 880 864 848 832 704 640 512 256 0 256 1 (0780006F)",
  " halves 1 272",
  " 1 336 1 400 1 464 1 528 1 592 1 656 1 720 1 784 1 848",
  " 784 720 656 1 784",
  " 720 656 592 0 592 0 1 720 1 1 848 1 0 848 0 (0780006F) (0780006F)",
  " 832",
  " BIO 0 1 16 1 20 32 21 3 32 24 40 128 64 -1 128 64 -1 128 64 -1 128 64 -1 128 64 -1 128 64 -1 128 64 (0780006F) (0780006F) (0780006F) (0780006F) (0780006F) (0780006F)",
  " 1 1 1 0",
  " stacks 0 -1 0 1 1 1 1 1 2 3 4 5 6 7 8 9",
  " a null d null null c 8 a 7 d 6 null 6 null 6 d 5 c",
  "|b|a|b 3",
  " objects 1323 0 0 0 0 672 0 895 0 1 UNDEF 0 null 1 NULL 1 NULL 0 null (04000065) (04000065) (04000065) (04000065)",
  " 0",
  " 6 7368613235360078787878787878787878787878 22 322e31362e3834302e312e3130312e332e342e00 6 7368610078787878787878787878787878787878 22 322e310078787878787878787878787878787878 6 0078787878787878787878787878787878787878 22 0078787878787878787878787878787878787878 6 7878787878787878787878787878787878787878 22 7878787878787878787878787878787878787878 22 0 0"]

/-- spec 021 FR25: what the same calls print here is what they print in the release. -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.MemoryTest
