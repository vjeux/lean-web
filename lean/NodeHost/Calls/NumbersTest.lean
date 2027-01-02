import NodeHost.Printed

/-! `crates/node-source/tests/openssl/numbers.cc` in Lean, as `cargo run -p node-source -- openssl` makes it: change that file, and run this. -/

set_option linter.all false
set_option maxRecDepth 100000

namespace NodeHost.Calls.NumbersTest

open Node.Cpp

section
variable [Surroundings]

/-- The place of `ossl_param_st::data`. -/
@[simp] abbrev at_ossl_param_st_data : Nat := 16

/-- The place of `ossl_param_st::data_size`. -/
@[simp] abbrev at_ossl_param_st_data_size : Nat := 24

/-- The place of `ossl_param_st::data_type`. -/
@[simp] abbrev at_ossl_param_st_data_type : Nat := 8

/-- The place of `ossl_param_st::key`. -/
@[simp] abbrev at_ossl_param_st_key : Nat := 0

/-- The place of `ossl_param_st::return_size`. -/
@[simp] abbrev at_ossl_param_st_return_size : Nat := 32

/-- How many bytes a `ossl_param_st` has. -/
@[simp] abbrev size_of_ossl_param_st : Nat := 40

/-- How many bytes a `std::initializer_list<bool>` has. -/
@[simp] abbrev size_of_std_initializer_list_bool : Nat := 16

/-- How many bytes a `std::initializer_list<int>` has. -/
@[simp] abbrev size_of_std_initializer_list_int : Nat := 16

/-- How many bytes a `std::initializer_list<unsigned long>` has. -/
@[simp] abbrev size_of_std_initializer_list_unsigned_long : Nat := 16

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
  /-- `BIO_new_mem_buf` -/
  BIO_new_mem_buf : Ptr → Int32 → M Ptr
  /-- `BIO_s_mem` -/
  BIO_s_mem : M Ptr
  /-- `BN_CTX_free` -/
  BN_CTX_free : Ptr → M Unit
  /-- `BN_CTX_new` -/
  BN_CTX_new : M Ptr
  /-- `BN_GENCB_free` -/
  BN_GENCB_free : Ptr → M Unit
  /-- `BN_GENCB_get_arg` -/
  BN_GENCB_get_arg : Ptr → M Ptr
  /-- `BN_GENCB_new` -/
  BN_GENCB_new : M Ptr
  /-- `BN_GENCB_set` -/
  BN_GENCB_set : Ptr → Ptr → Ptr → M Unit
  /-- `BN_add_word` -/
  BN_add_word : Ptr → UInt64 → M Int32
  /-- `BN_bin2bn` -/
  BN_bin2bn : Ptr → Int32 → Ptr → M Ptr
  /-- `BN_bn2binpad` -/
  BN_bn2binpad : Ptr → Ptr → Int32 → M Int32
  /-- `BN_bn2hex` -/
  BN_bn2hex : Ptr → M Ptr
  /-- `BN_check_prime` -/
  BN_check_prime : Ptr → Ptr → Ptr → M Int32
  /-- `BN_clear_free` -/
  BN_clear_free : Ptr → M Unit
  /-- `BN_cmp` -/
  BN_cmp : Ptr → Ptr → M Int32
  /-- `BN_copy` -/
  BN_copy : Ptr → Ptr → M Ptr
  /-- `BN_div` -/
  BN_div : Ptr → Ptr → Ptr → Ptr → Ptr → M Int32
  /-- `BN_dup` -/
  BN_dup : Ptr → M Ptr
  /-- `BN_free` -/
  BN_free : Ptr → M Unit
  /-- `BN_generate_prime_ex` -/
  BN_generate_prime_ex : Ptr → Int32 → Int32 → Ptr → Ptr → Ptr → M Int32
  /-- `BN_get_rfc2409_prime_1024` -/
  BN_get_rfc2409_prime_1024 : Ptr → M Ptr
  /-- `BN_get_rfc2409_prime_768` -/
  BN_get_rfc2409_prime_768 : Ptr → M Ptr
  /-- `BN_get_rfc3526_prime_1536` -/
  BN_get_rfc3526_prime_1536 : Ptr → M Ptr
  /-- `BN_get_rfc3526_prime_2048` -/
  BN_get_rfc3526_prime_2048 : Ptr → M Ptr
  /-- `BN_get_rfc3526_prime_3072` -/
  BN_get_rfc3526_prime_3072 : Ptr → M Ptr
  /-- `BN_get_rfc3526_prime_4096` -/
  BN_get_rfc3526_prime_4096 : Ptr → M Ptr
  /-- `BN_get_rfc3526_prime_6144` -/
  BN_get_rfc3526_prime_6144 : Ptr → M Ptr
  /-- `BN_get_rfc3526_prime_8192` -/
  BN_get_rfc3526_prime_8192 : Ptr → M Ptr
  /-- `BN_get_word` -/
  BN_get_word : Ptr → M UInt64
  /-- `BN_is_negative` -/
  BN_is_negative : Ptr → M Int32
  /-- `BN_is_odd` -/
  BN_is_odd : Ptr → M Int32
  /-- `BN_is_one` -/
  BN_is_one : Ptr → M Int32
  /-- `BN_is_zero` -/
  BN_is_zero : Ptr → M Int32
  /-- `BN_lshift` -/
  BN_lshift : Ptr → Ptr → Int32 → M Int32
  /-- `BN_mod_exp` -/
  BN_mod_exp : Ptr → Ptr → Ptr → Ptr → Ptr → M Int32
  /-- `BN_mod_exp_mont_consttime` -/
  BN_mod_exp_mont_consttime : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → M Int32
  /-- `BN_mul` -/
  BN_mul : Ptr → Ptr → Ptr → Ptr → M Int32
  /-- `BN_native2bn` -/
  BN_native2bn : Ptr → Int32 → Ptr → M Ptr
  /-- `BN_new` -/
  BN_new : M Ptr
  /-- `BN_num_bits` -/
  BN_num_bits : Ptr → M Int32
  /-- `BN_print` -/
  BN_print : Ptr → Ptr → M Int32
  /-- `BN_priv_rand` -/
  BN_priv_rand : Ptr → Int32 → Int32 → Int32 → M Int32
  /-- `BN_priv_rand_range` -/
  BN_priv_rand_range : Ptr → Ptr → M Int32
  /-- `BN_rshift1` -/
  BN_rshift1 : Ptr → Ptr → M Int32
  /-- `BN_secure_new` -/
  BN_secure_new : M Ptr
  /-- `BN_set_word` -/
  BN_set_word : Ptr → UInt64 → M Int32
  /-- `BN_sub` -/
  BN_sub : Ptr → Ptr → Ptr → M Int32
  /-- `BN_sub_word` -/
  BN_sub_word : Ptr → UInt64 → M Int32
  /-- `BN_ucmp` -/
  BN_ucmp : Ptr → Ptr → M Int32
  /-- `BN_value_one` -/
  BN_value_one : M Ptr
  /-- `CRYPTO_free` -/
  CRYPTO_free : Ptr → Ptr → Int32 → M Unit
  /-- `ERR_print_errors_cb` -/
  ERR_print_errors_cb : Ptr → Ptr → M Unit
  /-- `OSSL_PARAM_BLD_free` -/
  OSSL_PARAM_BLD_free : Ptr → M Unit
  /-- `OSSL_PARAM_BLD_new` -/
  OSSL_PARAM_BLD_new : M Ptr
  /-- `OSSL_PARAM_BLD_push_BN` -/
  OSSL_PARAM_BLD_push_BN : Ptr → Ptr → Ptr → M Int32
  /-- `OSSL_PARAM_BLD_push_octet_string` -/
  OSSL_PARAM_BLD_push_octet_string : Ptr → Ptr → Ptr → UInt64 → M Int32
  /-- `OSSL_PARAM_BLD_push_utf8_string` -/
  OSSL_PARAM_BLD_push_utf8_string : Ptr → Ptr → Ptr → UInt64 → M Int32
  /-- `OSSL_PARAM_BLD_to_param` -/
  OSSL_PARAM_BLD_to_param : Ptr → M Ptr
  /-- `OSSL_PARAM_construct_BN` -/
  OSSL_PARAM_construct_BN : Ptr → Ptr → Ptr → UInt64 → M Unit
  /-- `OSSL_PARAM_free` -/
  OSSL_PARAM_free : Ptr → M Unit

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
  Node.Cpp.zeros 600,
  Node.Cpp.zeros 12,
  Node.Cpp.zeros 4,
  Node.Cpp.numbers 4 4 [1000000],
  Node.Cpp.text 1 "number",
  Node.Cpp.text 1 "text",
  Node.Cpp.text 1 "some text",
  Node.Cpp.text 1 "start",
  Node.Cpp.text 1 "octets",
  Node.Cpp.text 1 "nothing",
  Node.Cpp.text 1 " |",
  Node.Cpp.text 1 " %.*s",
  Node.Cpp.text 1 "",
  Node.Cpp.text 1 " %llu",
  Node.Cpp.text 1 "crates/node-source/tests/openssl/numbers.cc",
  Node.Cpp.text 1 "\n",
  Node.Cpp.text 1 ":error:",
  Node.Cpp.text 1 " (%.8s",
  Node.Cpp.text 1 "%s%.*s)",
  Node.Cpp.text 1 " ",
  Node.Cpp.text 1 "%02x",
  Node.Cpp.text 1 " %s",
  Node.Cpp.text 1 "null",
  Node.Cpp.text 1 " %ld"]

/-- The variables of the program, and its texts. -/
def variables : Store := (List.flatten [cells_0]).toArray

/-- `calls`, openssl/numbers.cc:430 :431 -/
def calls_2.loop_431 (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :431
    if !(decide (i < (300 : Int32))) then
      break
    let t1 : Int32 ← mul i (7 : Int32)
    let t2 : Int32 ← quotient i (256 : Int32)
    let t3 : Int32 ← add t1 t2
    let t4 : Ptr ← forward (Ptr.to 0 0) (toInt i) 1
    let t5 : UInt8 := (cast UInt8 t3)
    store t4 t5
    let t6 : Int32 := i
    let t7 : Int32 ← add t6 (1 : Int32)
    let t8 : Int32 := t7
    i := t8
  return i

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :183 -/
def unnamed.Arithmetic.loop_183 (outside : Outside) (all : Ptr) (count : Int32) (i'2₀ : Int32) : M Int32 := do
  let mut i'2 : Int32 := i'2₀
  for _ in Rounds.mk do -- :183
    if !(decide (i'2 < count)) then
      break
    let t129 : Ptr ← forward all (toInt i'2) 8
    let t130 : Ptr ← load Ptr t129
    outside.openssl.BN_free t130
    let t131 : Int32 := i'2
    let t132 : Int32 ← add t131 (1 : Int32)
    let t133 : Int32 := t132
    i'2 := t133
  return i'2

/-- `(anonymous namespace)::Of`, openssl/numbers.cc:29 -/
def unnamed.Of (outside : Outside) (from_ : Int32) (n : Int32) (isNegative : Bool) : M Ptr := do
  let mut from_' : Int32 := from_
  let mut n' : Int32 := n
  let mut isNegative' : Bool := isNegative
  let t1 : Ptr ← forward (Ptr.to 0 0) (toInt from_') 1 -- :30
  let t2 : Ptr ← outside.openssl.BN_bin2bn t1 n' Ptr.null
  let mut own : Ptr := t2
  if isNegative' then -- :31
    let t3 : Ptr ← outside.openssl.BN_new -- :32
    let mut zero_ : Ptr := t3
    let t4 : Int32 ← outside.openssl.BN_sub own zero_ own -- :33
    outside.openssl.BN_free zero_ -- :34
  return own -- :36

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :104 -/
def unnamed.Arithmetic.loop_104 (outside : Outside) (all : Ptr) (count₀ : Int32) (isNegative : Bool) (begin2₀ : Ptr) (end2 : Ptr) : M (Int32 × Ptr) := do
  let mut count : Int32 := count₀
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :104
    if !(begin2 != end2) then
      break
    let t10 : Int32 ← load Int32 begin2
    let mut n : Int32 := t10
    if ((n != (0 : Int32)) || (!isNegative)) then -- :105
      let t11 : Int32 ← mul (50 : Int32) count
      let t12 : Int32 ← add (2 : Int32) t11
      let t13 : Ptr ← unnamed.Of outside t12 n isNegative
      let t14 : Int32 := count
      let t15 : Int32 ← add t14 (1 : Int32)
      let t16 : Int32 := t15
      count := t16
      let t17 : Ptr ← forward all (toInt t14) 8
      let t18 : Ptr := t13
      store t17 t18
    let t19 : Ptr := begin2
    let t20 : Ptr ← forward t19 1 4
    let t21 : Ptr := t20
    begin2 := t21
  return (count, begin2)

/-- `(anonymous namespace)::Parameters`, openssl/numbers.cc:380 :409 -/
def unnamed.Parameters.loop_409 (outside : Outside) (begin2'₀ : Ptr) (end2' : Ptr) : M Ptr := do
  let mut begin2' : Ptr := begin2'₀
  for _ in Rounds.mk do -- :409
    if !(begin2' != end2') then
      break
    let t46 : Ptr ← load Ptr begin2'
    let mut own' : Ptr := t46
    outside.openssl.BN_free own'
    let t47 : Ptr := begin2'
    let t48 : Ptr ← forward t47 1 8
    let t49 : Ptr := t48
    begin2' := t49
  return begin2'

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :293 -/
def unnamed.Primes.part_293 (outside : Outside) (own : Ptr) (there₀ : Ptr) (made₀ : Ptr) (t39 : Int32) : M (Ptr × Ptr) := do
  let mut there : Ptr := there₀
  let mut made : Ptr := made₀
  if t39 == (5 : Int32) then
    let t60 : Ptr ← outside.openssl.BN_get_rfc3526_prime_4096 own -- :293
    let t61 : Ptr := t60
    there := t61
    let t62 : Ptr ← outside.openssl.BN_get_rfc3526_prime_4096 Ptr.null -- :294
    let t63 : Ptr := t62
    made := t63
  else if t39 == (6 : Int32) then
    let t64 : Ptr ← outside.openssl.BN_get_rfc3526_prime_6144 own -- :297
    let t65 : Ptr := t64
    there := t65
    let t66 : Ptr ← outside.openssl.BN_get_rfc3526_prime_6144 Ptr.null -- :298
    let t67 : Ptr := t66
    made := t67
  else
    let t68 : Ptr ← outside.openssl.BN_get_rfc3526_prime_8192 own -- :301
    let t69 : Ptr := t68
    there := t69
    let t70 : Ptr ← outside.openssl.BN_get_rfc3526_prime_8192 Ptr.null -- :302
    let t71 : Ptr := t70
    made := t71
  return (there, made)

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :289 -/
def unnamed.Primes.part_289 (outside : Outside) (own : Ptr) (there₀ : Ptr) (made₀ : Ptr) (t39 : Int32) : M (Ptr × Ptr) := do
  let mut there : Ptr := there₀
  let mut made : Ptr := made₀
  if t39 == (4 : Int32) then
    let t56 : Ptr ← outside.openssl.BN_get_rfc3526_prime_3072 own -- :289
    let t57 : Ptr := t56
    there := t57
    let t58 : Ptr ← outside.openssl.BN_get_rfc3526_prime_3072 Ptr.null -- :290
    let t59 : Ptr := t58
    made := t59
  else
    let part_293 : (Ptr × Ptr) ← unnamed.Primes.part_293 outside own there made t39 -- :293
    there := part_293.1
    made := part_293.2
  return (there, made)

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :285 -/
def unnamed.Primes.part_285 (outside : Outside) (own : Ptr) (there₀ : Ptr) (made₀ : Ptr) (t39 : Int32) : M (Ptr × Ptr) := do
  let mut there : Ptr := there₀
  let mut made : Ptr := made₀
  if t39 == (3 : Int32) then
    let t52 : Ptr ← outside.openssl.BN_get_rfc3526_prime_2048 own -- :285
    let t53 : Ptr := t52
    there := t53
    let t54 : Ptr ← outside.openssl.BN_get_rfc3526_prime_2048 Ptr.null -- :286
    let t55 : Ptr := t54
    made := t55
  else
    let part_289 : (Ptr × Ptr) ← unnamed.Primes.part_289 outside own there made t39 -- :289
    there := part_289.1
    made := part_289.2
  return (there, made)

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :281 -/
def unnamed.Primes.part_281 (outside : Outside) (own : Ptr) (there₀ : Ptr) (made₀ : Ptr) (t39 : Int32) : M (Ptr × Ptr) := do
  let mut there : Ptr := there₀
  let mut made : Ptr := made₀
  if t39 == (2 : Int32) then
    let t48 : Ptr ← outside.openssl.BN_get_rfc3526_prime_1536 own -- :281
    let t49 : Ptr := t48
    there := t49
    let t50 : Ptr ← outside.openssl.BN_get_rfc3526_prime_1536 Ptr.null -- :282
    let t51 : Ptr := t50
    made := t51
  else
    let part_285 : (Ptr × Ptr) ← unnamed.Primes.part_285 outside own there made t39 -- :285
    there := part_285.1
    made := part_285.2
  return (there, made)

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :277 -/
def unnamed.Primes.part_277 (outside : Outside) (own : Ptr) (there₀ : Ptr) (made₀ : Ptr) (t39 : Int32) : M (Ptr × Ptr) := do
  let mut there : Ptr := there₀
  let mut made : Ptr := made₀
  if t39 == (1 : Int32) then
    let t44 : Ptr ← outside.openssl.BN_get_rfc2409_prime_1024 own -- :277
    let t45 : Ptr := t44
    there := t45
    let t46 : Ptr ← outside.openssl.BN_get_rfc2409_prime_1024 Ptr.null -- :278
    let t47 : Ptr := t46
    made := t47
  else
    let part_281 : (Ptr × Ptr) ← unnamed.Primes.part_281 outside own there made t39 -- :281
    there := part_281.1
    made := part_281.2
  return (there, made)

/-- `(anonymous namespace)::Count`, openssl/numbers.cc:235 -/
def unnamed.Count (outside : Outside) (a : Int32) (unnamed' : Int32) (report : Ptr) : M Int32 := do
  let mut a' : Int32 := a
  let mut unnamed'2 : Int32 := unnamed'
  let mut report' : Ptr := report
  let t1 : Ptr ← forward (Ptr.to 1 0) (toInt a') 4 -- :236
  let t2 : Int32 ← load Int32 t1
  let t3 : Int32 ← add t2 (1 : Int32)
  let t4 : Int32 := t3
  store t1 t4
  let t5 : Ptr ← outside.openssl.BN_GENCB_get_arg report' -- :237
  if (t5 != (Ptr.to 0 0)) then
    let t6 : Int32 ← load Int32 (Ptr.to 2 0)
    let t7 : Int32 ← add t6 (1 : Int32)
    let t8 : Int32 := t7
    store (Ptr.to 2 0) t8
  let t9 : Int32 ← load Int32 (Ptr.to 3 0) -- :238
  let t10 : Int32 ← sub t9 (1 : Int32)
  let t11 : Int32 := t10
  store (Ptr.to 3 0) t11
  return (if (decide (t11 > (0 : Int32))) then (1 : Int32) else (0 : Int32))

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_bool.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 1 "Bool") this)

/-- `std::initializer_list::begin`, initializer_list:83 -/
def std.initializer_list_int.begin (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.begin this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_int.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 4 "Int32") this)

/-- `std::initializer_list::end`, initializer_list:85 -/
def std.initializer_list_unsigned_long.end_ (this : Ptr) : M Ptr := do
  return (← Std.InitializerList.end_ (Ep := Std.Element.plain 8 "UInt64") this)

/-- `(anonymous namespace)::End`, openssl/said.h:31 -/
def unnamed.End (outside : Outside) : M Unit := do
  outside.openssl.ERR_print_errors_cb (Ptr.code 1) Ptr.null -- :32
  let t1 : Ptr ← alloc 0 -- :33
  let t2 : Int32 ← outside.c.printf (Ptr.to 15 0) t1
  let t3 : Ptr ← outside.c.place_of_stdout -- :34
  let t4 : Ptr ← load Ptr t3
  let t5 : Int32 ← outside.c.fflush t4

/-- `(anonymous namespace)::N`, openssl/said.h:13 -/
def unnamed.N (outside : Outside) (n : Int64) : M Unit := do
  let mut n' : Int64 := n
  let t1 : Ptr ← alloc 8 -- :13
  store t1 n'
  let t2 : Int32 ← outside.c.printf (Ptr.to 23 0) t1

/-- `(anonymous namespace)::S`, openssl/said.h:14 -/
def unnamed.S (outside : Outside) (text : Ptr) : M Unit := do
  let mut text' : Ptr := text
  let t2 : Ptr ← alloc 8 -- :14
  store t2 (if (text' == Ptr.null) then (Ptr.to 22 0) else text')
  let t3 : Int32 ← outside.c.printf (Ptr.to 21 0) t2

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 :17 -/
def unnamed.Bytes_2.loop_17 (outside : Outside) (p' : Ptr) (n' : UInt64) (i₀ : UInt64) : M UInt64 := do
  let mut i : UInt64 := i₀
  for _ in Rounds.mk do -- :17
    if !(decide (i < n')) then
      break
    let t3 : Ptr ← forward p' (toInt i) 1
    let t4 : UInt8 ← load UInt8 t3
    let t5 : Ptr ← alloc 8
    store t5 (cast Int32 t4)
    let t6 : Int32 ← outside.c.printf (Ptr.to 20 0) t5
    let t7 : UInt64 := i
    let t8 : UInt64 := (t7 + (1 : UInt64))
    i := t8
  return i

/-- `(anonymous namespace)::Bytes`, openssl/said.h:15 -/
def unnamed.Bytes_2 (outside : Outside) (p : Ptr) (n : UInt64) : M Unit := do
  let mut p' : Ptr := p
  let mut n' : UInt64 := n
  let t1 : Ptr ← alloc 0 -- :16
  let t2 : Int32 ← outside.c.printf (Ptr.to 19 0) t1
  let mut i : UInt64 := (cast UInt64 (0 : Int32)) -- :17
  let loop_17 : UInt64 ← unnamed.Bytes_2.loop_17 outside p' n' i -- :17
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
  let t1 : Ptr ← outside.c.strstr line' (Ptr.to 16 0) -- :22
  let t2 : Ptr ← forward t1 (toInt (7 : Int32)) 1
  let mut p : Ptr := t2
  let t3 : Ptr ← alloc 8 -- :23
  store t3 p
  let t4 : Int32 ← outside.c.printf (Ptr.to 17 0) t3
  let mut colons : Int32 := (0 : Int32) -- :24
  let loop_24 : (Ptr × Int32) ← unnamed.Error.loop_24 p colons -- :24
  p := loop_24.1
  colons := loop_24.2
  let t11 : Ptr ← forward line' (toInt size') 1 -- :25
  let t12 : Ptr ← forward t11 (-toInt (1 : Int32)) 1
  let t13 : Int ← Node.Cpp.distance t12 p 1
  let mut rest : Int32 := (cast Int32 (ofInt t13 : Int64))
  let t15 : Ptr ← alloc 24 -- :26
  store t15 (if (rest == (0 : Int32)) then (Ptr.to 12 0) else (Ptr.to 19 0))
  store (t15 +ₚ 8) rest
  store (t15 +ₚ 16) p
  let t16 : Int32 ← outside.c.printf (Ptr.to 18 0) t15
  return (1 : Int32) -- :27

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :173 -/
def unnamed.Arithmetic.from_173 (outside : Outside) (all : Ptr) (count : Int32) (context : Ptr) (one : Ptr) (other : Ptr) : M Unit := do
  let t122 : Int32 ← outside.openssl.BN_cmp Ptr.null one -- :173
  unnamed.N outside (cast Int64 t122)
  let t123 : Int32 ← outside.openssl.BN_cmp one Ptr.null -- :174
  unnamed.N outside (cast Int64 t123)
  let t124 : Int32 ← outside.openssl.BN_cmp Ptr.null Ptr.null -- :175
  unnamed.N outside (cast Int64 t124)
  let t125 : Int32 ← outside.openssl.BN_ucmp Ptr.null one -- :176
  unnamed.N outside (cast Int64 t125)
  let t126 : Int32 ← outside.openssl.BN_ucmp one Ptr.null -- :177
  unnamed.N outside (cast Int64 t126)
  let t127 : Int32 ← outside.openssl.BN_ucmp Ptr.null Ptr.null -- :178
  unnamed.N outside (cast Int64 t127)
  let t128 : Ptr ← outside.openssl.BN_copy one one -- :179
  unnamed.N outside (cast Int64 (t128 == one))
  outside.openssl.BN_CTX_free context -- :180
  outside.openssl.BN_CTX_free Ptr.null -- :181
  unnamed.End outside -- :182
  let mut i'2 : Int32 := (0 : Int32) -- :183
  let loop_183 : Int32 ← unnamed.Arithmetic.loop_183 outside all count i'2 -- :183
  i'2 := loop_183
  outside.openssl.BN_free one -- :184
  outside.openssl.BN_clear_free other -- :185
  return ()

/-- `(anonymous namespace)::Number`, openssl/numbers.cc:13 -/
def unnamed.Number (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  let t1 : Ptr ← outside.openssl.BN_bn2hex own' -- :14
  let mut digits : Ptr := t1
  unnamed.S outside digits -- :15
  outside.openssl.CRYPTO_free digits (Ptr.to 14 0) (16 : Int32) -- :16

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :161 -/
def unnamed.Arithmetic.loop_161 (outside : Outside) (all : Ptr) (count : Int32) (context : Ptr) (one : Ptr) (i' : Int32) (k'2 : Int32) (m₀ : Int32) : M Int32 := do
  let mut m : Int32 := m₀
  for _ in Rounds.mk do -- :161
    if !(decide (m < count)) then
      break
    let t88 : Ptr ← forward all (toInt i') 8 -- :162
    let t89 : Ptr ← load Ptr t88
    let t90 : Int32 ← outside.openssl.BN_num_bits t89
    let mut t94 : Bool := (decide (t90 > (80 : Int32)))
    if t94 then
      let t91 : Ptr ← forward all (toInt m) 8
      let t92 : Ptr ← load Ptr t91
      let t93 : Int32 ← outside.openssl.BN_num_bits t92
      t94 := (decide (t93 > (80 : Int32)))
    let t95 : Bool := t94
    if (t95 && (decide (k'2 > (6 : Int32)))) then
      let t96 : Int32 := m
      let t97 : Int32 ← add t96 (1 : Int32)
      let t98 : Int32 := t97
      m := t98
      continue
    let t99 : Ptr ← forward all (toInt i') 8 -- :163
    let t100 : Ptr ← load Ptr t99
    let t101 : Ptr ← forward all (toInt k'2) 8
    let t102 : Ptr ← load Ptr t101
    let t103 : Ptr ← forward all (toInt m) 8
    let t104 : Ptr ← load Ptr t103
    let t105 : Int32 ← outside.openssl.BN_mod_exp one t100 t102 t104 context
    let mut done' : Int32 := t105
    unnamed.N outside (cast Int64 done') -- :164
    if (done' == (1 : Int32)) then -- :165
      unnamed.Number outside one
    let t106 : Ptr ← forward all (toInt i') 8 -- :166
    let t107 : Ptr ← load Ptr t106
    let t108 : Ptr ← forward all (toInt k'2) 8
    let t109 : Ptr ← load Ptr t108
    let t110 : Ptr ← forward all (toInt m) 8
    let t111 : Ptr ← load Ptr t110
    let t112 : Int32 ← outside.openssl.BN_mod_exp_mont_consttime one t107 t109 t111 context Ptr.null
    let t113 : Int32 := t112
    done' := t113
    unnamed.N outside (cast Int64 done') -- :167
    if (done' == (1 : Int32)) then -- :168
      unnamed.Number outside one
    let t114 : Int32 := m
    let t115 : Int32 ← add t114 (1 : Int32)
    let t116 : Int32 := t115
    m := t116
  return m

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :160 -/
def unnamed.Arithmetic.loop_160 (outside : Outside) (all : Ptr) (count : Int32) (context : Ptr) (one : Ptr) (i' : Int32) (k'2₀ : Int32) : M Int32 := do
  let mut k'2 : Int32 := k'2₀
  for _ in Rounds.mk do -- :160
    if !(decide (k'2 < count)) then
      break
    let mut m : Int32 := (0 : Int32) -- :161
    let loop_161 : Int32 ← unnamed.Arithmetic.loop_161 outside all count context one i' k'2 m -- :161
    m := loop_161
    unnamed.End outside -- :170
    let t117 : Int32 ← add k'2 (2 : Int32)
    let t118 : Int32 := t117
    k'2 := t118
  return k'2

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :159 -/
def unnamed.Arithmetic.loop_159 (outside : Outside) (all : Ptr) (count : Int32) (context : Ptr) (one : Ptr) (i'₀ : Int32) : M Int32 := do
  let mut i' : Int32 := i'₀
  for _ in Rounds.mk do -- :159
    if !(decide (i' < count)) then
      break
    let mut k'2 : Int32 := (0 : Int32) -- :160
    let loop_160 : Int32 ← unnamed.Arithmetic.loop_160 outside all count context one i' k'2 -- :160
    k'2 := loop_160
    let t119 : Int32 := i'
    let t120 : Int32 ← add t119 (1 : Int32)
    let t121 : Int32 := t120
    i' := t121
  return i'

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :159 -/
def unnamed.Arithmetic.from_159 (outside : Outside) (all : Ptr) (count : Int32) (context : Ptr) (one : Ptr) (other : Ptr) : M Unit := do
  let mut i' : Int32 := (0 : Int32) -- :159
  let loop_159 : Int32 ← unnamed.Arithmetic.loop_159 outside all count context one i' -- :159
  i' := loop_159
  let from_173 : Unit ← unnamed.Arithmetic.from_173 outside all count context one other -- :173
  return from_173

/-- `(anonymous namespace)::About`, openssl/numbers.cc:18 -/
def unnamed.About (outside : Outside) (own : Ptr) : M Unit := do
  let mut own' : Ptr := own
  unnamed.Number outside own' -- :19
  let t1 : Int32 ← outside.openssl.BN_num_bits own' -- :20
  unnamed.N outside (cast Int64 t1)
  let t2 : Int32 ← outside.openssl.BN_is_zero own' -- :21
  unnamed.N outside (cast Int64 t2)
  let t3 : Int32 ← outside.openssl.BN_is_one own' -- :22
  unnamed.N outside (cast Int64 t3)
  let t4 : Int32 ← outside.openssl.BN_is_odd own' -- :23
  unnamed.N outside (cast Int64 t4)
  let t5 : Int32 ← outside.openssl.BN_is_negative own' -- :24
  unnamed.N outside (cast Int64 t5)
  let t6 : UInt64 ← outside.openssl.BN_get_word own' -- :25
  let t7 : Ptr ← alloc 8
  store t7 t6
  let t8 : Int32 ← outside.c.printf (Ptr.to 13 0) t7

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :137 -/
def unnamed.Arithmetic.loop_137 (outside : Outside) (all : Ptr) (count : Int32) (context : Ptr) (one : Ptr) (other : Ptr) (a : Ptr) (k'₀ : Int32) : M Int32 := do
  let mut k' : Int32 := k'₀
  for _ in Rounds.mk do -- :137
    if !(decide (k' < count)) then
      break
    let t73 : Ptr ← forward all (toInt k') 8 -- :138
    let t74 : Ptr ← load Ptr t73
    let mut b : Ptr := t74
    let t75 : Int32 ← outside.openssl.BN_cmp a b -- :139
    unnamed.N outside (cast Int64 t75)
    let t76 : Int32 ← outside.openssl.BN_ucmp a b -- :140
    unnamed.N outside (cast Int64 t76)
    let t77 : Int32 ← outside.openssl.BN_sub one a b -- :141
    unnamed.N outside (cast Int64 t77)
    unnamed.About outside one -- :142
    let t78 : Int32 ← outside.openssl.BN_mul one a b context -- :143
    unnamed.N outside (cast Int64 t78)
    unnamed.About outside one -- :144
    let t79 : Int32 ← outside.openssl.BN_div one other a b context -- :145
    let mut done : Int32 := t79
    unnamed.N outside (cast Int64 done) -- :146
    if (done == (1 : Int32)) then -- :147
      unnamed.About outside one -- :148
      unnamed.About outside other -- :149
      let t80 : Int32 ← outside.openssl.BN_div Ptr.null other a b context -- :150
      unnamed.N outside (cast Int64 t80)
      unnamed.Number outside other -- :151
      let t81 : Int32 ← outside.openssl.BN_div one Ptr.null a b context -- :152
      unnamed.N outside (cast Int64 t81)
      unnamed.Number outside one -- :153
    unnamed.End outside -- :155
    let t82 : Int32 := k'
    let t83 : Int32 ← add t82 (1 : Int32)
    let t84 : Int32 := t83
    k' := t84
  return k'

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :136 -/
def unnamed.Arithmetic.from_136 (outside : Outside) (all : Ptr) (count : Int32) (context : Ptr) (one : Ptr) (other : Ptr) (i₀ : Int32) (a : Ptr) : M Int32 := do
  let mut i : Int32 := i₀
  unnamed.End outside -- :136
  let mut k' : Int32 := (0 : Int32) -- :137
  let loop_137 : Int32 ← unnamed.Arithmetic.loop_137 outside all count context one other a k' -- :137
  k' := loop_137
  let t85 : Int32 := i
  let t86 : Int32 ← add t85 (1 : Int32)
  let t87 : Int32 := t86
  i := t87
  return i

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :119 -/
def unnamed.Arithmetic.loop_119 (outside : Outside) (one : Ptr) (a : Ptr) (begin2'₀ : Ptr) (end2' : Ptr) : M Ptr := do
  let mut begin2' : Ptr := begin2'₀
  for _ in Rounds.mk do -- :119
    if !(begin2' != end2') then
      break
    let t52 : Int32 ← load Int32 begin2'
    let mut n' : Int32 := t52
    let t53 : Int32 ← outside.openssl.BN_lshift one a n' -- :120
    unnamed.N outside (cast Int64 t53)
    unnamed.Number outside one -- :121
    let t54 : Ptr := begin2'
    let t55 : Ptr ← forward t54 1 4
    let t56 : Ptr := t55
    begin2' := t56
  return begin2'

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :128 -/
def unnamed.Arithmetic.loop_128 (outside : Outside) (one : Ptr) (a : Ptr) (begin2'2₀ : Ptr) (end2'2 : Ptr) : M Ptr := do
  let mut begin2'2 : Ptr := begin2'2₀
  for _ in Rounds.mk do -- :128
    if !(begin2'2 != end2'2) then
      break
    let t65 : UInt64 ← load UInt64 begin2'2
    let mut n'2 : UInt64 := t65
    let t66 : Ptr ← outside.openssl.BN_copy one a -- :129
    unnamed.N outside (cast Int64 (t66 == one))
    let t67 : Int32 ← outside.openssl.BN_add_word one n'2 -- :130
    unnamed.N outside (cast Int64 t67)
    unnamed.Number outside one -- :131
    let t68 : Ptr ← outside.openssl.BN_copy one a -- :132
    unnamed.N outside (cast Int64 (t68 == one))
    let t69 : Int32 ← outside.openssl.BN_sub_word one n'2 -- :133
    unnamed.N outside (cast Int64 t69)
    unnamed.About outside one -- :134
    let t70 : Ptr := begin2'2
    let t71 : Ptr ← forward t70 1 8
    let t72 : Ptr := t71
    begin2'2 := t72
  return begin2'2

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :116 -/
def unnamed.Arithmetic.loop_116 (outside : Outside) (all : Ptr) (count : Int32) (context : Ptr) (one : Ptr) (other : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :116
    if !(decide (i < count)) then
      break
    let t46 : Ptr ← forward all (toInt i) 8 -- :117
    let t47 : Ptr ← load Ptr t46
    let mut a : Ptr := t47
    unnamed.About outside a -- :118
    let t48 : Ptr ← alloc size_of_std_initializer_list_int -- :119
    let t49 : Ptr ← alloc 20
    store t49 (0 : Int32)
    store (t49 +ₚ 4) (1 : Int32)
    store (t49 +ₚ 8) (63 : Int32)
    store (t49 +ₚ 12) (64 : Int32)
    store (t49 +ₚ 16) (130 : Int32)
    store t48 t49
    store (t48 +ₚ 8) (5 : UInt64)
    let range2' : Ptr := t48
    let t50 : Ptr ← std.initializer_list_int.begin range2'
    let mut begin2' : Ptr := t50
    let t51 : Ptr ← std.initializer_list_int.end_ range2'
    let mut end2' : Ptr := t51
    let loop_119 : Ptr ← unnamed.Arithmetic.loop_119 outside one a begin2' end2' -- :119
    begin2' := loop_119
    let t57 : Int32 ← negate (1 : Int32) -- :123
    let t58 : Int32 ← outside.openssl.BN_lshift one a t57
    unnamed.N outside (cast Int64 t58)
    let t59 : Int32 ← outside.openssl.BN_rshift1 one a -- :124
    unnamed.N outside (cast Int64 t59)
    unnamed.About outside one -- :125
    let t60 : Int32 ← outside.openssl.BN_rshift1 one one -- :126
    unnamed.N outside (cast Int64 t60)
    unnamed.Number outside one -- :127
    let t61 : Ptr ← alloc size_of_std_initializer_list_unsigned_long -- :128
    let t62 : Ptr ← alloc 32
    store t62 (0 : UInt64)
    store (t62 +ₚ 8) (1 : UInt64)
    store (t62 +ₚ 16) (255 : UInt64)
    store (t62 +ₚ 24) (18446744073709551615 : UInt64)
    store t61 t62
    store (t61 +ₚ 8) (4 : UInt64)
    let range2'2 : Ptr := t61
    let t63 : Ptr ← std.initializer_list_int.begin range2'2
    let mut begin2'2 : Ptr := t63
    let t64 : Ptr ← std.initializer_list_unsigned_long.end_ range2'2
    let mut end2'2 : Ptr := t64
    let loop_128 : Ptr ← unnamed.Arithmetic.loop_128 outside one a begin2'2 end2'2 -- :128
    begin2'2 := loop_128
    let from_136 : Int32 ← unnamed.Arithmetic.from_136 outside all count context one other i a -- :136
    i := from_136
  return i

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :109 -/
def unnamed.Arithmetic.from_109 (outside : Outside) (all : Ptr) (count₀ : Int32) : M Unit := do
  let mut count : Int32 := count₀
  let t28 : Int32 := count -- :109
  let t29 : Int32 ← add t28 (1 : Int32)
  let t30 : Int32 := t29
  count := t30
  let t31 : Ptr ← forward all (toInt t28) 8
  let t32 : Ptr ← load Ptr t31
  let t33 : Int32 ← outside.openssl.BN_set_word t32 (cast UInt64 (1 : Int32))
  unnamed.N outside (cast Int64 t33)
  let t34 : Ptr ← outside.openssl.BN_new -- :110
  let t35 : Ptr ← forward all (toInt count) 8
  let t36 : Ptr := t34
  store t35 t36
  let t37 : Int32 := count -- :111
  let t38 : Int32 ← add t37 (1 : Int32)
  let t39 : Int32 := t38
  count := t39
  let t40 : Ptr ← forward all (toInt t37) 8
  let t41 : Ptr ← load Ptr t40
  let t42 : Int32 ← outside.openssl.BN_set_word t41 (18446744073709551615 : UInt64)
  unnamed.N outside (cast Int64 t42)
  unnamed.End outside -- :112
  let t43 : Ptr ← outside.openssl.BN_CTX_new -- :113
  let mut context : Ptr := t43
  let t44 : Ptr ← outside.openssl.BN_new -- :114
  let mut one : Ptr := t44
  let t45 : Ptr ← outside.openssl.BN_secure_new -- :115
  let mut other : Ptr := t45
  let mut i : Int32 := (0 : Int32) -- :116
  let loop_116 : Int32 ← unnamed.Arithmetic.loop_116 outside all count context one other i -- :116
  i := loop_116
  let from_159 : Unit ← unnamed.Arithmetic.from_159 outside all count context one other -- :159
  return from_159

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 :103 -/
def unnamed.Arithmetic.loop_103 (outside : Outside) (all : Ptr) (count₀ : Int32) (begin1₀ : Ptr) (end1 : Ptr) : M (Int32 × Ptr) := do
  let mut count : Int32 := count₀
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :103
    if !(begin1 != end1) then
      break
    let t5 : Bool ← load Bool begin1
    let mut isNegative : Bool := t5
    let t6 : Ptr ← alloc size_of_std_initializer_list_int -- :104
    let t7 : Ptr ← alloc 24
    store t7 (0 : Int32)
    store (t7 +ₚ 4) (1 : Int32)
    store (t7 +ₚ 8) (8 : Int32)
    store (t7 +ₚ 12) (9 : Int32)
    store (t7 +ₚ 16) (20 : Int32)
    store (t7 +ₚ 20) (41 : Int32)
    store t6 t7
    store (t6 +ₚ 8) (6 : UInt64)
    let range2 : Ptr := t6
    let t8 : Ptr ← std.initializer_list_int.begin range2
    let mut begin2 : Ptr := t8
    let t9 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t9
    let loop_104 : (Int32 × Ptr) ← unnamed.Arithmetic.loop_104 outside all count isNegative begin2 end2 -- :104
    count := loop_104.1
    begin2 := loop_104.2
    let t22 : Ptr := begin1
    let t23 : Ptr ← forward t22 1 1
    let t24 : Ptr := t23
    begin1 := t24
  return (count, begin1)

/-- `(anonymous namespace)::Arithmetic`, openssl/numbers.cc:100 -/
def unnamed.Arithmetic (outside : Outside) : M Unit := do
  let all : Ptr ← alloc 112 -- :101
  let mut count : Int32 := (0 : Int32) -- :102
  let t1 : Ptr ← alloc size_of_std_initializer_list_bool -- :103
  let t2 : Ptr ← alloc 2
  store t2 false
  store (t2 +ₚ 1) true
  store t1 t2
  store (t1 +ₚ 8) (2 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list_int.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list_bool.end_ range1
  let mut end1 : Ptr := t4
  let loop_103 : (Int32 × Ptr) ← unnamed.Arithmetic.loop_103 outside all count begin1 end1 -- :103
  count := loop_103.1
  begin1 := loop_103.2
  let t25 : Ptr ← outside.openssl.BN_new -- :108
  let t26 : Ptr ← forward all (toInt count) 8
  let t27 : Ptr := t25
  store t26 t27
  let from_109 : Unit ← unnamed.Arithmetic.from_109 outside all count -- :109
  return from_109

/-- `(anonymous namespace)::Bytes`, openssl/numbers.cc:39 :68 -/
def unnamed.Bytes.loop_68 (outside : Outside) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :68
    if !(begin1' != end1') then
      break
    let t43 : Int32 ← load Int32 begin1'
    let mut n' : Int32 := t43
    let t44 : Ptr ← unnamed.Of outside (20 : Int32) (9 : Int32) true -- :69
    let mut own' : Ptr := t44
    unnamed.About outside own' -- :70
    let t45 : Ptr ← forward (Ptr.to 0 0) (toInt (300 : Int32)) 1 -- :71
    let t46 : Ptr ← outside.openssl.BN_bin2bn t45 n' own'
    unnamed.N outside (cast Int64 (t46 == own'))
    unnamed.About outside own' -- :72
    let t47 : Ptr ← outside.openssl.BN_value_one -- :73
    let t48 : Int32 ← outside.openssl.BN_cmp own' t47
    unnamed.N outside (cast Int64 t48)
    let t49 : Int32 ← outside.openssl.BN_add_word own' (cast UInt64 (0 : Int32)) -- :74
    unnamed.N outside (cast Int64 t49)
    unnamed.About outside own' -- :75
    let t50 : Int32 ← outside.openssl.BN_add_word own' (cast UInt64 (5 : Int32)) -- :76
    unnamed.N outside (cast Int64 t50)
    unnamed.About outside own' -- :77
    outside.openssl.BN_free own' -- :78
    let t51 : Ptr := begin1'
    let t52 : Ptr ← forward t51 1 4
    let t53 : Ptr := t52
    begin1' := t53
  return begin1'

/-- `(anonymous namespace)::Bytes`, openssl/numbers.cc:39 :83 -/
def unnamed.Bytes.loop_83 (outside : Outside) (isNegative : Bool) (begin2'₀ : Ptr) (end2' : Ptr) : M Ptr := do
  let mut begin2' : Ptr := begin2'₀
  for _ in Rounds.mk do -- :83
    if !(begin2' != end2') then
      break
    let t63 : Int32 ← load Int32 begin2'
    let mut n'2 : Int32 := t63
    let t64 : Ptr ← unnamed.Of outside (1 : Int32) n'2 isNegative -- :84
    let mut own'2 : Ptr := t64
    let t65 : Ptr ← outside.openssl.BIO_s_mem -- :85
    let t66 : Ptr ← outside.openssl.BIO_new t65
    let mut bio : Ptr := t66
    let t67 : Int32 ← outside.openssl.BN_print bio own'2 -- :86
    unnamed.N outside (cast Int64 t67)
    let data : Ptr ← alloc 8 -- :87
    store data Ptr.null
    let t68 : Int64 ← outside.openssl.BIO_ctrl bio (3 : Int32) (cast Int64 (0 : Int32)) data -- :88
    let mut size' : Int64 := t68
    let t69 : Ptr ← load Ptr data -- :89
    let t70 : Ptr ← alloc 16
    store t70 (cast Int32 size')
    store (t70 +ₚ 8) t69
    let t71 : Int32 ← outside.c.printf (Ptr.to 11 0) t70
    outside.openssl.BIO_free_all bio -- :90
    let t72 : Ptr ← outside.openssl.BIO_new_mem_buf (Ptr.to 12 0) (0 : Int32) -- :91
    let t73 : Ptr := t72
    bio := t73
    let t74 : Int32 ← outside.openssl.BN_print bio own'2 -- :92
    unnamed.N outside (cast Int64 t74)
    outside.openssl.BIO_free_all bio -- :93
    outside.openssl.BN_free own'2 -- :94
    unnamed.End outside -- :95
    let t75 : Ptr := begin2'
    let t76 : Ptr ← forward t75 1 4
    let t77 : Ptr := t76
    begin2' := t77
  return begin2'

/-- `(anonymous namespace)::Bytes`, openssl/numbers.cc:39 :82 -/
def unnamed.Bytes.loop_82 (outside : Outside) (begin1'2₀ : Ptr) (end1'2 : Ptr) : M Ptr := do
  let mut begin1'2 : Ptr := begin1'2₀
  for _ in Rounds.mk do -- :82
    if !(begin1'2 != end1'2) then
      break
    let t58 : Bool ← load Bool begin1'2
    let mut isNegative : Bool := t58
    let t59 : Ptr ← alloc size_of_std_initializer_list_int -- :83
    let t60 : Ptr ← alloc 16
    store t60 (0 : Int32)
    store (t60 +ₚ 4) (1 : Int32)
    store (t60 +ₚ 8) (5 : Int32)
    store (t60 +ₚ 12) (21 : Int32)
    store t59 t60
    store (t59 +ₚ 8) (4 : UInt64)
    let range2' : Ptr := t59
    let t61 : Ptr ← std.initializer_list_int.begin range2'
    let mut begin2' : Ptr := t61
    let t62 : Ptr ← std.initializer_list_int.end_ range2'
    let mut end2' : Ptr := t62
    let loop_83 : Ptr ← unnamed.Bytes.loop_83 outside isNegative begin2' end2' -- :83
    begin2' := loop_83
    let t78 : Ptr := begin1'2
    let t79 : Ptr ← forward t78 1 1
    let t80 : Ptr := t79
    begin1'2 := t80
  return begin1'2

/-- `(anonymous namespace)::Bytes`, openssl/numbers.cc:39 :61 -/
def unnamed.Bytes.from_61 (outside : Outside) : M Unit := do
  let t34 : Int32 ← negate (1 : Int32) -- :61
  let t35 : Ptr ← outside.openssl.BN_bin2bn (Ptr.to 0 0) t34 Ptr.null
  unnamed.N outside (cast Int64 (t35 == Ptr.null))
  let t36 : Ptr ← outside.openssl.BN_dup Ptr.null -- :62
  unnamed.N outside (cast Int64 (t36 == Ptr.null))
  outside.openssl.BN_free Ptr.null -- :63
  outside.openssl.BN_clear_free Ptr.null -- :64
  let t37 : Ptr ← outside.openssl.BN_value_one -- :65
  unnamed.About outside t37
  let t38 : Ptr ← outside.openssl.BN_value_one -- :66
  outside.openssl.BN_free t38
  let t39 : Ptr ← alloc size_of_std_initializer_list_int -- :68
  let t40 : Ptr ← alloc 8
  store t40 (0 : Int32)
  store (t40 +ₚ 4) (3 : Int32)
  store t39 t40
  store (t39 +ₚ 8) (2 : UInt64)
  let range1' : Ptr := t39
  let t41 : Ptr ← std.initializer_list_int.begin range1'
  let mut begin1' : Ptr := t41
  let t42 : Ptr ← std.initializer_list_int.end_ range1'
  let mut end1' : Ptr := t42
  let loop_68 : Ptr ← unnamed.Bytes.loop_68 outside begin1' end1' -- :68
  begin1' := loop_68
  unnamed.End outside -- :80
  let t54 : Ptr ← alloc size_of_std_initializer_list_bool -- :82
  let t55 : Ptr ← alloc 2
  store t55 false
  store (t55 +ₚ 1) true
  store t54 t55
  store (t54 +ₚ 8) (2 : UInt64)
  let range1'2 : Ptr := t54
  let t56 : Ptr ← std.initializer_list_int.begin range1'2
  let mut begin1'2 : Ptr := t56
  let t57 : Ptr ← std.initializer_list_bool.end_ range1'2
  let mut end1'2 : Ptr := t57
  let loop_82 : Ptr ← unnamed.Bytes.loop_82 outside begin1'2 end1'2 -- :82
  begin1'2 := loop_82
  return ()

/-- `(anonymous namespace)::Bytes`, openssl/numbers.cc:39 :44 -/
def unnamed.Bytes.loop_44 (outside : Outside) (own : Ptr) (begin3₀ : Ptr) (end3 : Ptr) : M Ptr := do
  let mut begin3 : Ptr := begin3₀
  for _ in Rounds.mk do -- :44
    if !(begin3 != end3) then
      break
    let t18 : Int32 ← load Int32 begin3
    let mut size : Int32 := t18
    let out'3 : Ptr ← alloc 40 -- :45
    let t19 : Ptr ← Library.memset out'3 (238 : Int32) (40 : UInt64) -- :46
    let t20 : Int32 ← outside.openssl.BN_bn2binpad own out'3 size -- :47
    let mut done : Int32 := t20
    unnamed.N outside (cast Int64 done) -- :48
    if (decide (done > (0 : Int32))) then -- :49
      unnamed.Bytes_2 outside out'3 (cast UInt64 done)
    let t21 : Ptr := begin3
    let t22 : Ptr ← forward t21 1 4
    let t23 : Ptr := t22
    begin3 := t23
  return begin3

/-- `(anonymous namespace)::Bytes`, openssl/numbers.cc:39 :41 -/
def unnamed.Bytes.loop_41 (outside : Outside) (n : Int32) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :41
    if !(begin2 != end2) then
      break
    let t10 : Int32 ← load Int32 begin2
    let mut from_ : Int32 := t10
    let t11 : Ptr ← forward (Ptr.to 0 0) (toInt from_) 1 -- :42
    let t12 : Ptr ← outside.openssl.BN_bin2bn t11 n Ptr.null
    let mut own : Ptr := t12
    unnamed.About outside own -- :43
    let t13 : Ptr ← alloc size_of_std_initializer_list_int -- :44
    let t14 : Ptr ← alloc 24
    store t14 (0 : Int32)
    store (t14 +ₚ 4) (1 : Int32)
    store (t14 +ₚ 8) (8 : Int32)
    store (t14 +ₚ 12) (9 : Int32)
    store (t14 +ₚ 16) (40 : Int32)
    let t15 : Int32 ← negate (1 : Int32)
    store (t14 +ₚ 20) t15
    store t13 t14
    store (t13 +ₚ 8) (6 : UInt64)
    let range3 : Ptr := t13
    let t16 : Ptr ← std.initializer_list_int.begin range3
    let mut begin3 : Ptr := t16
    let t17 : Ptr ← std.initializer_list_int.end_ range3
    let mut end3 : Ptr := t17
    let loop_44 : Ptr ← unnamed.Bytes.loop_44 outside own begin3 end3 -- :44
    begin3 := loop_44
    let t24 : Ptr ← forward (Ptr.to 0 0) (toInt from_) 1 -- :52
    let t25 : Ptr ← outside.openssl.BN_native2bn t24 n own
    unnamed.N outside (cast Int64 (t25 == own))
    unnamed.Number outside own -- :53
    let t26 : Ptr ← outside.openssl.BN_dup own -- :54
    let mut other : Ptr := t26
    let t27 : Int32 ← outside.openssl.BN_cmp own other -- :55
    unnamed.N outside (cast Int64 t27)
    outside.openssl.BN_free other -- :56
    outside.openssl.BN_clear_free own -- :57
    unnamed.End outside -- :58
    let t28 : Ptr := begin2
    let t29 : Ptr ← forward t28 1 4
    let t30 : Ptr := t29
    begin2 := t30
  return begin2

/-- `(anonymous namespace)::Bytes`, openssl/numbers.cc:39 :40 -/
def unnamed.Bytes.loop_40 (outside : Outside) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :40
    if !(begin1 != end1) then
      break
    let t5 : Int32 ← load Int32 begin1
    let mut n : Int32 := t5
    let t6 : Ptr ← alloc size_of_std_initializer_list_int -- :41
    let t7 : Ptr ← alloc 12
    store t7 (0 : Int32)
    store (t7 +ₚ 4) (1 : Int32)
    store (t7 +ₚ 8) (300 : Int32)
    store t6 t7
    store (t6 +ₚ 8) (3 : UInt64)
    let range2 : Ptr := t6
    let t8 : Ptr ← std.initializer_list_int.begin range2
    let mut begin2 : Ptr := t8
    let t9 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t9
    let loop_41 : Ptr ← unnamed.Bytes.loop_41 outside n begin2 end2 -- :41
    begin2 := loop_41
    let t31 : Ptr := begin1
    let t32 : Ptr ← forward t31 1 4
    let t33 : Ptr := t32
    begin1 := t33
  return begin1

/-- `(anonymous namespace)::Bytes`, openssl/numbers.cc:39 -/
def unnamed.Bytes (outside : Outside) : M Unit := do
  let t1 : Ptr ← alloc size_of_std_initializer_list_int -- :40
  let t2 : Ptr ← alloc 32
  store t2 (0 : Int32)
  store (t2 +ₚ 4) (1 : Int32)
  store (t2 +ₚ 8) (2 : Int32)
  store (t2 +ₚ 12) (7 : Int32)
  store (t2 +ₚ 16) (8 : Int32)
  store (t2 +ₚ 20) (9 : Int32)
  store (t2 +ₚ 24) (16 : Int32)
  store (t2 +ₚ 28) (33 : Int32)
  store t1 t2
  store (t1 +ₚ 8) (8 : UInt64)
  let range1 : Ptr := t1
  let t3 : Ptr ← std.initializer_list_int.begin range1
  let mut begin1 : Ptr := t3
  let t4 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t4
  let loop_40 : Ptr ← unnamed.Bytes.loop_40 outside begin1 end1 -- :40
  begin1 := loop_40
  let from_61 : Unit ← unnamed.Bytes.from_61 outside -- :61
  return from_61

/-- `(anonymous namespace)::Parameters`, openssl/numbers.cc:380 :412 -/
def unnamed.Parameters.from_412 (outside : Outside) (builder : Ptr) : M Unit := do
  let t53 : Ptr ← outside.openssl.OSSL_PARAM_BLD_to_param builder -- :412
  let mut all' : Ptr := t53
  let t54 : Ptr ← load Ptr (all' +ₚ at_ossl_param_st_key) -- :413
  unnamed.N outside (cast Int64 (t54 == Ptr.null))
  outside.openssl.OSSL_PARAM_free all' -- :414
  outside.openssl.OSSL_PARAM_free Ptr.null -- :415
  let t55 : Ptr ← outside.openssl.OSSL_PARAM_BLD_to_param Ptr.null -- :416
  unnamed.N outside (cast Int64 (t55 == Ptr.null))
  outside.openssl.OSSL_PARAM_BLD_free builder -- :417
  outside.openssl.OSSL_PARAM_BLD_free Ptr.null -- :418
  let place : Ptr ← alloc 20 -- :419
  let own'2 : Ptr ← alloc size_of_ossl_param_st -- :420
  outside.openssl.OSSL_PARAM_construct_BN own'2 (Ptr.to 4 0) place (20 : UInt64)
  let t56 : Ptr ← load Ptr (own'2 +ₚ at_ossl_param_st_key) -- :421
  unnamed.S outside t56
  let t57 : UInt32 ← load UInt32 (own'2 +ₚ at_ossl_param_st_data_type) -- :422
  unnamed.N outside (cast Int64 t57)
  let t58 : UInt64 ← load UInt64 (own'2 +ₚ at_ossl_param_st_data_size) -- :423
  unnamed.N outside (cast Int64 t58)
  let t59 : Ptr ← load Ptr (own'2 +ₚ at_ossl_param_st_data) -- :424
  unnamed.N outside (cast Int64 (t59 == place))
  unnamed.End outside -- :425
  return ()

/-- `(anonymous namespace)::Parameters`, openssl/numbers.cc:380 :400 -/
def unnamed.Parameters.loop_400 (outside : Outside) (p₀ : Ptr) : M Ptr := do
  let mut p : Ptr := p₀
  for _ in Rounds.mk do -- :400
    let t32 : Ptr ← load Ptr (p +ₚ at_ossl_param_st_key)
    if !(t32 != Ptr.null) then
      break
    let t33 : Ptr ← load Ptr (p +ₚ at_ossl_param_st_key) -- :401
    unnamed.S outside t33
    let t34 : UInt32 ← load UInt32 (p +ₚ at_ossl_param_st_data_type) -- :402
    unnamed.N outside (cast Int64 t34)
    let t35 : UInt64 ← load UInt64 (p +ₚ at_ossl_param_st_data_size) -- :403
    unnamed.N outside (cast Int64 t35)
    let t36 : UInt64 ← load UInt64 (p +ₚ at_ossl_param_st_return_size) -- :404
    let t37 : Int32 ← negate (1 : Int32)
    unnamed.N outside (cast Int64 (t36 == (cast UInt64 t37)))
    let t38 : Ptr ← load Ptr (p +ₚ at_ossl_param_st_data) -- :405
    let t39 : UInt64 ← load UInt64 (p +ₚ at_ossl_param_st_data_size)
    let t40 : UInt32 ← load UInt32 (p +ₚ at_ossl_param_st_data_type)
    unnamed.Bytes_2 outside t38 (t39 + (cast UInt64 (if (t40 == (cast UInt32 (4 : Int32))) then (1 : Int32) else (0 : Int32))))
    unnamed.End outside -- :406
    let t42 : Ptr := p
    let t43 : Ptr ← forward t42 1 40
    let t44 : Ptr := t43
    p := t44
  return p

/-- `(anonymous namespace)::Parameters`, openssl/numbers.cc:380 :399 -/
def unnamed.Parameters.from_399 (outside : Outside) (builder : Ptr) (round_₀ : Int32) (numbers : Ptr) : M Int32 := do
  let mut round_ : Int32 := round_₀
  let t31 : Ptr ← outside.openssl.OSSL_PARAM_BLD_to_param builder -- :399
  let mut all : Ptr := t31
  let mut p : Ptr := all -- :400
  let loop_400 : Ptr ← unnamed.Parameters.loop_400 outside p -- :400
  p := loop_400
  outside.openssl.OSSL_PARAM_free all -- :408
  let range2' : Ptr := numbers -- :409
  let mut begin2' : Ptr := range2'
  let t45 : Ptr ← forward range2' (toInt (7 : Int64)) 8
  let mut end2' : Ptr := t45
  let loop_409 : Ptr ← unnamed.Parameters.loop_409 outside begin2' end2' -- :409
  begin2' := loop_409
  let t50 : Int32 := round_
  let t51 : Int32 ← add t50 (1 : Int32)
  let t52 : Int32 := t51
  round_ := t52
  return round_

/-- `(anonymous namespace)::Parameters`, openssl/numbers.cc:380 :386 -/
def unnamed.Parameters.loop_386 (outside : Outside) (builder : Ptr) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :386
    if !(begin2 != end2) then
      break
    let t10 : Ptr ← load Ptr begin2
    let mut own : Ptr := t10
    let t11 : Int32 ← outside.openssl.OSSL_PARAM_BLD_push_BN builder (Ptr.to 4 0) own
    unnamed.N outside (cast Int64 t11)
    let t12 : Ptr := begin2
    let t13 : Ptr ← forward t12 1 8
    let t14 : Ptr := t13
    begin2 := t14
  return begin2

/-- `(anonymous namespace)::Parameters`, openssl/numbers.cc:380 :382 -/
def unnamed.Parameters.loop_382 (outside : Outside) (builder : Ptr) (round_₀ : Int32) : M Int32 := do
  let mut round_ : Int32 := round_₀
  for _ in Rounds.mk do -- :382
    if !(decide (round_ < (2 : Int32))) then
      break
    let t2 : Ptr ← outside.openssl.BN_secure_new -- :383
    let mut secret : Ptr := t2
    let t3 : Int32 ← outside.openssl.BN_set_word secret (cast UInt64 (19088743 : Int32)) -- :384
    unnamed.N outside (cast Int64 t3)
    let numbers : Ptr ← alloc 56 -- :385
    let t4 : Ptr ← outside.openssl.BN_new
    store numbers t4
    let t5 : Ptr ← unnamed.Of outside (1 : Int32) (1 : Int32) false
    store (numbers +ₚ 8) t5
    let t6 : Ptr ← unnamed.Of outside (20 : Int32) (9 : Int32) false
    store (numbers +ₚ 16) t6
    let t7 : Ptr ← unnamed.Of outside (20 : Int32) (9 : Int32) true
    store (numbers +ₚ 24) t7
    let t8 : Ptr ← unnamed.Of outside (18 : Int32) (2 : Int32) true
    store (numbers +ₚ 32) t8
    store (numbers +ₚ 40) Ptr.null
    store (numbers +ₚ 48) secret
    let range2 : Ptr := numbers -- :386
    let mut begin2 : Ptr := range2
    let t9 : Ptr ← forward range2 (toInt (7 : Int64)) 8
    let mut end2 : Ptr := t9
    let loop_386 : Ptr ← unnamed.Parameters.loop_386 outside builder begin2 end2 -- :386
    begin2 := loop_386
    let t15 : Int32 ← outside.openssl.OSSL_PARAM_BLD_push_utf8_string builder (Ptr.to 5 0) (Ptr.to 6 0) (cast UInt64 (0 : Int32)) -- :387
    unnamed.N outside (cast Int64 t15)
    let t16 : Int32 ← outside.openssl.OSSL_PARAM_BLD_push_utf8_string builder (Ptr.to 7 0) (Ptr.to 6 0) (cast UInt64 (4 : Int32)) -- :388
    unnamed.N outside (cast Int64 t16)
    let t17 : Ptr ← forward (Ptr.to 0 0) (toInt (3 : Int32)) 1 -- :389
    let t18 : Int32 ← outside.openssl.OSSL_PARAM_BLD_push_octet_string builder (Ptr.to 8 0) t17 (cast UInt64 (11 : Int32))
    unnamed.N outside (cast Int64 t18)
    let t19 : Int32 ← outside.openssl.OSSL_PARAM_BLD_push_octet_string builder (Ptr.to 9 0) Ptr.null (cast UInt64 (0 : Int32)) -- :390
    unnamed.N outside (cast Int64 t19)
    unnamed.End outside -- :391
    let t20 : Ptr ← forward numbers (toInt (0 : Int32)) 8 -- :392
    let t21 : Ptr ← load Ptr t20
    let t22 : Int32 ← outside.openssl.OSSL_PARAM_BLD_push_BN builder Ptr.null t21
    unnamed.N outside (cast Int64 t22)
    let t23 : Ptr ← forward numbers (toInt (0 : Int32)) 8 -- :393
    let t24 : Ptr ← load Ptr t23
    let t25 : Int32 ← outside.openssl.OSSL_PARAM_BLD_push_BN Ptr.null (Ptr.to 4 0) t24
    unnamed.N outside (cast Int64 t25)
    let t26 : Int32 ← outside.openssl.OSSL_PARAM_BLD_push_utf8_string builder (Ptr.to 5 0) Ptr.null (cast UInt64 (0 : Int32)) -- :394
    unnamed.N outside (cast Int64 t26)
    let t27 : Int32 ← outside.openssl.OSSL_PARAM_BLD_push_octet_string builder (Ptr.to 8 0) Ptr.null (cast UInt64 (3 : Int32)) -- :395
    unnamed.N outside (cast Int64 t27)
    unnamed.End outside -- :396
    if (round_ == (1 : Int32)) then -- :398
      let t28 : Ptr ← forward numbers (toInt (2 : Int32)) 8
      let t29 : Ptr ← load Ptr t28
      let t30 : Int32 ← outside.openssl.BN_set_word t29 (cast UInt64 (5 : Int32))
      unnamed.N outside (cast Int64 t30)
    let from_399 : Int32 ← unnamed.Parameters.from_399 outside builder round_ numbers -- :399
    round_ := from_399
  return round_

/-- `(anonymous namespace)::Parameters`, openssl/numbers.cc:380 -/
def unnamed.Parameters (outside : Outside) : M Unit := do
  let t1 : Ptr ← outside.openssl.OSSL_PARAM_BLD_new -- :381
  let mut builder : Ptr := t1
  let mut round_ : Int32 := (0 : Int32) -- :382
  let loop_382 : Int32 ← unnamed.Parameters.loop_382 outside builder round_ -- :382
  round_ := loop_382
  let from_412 : Unit ← unnamed.Parameters.from_412 outside builder -- :412
  return from_412

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :346 -/
def unnamed.Primes.loop_346 (outside : Outside) (context : Ptr) (own : Ptr) (add_ : Ptr) (rest : Ptr) (left : Ptr) (shift : Int32) (kind : Int32) (begin3₀ : Ptr) (end3 : Ptr) : M Ptr := do
  let mut begin3 : Ptr := begin3₀
  for _ in Rounds.mk do -- :346
    if !(begin3 != end3) then
      break
    let t134 : Int32 ← load Int32 begin3
    let mut safe' : Int32 := t134
    if ((safe' == (1 : Int32)) && (decide (kind ≥ (2 : Int32)))) then -- :348
      let t135 : Ptr := begin3
      let t136 : Ptr ← forward t135 1 4
      let t137 : Ptr := t136
      begin3 := t137
      continue
    let t138 : Int32 ← outside.openssl.BN_set_word add_ (cast UInt64 (40 : Int32)) -- :349
    unnamed.N outside (cast Int64 t138)
    let t139 : Int32 ← outside.openssl.BN_lshift add_ add_ shift -- :350
    unnamed.N outside (cast Int64 t139)
    let t140 : Int32 ← outside.openssl.BN_set_word rest (cast UInt64 (23 : Int32)) -- :351
    unnamed.N outside (cast Int64 t140)
    let t141 : Ptr ← outside.openssl.BN_new -- :352
    let mut zero_ : Ptr := t141
    if (kind == (1 : Int32)) then -- :353
      let t142 : Int32 ← outside.openssl.BN_sub add_ zero_ add_
      unnamed.N outside (cast Int64 t142)
    if (kind == (2 : Int32)) then -- :354
      let t143 : Int32 ← outside.openssl.BN_sub rest zero_ rest
      unnamed.N outside (cast Int64 t143)
    if (kind == (3 : Int32)) then -- :355
      let t144 : Int32 ← outside.openssl.BN_sub add_ zero_ add_
      unnamed.N outside (cast Int64 t144)
    if (kind == (3 : Int32)) then -- :356
      let t145 : Int32 ← outside.openssl.BN_sub rest zero_ rest
      unnamed.N outside (cast Int64 t145)
    outside.openssl.BN_free zero_ -- :357
    let t146 : Int32 ← outside.openssl.BN_generate_prime_ex own (200 : Int32) safe' add_ rest Ptr.null -- :358
    let mut done'2 : Int32 := t146
    unnamed.N outside (cast Int64 done'2) -- :359
    if (done'2 != (1 : Int32)) then -- :360
      let t147 : Ptr := begin3
      let t148 : Ptr ← forward t147 1 4
      let t149 : Ptr := t148
      begin3 := t149
      continue
    let t150 : Int32 ← outside.openssl.BN_check_prime own context Ptr.null -- :361
    unnamed.N outside (cast Int64 t150)
    let t151 : Int32 ← outside.openssl.BN_num_bits own -- :362
    unnamed.N outside (cast Int64 (decide (t151 ≥ (200 : Int32))))
    let t152 : Int32 ← outside.openssl.BN_is_negative own -- :363
    unnamed.N outside (cast Int64 t152)
    let t153 : Int32 ← outside.openssl.BN_div Ptr.null left own add_ context -- :364
    unnamed.N outside (cast Int64 t153)
    unnamed.Number outside left -- :365
    unnamed.End outside -- :366
    let t154 : Ptr := begin3
    let t155 : Ptr ← forward t154 1 4
    let t156 : Ptr := t155
    begin3 := t156
  return begin3

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :345 -/
def unnamed.Primes.loop_345 (outside : Outside) (context : Ptr) (own : Ptr) (add_ : Ptr) (rest : Ptr) (left : Ptr) (shift : Int32) (kind₀ : Int32) : M Int32 := do
  let mut kind : Int32 := kind₀
  for _ in Rounds.mk do -- :345
    if !(decide (kind < (4 : Int32))) then
      break
    let t130 : Ptr ← alloc size_of_std_initializer_list_int -- :346
    let t131 : Ptr ← alloc 8
    store t131 (0 : Int32)
    store (t131 +ₚ 4) (1 : Int32)
    store t130 t131
    store (t130 +ₚ 8) (2 : UInt64)
    let range3 : Ptr := t130
    let t132 : Ptr ← std.initializer_list_int.begin range3
    let mut begin3 : Ptr := t132
    let t133 : Ptr ← std.initializer_list_int.end_ range3
    let mut end3 : Ptr := t133
    let loop_346 : Ptr ← unnamed.Primes.loop_346 outside context own add_ rest left shift kind begin3 end3 -- :346
    begin3 := loop_346
    let t157 : Int32 := kind
    let t158 : Int32 ← add t157 (1 : Int32)
    let t159 : Int32 := t158
    kind := t159
  return kind

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :344 -/
def unnamed.Primes.loop_344 (outside : Outside) (context : Ptr) (own : Ptr) (add_ : Ptr) (rest : Ptr) (left : Ptr) (begin1'3₀ : Ptr) (end1'3 : Ptr) : M Ptr := do
  let mut begin1'3 : Ptr := begin1'3₀
  for _ in Rounds.mk do -- :344
    if !(begin1'3 != end1'3) then
      break
    let t129 : Int32 ← load Int32 begin1'3
    let mut shift : Int32 := t129
    let mut kind : Int32 := (0 : Int32) -- :345
    let loop_345 : Int32 ← unnamed.Primes.loop_345 outside context own add_ rest left shift kind -- :345
    kind := loop_345
    let t160 : Ptr := begin1'3
    let t161 : Ptr ← forward t160 1 4
    let t162 : Ptr := t161
    begin1'3 := t162
  return begin1'3

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :344 -/
def unnamed.Primes.from_344 (outside : Outside) (context : Ptr) (report : Ptr) (own : Ptr) (add_ : Ptr) (rest : Ptr) (left : Ptr) : M Unit := do
  let t125 : Ptr ← alloc size_of_std_initializer_list_int -- :344
  let t126 : Ptr ← alloc 20
  store t126 (30 : Int32)
  store (t126 +ₚ 4) (58 : Int32)
  store (t126 +ₚ 8) (59 : Int32)
  store (t126 +ₚ 12) (64 : Int32)
  store (t126 +ₚ 16) (90 : Int32)
  store t125 t126
  store (t125 +ₚ 8) (5 : UInt64)
  let range1'3 : Ptr := t125
  let t127 : Ptr ← std.initializer_list_int.begin range1'3
  let mut begin1'3 : Ptr := t127
  let t128 : Ptr ← std.initializer_list_int.end_ range1'3
  let mut end1'3 : Ptr := t128
  let loop_344 : Ptr ← unnamed.Primes.loop_344 outside context own add_ rest left begin1'3 end1'3 -- :344
  begin1'3 := loop_344
  let t163 : Int32 ← load Int32 (Ptr.to 2 0) -- :370
  unnamed.N outside (cast Int64 t163)
  outside.openssl.BN_free add_ -- :371
  outside.openssl.BN_free rest -- :372
  outside.openssl.BN_free left -- :373
  outside.openssl.BN_free own -- :374
  outside.openssl.BN_GENCB_free report -- :375
  outside.openssl.BN_GENCB_free Ptr.null -- :376
  outside.openssl.BN_CTX_free context -- :377
  return ()

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :318 -/
def unnamed.Primes.loop_318 (outside : Outside) (context : Ptr) (report : Ptr) (own : Ptr) (add_ : Ptr) (rest : Ptr) (left : Ptr) (bits : Int32) (safe : Int32) (step₀ : Int32) : M Int32 := do
  let mut step : Int32 := step₀
  for _ in Rounds.mk do -- :318
    if !(decide (step < (4 : Int32))) then
      break
    if ((decide (step > (0 : Int32))) && (decide (bits < (12 : Int32)))) then -- :320
      let t93 : Int32 := step
      let t94 : Int32 ← add t93 (1 : Int32)
      let t95 : Int32 := t94
      step := t95
      continue
    if ((decide (bits < (0 : Int32))) && (decide (step > (0 : Int32)))) then -- :321
      let t96 : Int32 := step
      let t97 : Int32 ← add t96 (1 : Int32)
      let t98 : Int32 := t97
      step := t98
      continue
    let t99 : Int32 ← outside.openssl.BN_set_word add_ (cast UInt64 (40 : Int32)) -- :322
    unnamed.N outside (cast Int64 t99)
    let t100 : Int32 ← outside.openssl.BN_set_word rest (cast UInt64 (23 : Int32)) -- :323
    unnamed.N outside (cast Int64 t100)
    let t104 : Int32 ← outside.openssl.BN_generate_prime_ex own bits safe (if (step == (0 : Int32)) then Ptr.null else add_) (if (decide (step < (2 : Int32))) then Ptr.null else rest) (if (step == (3 : Int32)) then report else Ptr.null) -- :324
    let mut done' : Int32 := t104
    if (step != (3 : Int32)) then -- :325
      unnamed.N outside (cast Int64 done')
    if (done' != (1 : Int32)) then -- :326
      let t105 : Int32 := step
      let t106 : Int32 ← add t105 (1 : Int32)
      let t107 : Int32 := t106
      step := t107
      continue
    let t108 : Ptr ← alloc 0 -- :327
    let t109 : Int32 ← outside.c.printf (Ptr.to 10 0) t108
    let t110 : Int32 ← outside.openssl.BN_check_prime own context Ptr.null -- :328
    unnamed.N outside (cast Int64 t110)
    let t111 : Int32 ← outside.openssl.BN_num_bits own -- :329
    unnamed.N outside (cast Int64 (decide (t111 ≥ bits)))
    if (step == (0 : Int32)) then -- :330
      let t112 : Int32 ← outside.openssl.BN_num_bits own
      unnamed.N outside (cast Int64 (t112 == bits))
    if (decide (step > (0 : Int32))) then -- :331
      let t113 : Int32 ← outside.openssl.BN_div Ptr.null left own add_ context -- :332
      unnamed.N outside (cast Int64 t113)
      unnamed.Number outside left -- :333
    if (safe == (1 : Int32)) then -- :335
      let t114 : Int32 ← outside.openssl.BN_rshift1 left own -- :336
      unnamed.N outside (cast Int64 t114)
      let t115 : Int32 ← outside.openssl.BN_check_prime left context Ptr.null -- :337
      unnamed.N outside (cast Int64 t115)
    let t116 : Int32 := step
    let t117 : Int32 ← add t116 (1 : Int32)
    let t118 : Int32 := t117
    step := t118
  return step

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :317 -/
def unnamed.Primes.loop_317 (outside : Outside) (context : Ptr) (report : Ptr) (own : Ptr) (add_ : Ptr) (rest : Ptr) (left : Ptr) (bits : Int32) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :317
    if !(begin2 != end2) then
      break
    let t92 : Int32 ← load Int32 begin2
    let mut safe : Int32 := t92
    let mut step : Int32 := (0 : Int32) -- :318
    let loop_318 : Int32 ← unnamed.Primes.loop_318 outside context report own add_ rest left bits safe step -- :318
    step := loop_318
    unnamed.End outside -- :340
    let t119 : Ptr := begin2
    let t120 : Ptr ← forward t119 1 4
    let t121 : Ptr := t120
    begin2 := t121
  return begin2

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :316 -/
def unnamed.Primes.loop_316 (outside : Outside) (context : Ptr) (report : Ptr) (own : Ptr) (add_ : Ptr) (rest : Ptr) (left : Ptr) (begin1'2₀ : Ptr) (end1'2 : Ptr) : M Ptr := do
  let mut begin1'2 : Ptr := begin1'2₀
  for _ in Rounds.mk do -- :316
    if !(begin1'2 != end1'2) then
      break
    let t87 : Int32 ← load Int32 begin1'2
    let mut bits : Int32 := t87
    let t88 : Ptr ← alloc size_of_std_initializer_list_int -- :317
    let t89 : Ptr ← alloc 8
    store t89 (0 : Int32)
    store (t89 +ₚ 4) (1 : Int32)
    store t88 t89
    store (t88 +ₚ 8) (2 : UInt64)
    let range2 : Ptr := t88
    let t90 : Ptr ← std.initializer_list_int.begin range2
    let mut begin2 : Ptr := t90
    let t91 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t91
    let loop_317 : Ptr ← unnamed.Primes.loop_317 outside context report own add_ rest left bits begin2 end2 -- :317
    begin2 := loop_317
    let t122 : Ptr := begin1'2
    let t123 : Ptr ← forward t122 1 4
    let t124 : Ptr := t123
    begin1'2 := t124
  return begin1'2

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :310 -/
def unnamed.Primes.from_310 (outside : Outside) (context : Ptr) (report : Ptr) (own : Ptr) : M Unit := do
  let t76 : Ptr ← outside.openssl.BN_get_rfc2409_prime_768 own -- :310
  let t77 : Int32 ← outside.openssl.BN_check_prime t76 context Ptr.null
  unnamed.N outside (cast Int64 t77)
  unnamed.End outside -- :311
  let t78 : Ptr ← outside.openssl.BN_new -- :312
  let mut add_ : Ptr := t78
  let t79 : Ptr ← outside.openssl.BN_new -- :313
  let mut rest : Ptr := t79
  let t80 : Ptr ← outside.openssl.BN_new -- :314
  let mut left : Ptr := t80
  let t81 : Int32 := (1000000 : Int32) -- :315
  store (Ptr.to 3 0) t81
  let t82 : Ptr ← alloc size_of_std_initializer_list_int -- :316
  let t83 : Ptr ← alloc 60
  let t84 : Int32 ← negate (5 : Int32)
  store t83 t84
  store (t83 +ₚ 4) (0 : Int32)
  store (t83 +ₚ 8) (1 : Int32)
  store (t83 +ₚ 12) (2 : Int32)
  store (t83 +ₚ 16) (3 : Int32)
  store (t83 +ₚ 20) (4 : Int32)
  store (t83 +ₚ 24) (5 : Int32)
  store (t83 +ₚ 28) (6 : Int32)
  store (t83 +ₚ 32) (7 : Int32)
  store (t83 +ₚ 36) (12 : Int32)
  store (t83 +ₚ 40) (31 : Int32)
  store (t83 +ₚ 44) (32 : Int32)
  store (t83 +ₚ 48) (33 : Int32)
  store (t83 +ₚ 52) (64 : Int32)
  store (t83 +ₚ 56) (100 : Int32)
  store t82 t83
  store (t82 +ₚ 8) (15 : UInt64)
  let range1'2 : Ptr := t82
  let t85 : Ptr ← std.initializer_list_int.begin range1'2
  let mut begin1'2 : Ptr := t85
  let t86 : Ptr ← std.initializer_list_int.end_ range1'2
  let mut end1'2 : Ptr := t86
  let loop_316 : Ptr ← unnamed.Primes.loop_316 outside context report own add_ rest left begin1'2 end1'2 -- :316
  begin1'2 := loop_316
  let from_344 : Unit ← unnamed.Primes.from_344 outside context report own add_ rest left -- :344
  return from_344

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :268 -/
def unnamed.Primes.loop_268 (outside : Outside) (own : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :268
    if !(decide (i < (8 : Int32))) then
      break
    let mut there : Ptr := Ptr.null -- :269
    let mut made : Ptr := Ptr.null -- :270
    let t39 : Int32 := i -- :271
    if t39 == (0 : Int32) then
      let t40 : Ptr ← outside.openssl.BN_get_rfc2409_prime_768 own -- :273
      let t41 : Ptr := t40
      there := t41
      let t42 : Ptr ← outside.openssl.BN_get_rfc2409_prime_768 Ptr.null -- :274
      let t43 : Ptr := t42
      made := t43
    else
      let part_277 : (Ptr × Ptr) ← unnamed.Primes.part_277 outside own there made t39 -- :277
      there := part_277.1
      made := part_277.2
    unnamed.N outside (cast Int64 (there == own)) -- :304
    unnamed.About outside own -- :305
    let t72 : Int32 ← outside.openssl.BN_cmp own made -- :306
    unnamed.N outside (cast Int64 t72)
    outside.openssl.BN_free made -- :307
    unnamed.End outside -- :308
    let t73 : Int32 := i
    let t74 : Int32 ← add t73 (1 : Int32)
    let t75 : Int32 := t74
    i := t75
  return i

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :268 -/
def unnamed.Primes.from_268 (outside : Outside) (context : Ptr) (report : Ptr) (own : Ptr) : M Unit := do
  let mut i : Int32 := (0 : Int32) -- :268
  let loop_268 : Int32 ← unnamed.Primes.loop_268 outside own i -- :268
  i := loop_268
  let from_310 : Unit ← unnamed.Primes.from_310 outside context report own -- :310
  return from_310

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :246 -/
def unnamed.Primes.loop_246 (outside : Outside) (context : Ptr) (own : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :246
    if !(begin1 != end1) then
      break
    let t11 : Int32 ← load Int32 begin1
    let mut n : UInt64 := (cast UInt64 t11)
    let t12 : Int32 ← outside.openssl.BN_set_word own n -- :247
    unnamed.N outside (cast Int64 t12)
    let t13 : Int32 ← outside.openssl.BN_check_prime own context Ptr.null -- :248
    unnamed.N outside (cast Int64 t13)
    let t14 : Int32 ← outside.openssl.BN_check_prime own Ptr.null Ptr.null -- :249
    unnamed.N outside (cast Int64 t14)
    let t15 : Ptr := begin1
    let t16 : Ptr ← forward t15 1 4
    let t17 : Ptr := t16
    begin1 := t17
  return begin1

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 :255 -/
def unnamed.Primes.loop_255 (outside : Outside) (context : Ptr) (report : Ptr) (own : Ptr) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :255
    if !(begin1' != end1') then
      break
    let t25 : Int32 ← load Int32 begin1'
    let mut n' : UInt64 := (cast UInt64 t25)
    let t26 : Ptr ← Library.memset (Ptr.to 1 0) (0 : Int32) (12 : UInt64) -- :256
    let t27 : Int32 := (1000 : Int32) -- :257
    store (Ptr.to 3 0) t27
    let t28 : Int32 ← outside.openssl.BN_set_word own n' -- :258
    unnamed.N outside (cast Int64 t28)
    let t29 : Int32 ← outside.openssl.BN_check_prime own context report -- :259
    let mut done : Int32 := t29
    unnamed.N outside (cast Int64 done) -- :260
    let t30 : Ptr ← forward (Ptr.to 1 0) (toInt (0 : Int32)) 4 -- :261
    let t31 : Int32 ← load Int32 t30
    unnamed.N outside (cast Int64 t31)
    if (done == (1 : Int32)) then -- :262
      let t32 : Ptr ← forward (Ptr.to 1 0) (toInt (1 : Int32)) 4
      let t33 : Int32 ← load Int32 t32
      unnamed.N outside (cast Int64 t33)
    let t34 : Int32 := (7 : Int32) -- :263
    store (Ptr.to 3 0) t34
    let t35 : Int32 ← outside.openssl.BN_check_prime own context report -- :264
    unnamed.N outside (cast Int64 t35)
    unnamed.End outside -- :265
    let t36 : Ptr := begin1'
    let t37 : Ptr ← forward t36 1 4
    let t38 : Ptr := t37
    begin1' := t38
  return begin1'

/-- `(anonymous namespace)::Primes`, openssl/numbers.cc:241 -/
def unnamed.Primes (outside : Outside) : M Unit := do
  let t1 : Ptr ← outside.openssl.BN_CTX_new -- :242
  let mut context : Ptr := t1
  let t2 : Ptr ← outside.openssl.BN_GENCB_new -- :243
  let mut report : Ptr := t2
  outside.openssl.BN_GENCB_set report (Ptr.code 0) (Ptr.to 0 0) -- :244
  let t3 : Ptr ← outside.openssl.BN_new -- :245
  let mut own : Ptr := t3
  let t4 : Ptr ← alloc size_of_std_initializer_list_int -- :246
  let t5 : Ptr ← alloc 68
  store t5 (0 : Int32)
  store (t5 +ₚ 4) (1 : Int32)
  store (t5 +ₚ 8) (2 : Int32)
  store (t5 +ₚ 12) (3 : Int32)
  store (t5 +ₚ 16) (4 : Int32)
  store (t5 +ₚ 20) (5 : Int32)
  store (t5 +ₚ 24) (9 : Int32)
  store (t5 +ₚ 28) (25 : Int32)
  store (t5 +ₚ 32) (307 : Int32)
  store (t5 +ₚ 36) (311 : Int32)
  store (t5 +ₚ 40) (313 : Int32)
  store (t5 +ₚ 44) (561 : Int32)
  let t6 : Int32 ← mul (307 : Int32) (307 : Int32)
  store (t5 +ₚ 48) t6
  let t7 : Int32 ← mul (313 : Int32) (313 : Int32)
  store (t5 +ₚ 52) t7
  let t8 : Int32 ← mul (317 : Int32) (331 : Int32)
  store (t5 +ₚ 56) t8
  store (t5 +ₚ 60) (1000003 : Int32)
  store (t5 +ₚ 64) (2147483647 : Int32)
  store t4 t5
  store (t4 +ₚ 8) (17 : UInt64)
  let range1 : Ptr := t4
  let t9 : Ptr ← std.initializer_list_int.begin range1
  let mut begin1 : Ptr := t9
  let t10 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t10
  let loop_246 : Ptr ← unnamed.Primes.loop_246 outside context own begin1 end1 -- :246
  begin1 := loop_246
  let t18 : Int32 ← outside.openssl.BN_set_word own (cast UInt64 (7 : Int32)) -- :251
  unnamed.N outside (cast Int64 t18)
  let t19 : Int32 ← outside.openssl.BN_sub_word own (cast UInt64 (14 : Int32)) -- :252
  unnamed.N outside (cast Int64 t19)
  let t20 : Int32 ← outside.openssl.BN_check_prime own context Ptr.null -- :253
  unnamed.N outside (cast Int64 t20)
  unnamed.End outside -- :254
  let t21 : Ptr ← alloc size_of_std_initializer_list_int -- :255
  let t22 : Ptr ← alloc 16
  store t22 (3 : Int32)
  store (t22 +ₚ 4) (313 : Int32)
  store (t22 +ₚ 8) (1000003 : Int32)
  store (t22 +ₚ 12) (99400891 : Int32)
  store t21 t22
  store (t21 +ₚ 8) (4 : UInt64)
  let range1' : Ptr := t21
  let t23 : Ptr ← std.initializer_list_int.begin range1'
  let mut begin1' : Ptr := t23
  let t24 : Ptr ← std.initializer_list_int.end_ range1'
  let mut end1' : Ptr := t24
  let loop_255 : Ptr ← unnamed.Primes.loop_255 outside context report own begin1' end1' -- :255
  begin1' := loop_255
  let from_268 : Unit ← unnamed.Primes.from_268 outside context report own -- :268
  return from_268

/-- `(anonymous namespace)::Random`, openssl/numbers.cc:189 :215 -/
def unnamed.Random.loop_215 (outside : Outside) (own : Ptr) (range : Ptr) (i₀ : Int32) : M Int32 := do
  let mut i : Int32 := i₀
  for _ in Rounds.mk do -- :215
    if !(decide (i < (5 : Int32))) then
      break
    let t46 : Int32 ← outside.openssl.BN_priv_rand_range own range -- :216
    let mut done' : Int32 := t46
    unnamed.N outside (cast Int64 done') -- :217
    if (done' == (1 : Int32)) then -- :218
      let t47 : Int32 ← outside.openssl.BN_cmp own range
      unnamed.N outside (cast Int64 (decide (t47 < (0 : Int32))))
    let t48 : Int32 := i
    let t49 : Int32 ← add t48 (1 : Int32)
    let t50 : Int32 := t49
    i := t50
  return i

/-- `(anonymous namespace)::Random`, openssl/numbers.cc:189 :213 -/
def unnamed.Random.loop_213 (outside : Outside) (own : Ptr) (range : Ptr) (begin1'₀ : Ptr) (end1' : Ptr) : M Ptr := do
  let mut begin1' : Ptr := begin1'₀
  for _ in Rounds.mk do -- :213
    if !(begin1' != end1') then
      break
    let t44 : UInt64 ← load UInt64 begin1'
    let mut most_ : UInt64 := t44
    let t45 : Int32 ← outside.openssl.BN_set_word range most_ -- :214
    unnamed.N outside (cast Int64 t45)
    let mut i : Int32 := (0 : Int32) -- :215
    let loop_215 : Int32 ← unnamed.Random.loop_215 outside own range i -- :215
    i := loop_215
    unnamed.End outside -- :220
    let t51 : Ptr := begin1'
    let t52 : Ptr ← forward t51 1 8
    let t53 : Ptr := t52
    begin1' := t53
  return begin1'

/-- `(anonymous namespace)::Random`, openssl/numbers.cc:189 :212 -/
def unnamed.Random.from_212 (outside : Outside) (own : Ptr) : M Unit := do
  let t38 : Ptr ← outside.openssl.BN_new -- :212
  let mut range : Ptr := t38
  let t39 : Ptr ← alloc size_of_std_initializer_list_unsigned_long -- :213
  let t40 : Ptr ← alloc 80
  store t40 (0 : UInt64)
  store (t40 +ₚ 8) (1 : UInt64)
  store (t40 +ₚ 16) (2 : UInt64)
  store (t40 +ₚ 24) (3 : UInt64)
  store (t40 +ₚ 32) (4 : UInt64)
  store (t40 +ₚ 40) (5 : UInt64)
  store (t40 +ₚ 48) (8 : UInt64)
  store (t40 +ₚ 56) (9 : UInt64)
  store (t40 +ₚ 64) (1000 : UInt64)
  let t41 : UInt64 ← shiftLeft (1 : UInt64) (40 : Int32)
  store (t40 +ₚ 72) t41
  store t39 t40
  store (t39 +ₚ 8) (10 : UInt64)
  let range1' : Ptr := t39
  let t42 : Ptr ← std.initializer_list_int.begin range1'
  let mut begin1' : Ptr := t42
  let t43 : Ptr ← std.initializer_list_unsigned_long.end_ range1'
  let mut end1' : Ptr := t43
  let loop_213 : Ptr ← unnamed.Random.loop_213 outside own range begin1' end1' -- :213
  begin1' := loop_213
  let t54 : Int32 ← outside.openssl.BN_sub_word range (cast UInt64 (5000 : Int32)) -- :222
  unnamed.N outside (cast Int64 t54)
  let t55 : UInt64 ← shiftLeft (1 : UInt64) (41 : Int32) -- :223
  let t56 : Int32 ← outside.openssl.BN_sub_word range t55
  unnamed.N outside (cast Int64 t56)
  let t57 : Int32 ← outside.openssl.BN_priv_rand_range own range -- :224
  unnamed.N outside (cast Int64 t57)
  let t58 : Int32 ← outside.openssl.BN_priv_rand_range Ptr.null range -- :225
  unnamed.N outside (cast Int64 t58)
  unnamed.End outside -- :226
  outside.openssl.BN_free own -- :227
  outside.openssl.BN_free range -- :228
  return ()

/-- `(anonymous namespace)::Random`, openssl/numbers.cc:189 :197 -/
def unnamed.Random.part_197 (outside : Outside) (own : Ptr) (bits : Int32) (top : Int32) (bottom : Int32) : M Unit := do
  let t20 : Int32 ← outside.openssl.BN_num_bits own -- :197
  unnamed.N outside (cast Int64 (decide (t20 ≤ bits)))
  if (decide (top ≥ (0 : Int32))) then -- :198
    let t21 : Int32 ← outside.openssl.BN_num_bits own
    unnamed.N outside (cast Int64 (t21 == bits))
  if (bottom == (1 : Int32)) then -- :199
    let t22 : Int32 ← outside.openssl.BN_is_odd own
    unnamed.N outside (cast Int64 t22)
  if (top == (1 : Int32)) then -- :200
    let t23 : Ptr ← outside.openssl.BN_new -- :201
    let mut half : Ptr := t23
    let t24 : Ptr ← outside.openssl.BN_value_one -- :202
    let t25 : Int32 ← sub bits (2 : Int32)
    let t26 : Int32 ← outside.openssl.BN_lshift half t24 t25
    unnamed.N outside (cast Int64 t26)
    let t27 : Int32 ← outside.openssl.BN_sub half own half -- :203
    unnamed.N outside (cast Int64 t27)
    let t28 : Int32 ← outside.openssl.BN_num_bits half -- :204
    unnamed.N outside (cast Int64 (t28 == bits))
    outside.openssl.BN_free half -- :205
  return ()

/-- `(anonymous namespace)::Random`, openssl/numbers.cc:189 :193 -/
def unnamed.Random.loop_193 (outside : Outside) (own : Ptr) (bits : Int32) (top : Int32) (begin3₀ : Ptr) (end3 : Ptr) : M Ptr := do
  let mut begin3 : Ptr := begin3₀
  for _ in Rounds.mk do -- :193
    if !(begin3 != end3) then
      break
    let t18 : Int32 ← load Int32 begin3
    let mut bottom : Int32 := t18
    let t19 : Int32 ← outside.openssl.BN_priv_rand own bits top bottom -- :194
    let mut done : Int32 := t19
    unnamed.N outside (cast Int64 done) -- :195
    if (done == (1 : Int32)) then -- :196
      unnamed.Random.part_197 outside own bits top bottom -- :197
    let t29 : Ptr := begin3
    let t30 : Ptr ← forward t29 1 4
    let t31 : Ptr := t30
    begin3 := t31
  return begin3

/-- `(anonymous namespace)::Random`, openssl/numbers.cc:189 :192 -/
def unnamed.Random.loop_192 (outside : Outside) (own : Ptr) (bits : Int32) (begin2₀ : Ptr) (end2 : Ptr) : M Ptr := do
  let mut begin2 : Ptr := begin2₀
  for _ in Rounds.mk do -- :192
    if !(begin2 != end2) then
      break
    let t13 : Int32 ← load Int32 begin2
    let mut top : Int32 := t13
    let t14 : Ptr ← alloc size_of_std_initializer_list_int -- :193
    let t15 : Ptr ← alloc 8
    store t15 (0 : Int32)
    store (t15 +ₚ 4) (1 : Int32)
    store t14 t15
    store (t14 +ₚ 8) (2 : UInt64)
    let range3 : Ptr := t14
    let t16 : Ptr ← std.initializer_list_int.begin range3
    let mut begin3 : Ptr := t16
    let t17 : Ptr ← std.initializer_list_int.end_ range3
    let mut end3 : Ptr := t17
    let loop_193 : Ptr ← unnamed.Random.loop_193 outside own bits top begin3 end3 -- :193
    begin3 := loop_193
    let t32 : Ptr := begin2
    let t33 : Ptr ← forward t32 1 4
    let t34 : Ptr := t33
    begin2 := t34
  return begin2

/-- `(anonymous namespace)::Random`, openssl/numbers.cc:189 :191 -/
def unnamed.Random.loop_191 (outside : Outside) (own : Ptr) (begin1₀ : Ptr) (end1 : Ptr) : M Ptr := do
  let mut begin1 : Ptr := begin1₀
  for _ in Rounds.mk do -- :191
    if !(begin1 != end1) then
      break
    let t7 : Int32 ← load Int32 begin1
    let mut bits : Int32 := t7
    let t8 : Ptr ← alloc size_of_std_initializer_list_int -- :192
    let t9 : Ptr ← alloc 12
    let t10 : Int32 ← negate (1 : Int32)
    store t9 t10
    store (t9 +ₚ 4) (0 : Int32)
    store (t9 +ₚ 8) (1 : Int32)
    store t8 t9
    store (t8 +ₚ 8) (3 : UInt64)
    let range2 : Ptr := t8
    let t11 : Ptr ← std.initializer_list_int.begin range2
    let mut begin2 : Ptr := t11
    let t12 : Ptr ← std.initializer_list_int.end_ range2
    let mut end2 : Ptr := t12
    let loop_192 : Ptr ← unnamed.Random.loop_192 outside own bits begin2 end2 -- :192
    begin2 := loop_192
    unnamed.End outside -- :210
    let t35 : Ptr := begin1
    let t36 : Ptr ← forward t35 1 4
    let t37 : Ptr := t36
    begin1 := t37
  return begin1

/-- `(anonymous namespace)::Random`, openssl/numbers.cc:189 -/
def unnamed.Random (outside : Outside) : M Unit := do
  let t1 : Ptr ← outside.openssl.BN_new -- :190
  let mut own : Ptr := t1
  let t2 : Ptr ← alloc size_of_std_initializer_list_int -- :191
  let t3 : Ptr ← alloc 40
  let t4 : Int32 ← negate (1 : Int32)
  store t3 t4
  store (t3 +ₚ 4) (0 : Int32)
  store (t3 +ₚ 8) (1 : Int32)
  store (t3 +ₚ 12) (2 : Int32)
  store (t3 +ₚ 16) (3 : Int32)
  store (t3 +ₚ 20) (8 : Int32)
  store (t3 +ₚ 24) (9 : Int32)
  store (t3 +ₚ 28) (64 : Int32)
  store (t3 +ₚ 32) (65 : Int32)
  store (t3 +ₚ 36) (200 : Int32)
  store t2 t3
  store (t2 +ₚ 8) (10 : UInt64)
  let range1 : Ptr := t2
  let t5 : Ptr ← std.initializer_list_int.begin range1
  let mut begin1 : Ptr := t5
  let t6 : Ptr ← std.initializer_list_int.end_ range1
  let mut end1 : Ptr := t6
  let loop_191 : Ptr ← unnamed.Random.loop_191 outside own begin1 end1 -- :191
  begin1 := loop_191
  let from_212 : Unit ← unnamed.Random.from_212 outside own -- :212
  return from_212

/-- `calls`, openssl/numbers.cc:430 -/
def calls_2 (outside : Outside) : M Unit := do
  let mut i : Int32 := (0 : Int32) -- :431
  let loop_431 : Int32 ← calls_2.loop_431 i -- :431
  i := loop_431
  unnamed.Bytes outside -- :432
  unnamed.Arithmetic outside -- :433
  unnamed.Random outside -- :434
  unnamed.Primes outside -- :435
  unnamed.Parameters outside -- :436

/-- `a call through a pointer`, made here -/
def called.byPointer_Int32_Int32_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Int32) (a1 : Int32) (a2 : Ptr) : M Int32 := do
  if f == Ptr.code 0 then
    return (← unnamed.Count outside a0 a1 a2)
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
def called.byPointer_Ptr_UInt64_Ptr_Int32 (outside : Outside) (f : Ptr) (a0 : Ptr) (a1 : UInt64) (a2 : Ptr) : M Int32 := do
  if f == Ptr.code 1 then
    return (← unnamed.Error outside a0 a1 a2)
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_UInt64_Ptr_Int32 f a0 a1 a2)

/-- `a call through a pointer`, made here -/
def called.byPointer_Ptr_Unit (outside : Outside) (f : Ptr) (a0 : Ptr) : M Unit := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer_Ptr_Unit f a0)

/-- `a call through a pointer`, made here -/
def called.byPointer__Unit (outside : Outside) (f : Ptr) : M Unit := do
  if f == Ptr.null then
    undefined "a call of null"
  return (← outside.given.byPointer__Unit f)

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
    BIO_new_mem_buf := openssl.BIO_new_mem_buf
    BIO_s_mem := openssl.BIO_s_mem
    BN_CTX_free := openssl.BN_CTX_free
    BN_CTX_new := openssl.BN_CTX_new
    BN_GENCB_free := openssl.BN_GENCB_free
    BN_GENCB_get_arg := openssl.BN_GENCB_get_arg
    BN_GENCB_new := openssl.BN_GENCB_new
    BN_GENCB_set := openssl.BN_GENCB_set
    BN_add_word := openssl.BN_add_word
    BN_bin2bn := openssl.BN_bin2bn
    BN_bn2binpad := openssl.BN_bn2binpad
    BN_bn2hex := openssl.BN_bn2hex
    BN_check_prime := openssl.BN_check_prime
    BN_clear_free := openssl.BN_clear_free
    BN_cmp := openssl.BN_cmp
    BN_copy := openssl.BN_copy
    BN_div := openssl.BN_div
    BN_dup := openssl.BN_dup
    BN_free := openssl.BN_free
    BN_generate_prime_ex := openssl.BN_generate_prime_ex
    BN_get_rfc2409_prime_1024 := openssl.BN_get_rfc2409_prime_1024
    BN_get_rfc2409_prime_768 := openssl.BN_get_rfc2409_prime_768
    BN_get_rfc3526_prime_1536 := openssl.BN_get_rfc3526_prime_1536
    BN_get_rfc3526_prime_2048 := openssl.BN_get_rfc3526_prime_2048
    BN_get_rfc3526_prime_3072 := openssl.BN_get_rfc3526_prime_3072
    BN_get_rfc3526_prime_4096 := openssl.BN_get_rfc3526_prime_4096
    BN_get_rfc3526_prime_6144 := openssl.BN_get_rfc3526_prime_6144
    BN_get_rfc3526_prime_8192 := openssl.BN_get_rfc3526_prime_8192
    BN_get_word := openssl.BN_get_word
    BN_is_negative := openssl.BN_is_negative
    BN_is_odd := openssl.BN_is_odd
    BN_is_one := openssl.BN_is_one
    BN_is_zero := openssl.BN_is_zero
    BN_lshift := openssl.BN_lshift
    BN_mod_exp := openssl.BN_mod_exp
    BN_mod_exp_mont_consttime := openssl.BN_mod_exp_mont_consttime
    BN_mul := openssl.BN_mul
    BN_native2bn := openssl.BN_native2bn
    BN_new := openssl.BN_new
    BN_num_bits := openssl.BN_num_bits
    BN_print := openssl.BN_print
    BN_priv_rand := openssl.BN_priv_rand
    BN_priv_rand_range := openssl.BN_priv_rand_range
    BN_rshift1 := openssl.BN_rshift1
    BN_secure_new := openssl.BN_secure_new
    BN_set_word := openssl.BN_set_word
    BN_sub := openssl.BN_sub
    BN_sub_word := openssl.BN_sub_word
    BN_ucmp := openssl.BN_ucmp
    BN_value_one := openssl.BN_value_one
    CRYPTO_free := openssl.CRYPTO_free
    ERR_print_errors_cb := openssl.ERR_print_errors_cb
    OSSL_PARAM_BLD_free := openssl.OSSL_PARAM_BLD_free
    OSSL_PARAM_BLD_new := openssl.OSSL_PARAM_BLD_new
    OSSL_PARAM_BLD_push_BN := openssl.OSSL_PARAM_BLD_push_BN
    OSSL_PARAM_BLD_push_octet_string := openssl.OSSL_PARAM_BLD_push_octet_string
    OSSL_PARAM_BLD_push_utf8_string := openssl.OSSL_PARAM_BLD_push_utf8_string
    OSSL_PARAM_BLD_to_param := openssl.OSSL_PARAM_BLD_to_param
    OSSL_PARAM_construct_BN := openssl.OSSL_PARAM_construct_BN
    OSSL_PARAM_free := openssl.OSSL_PARAM_free }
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
  " 0 0 1 0 0 0 0 0 1 00 8 0000000000000000 9 000000000000000000 40 00000000000000000000000000000000000000000000000000000000000000000000000000000000 -1 1 0 0",
  " 0 0 1 0 0 0 0 0 1 00 8 0000000000000000 9 000000000000000000 40 00000000000000000000000000000000000000000000000000000000000000000000000000000000 -1 1 0 0",
  " 0 0 1 0 0 0 0 0 1 00 8 0000000000000000 9 000000000000000000 40 00000000000000000000000000000000000000000000000000000000000000000000000000000000 -1 1 0 0",
  " 0 0 1 0 0 0 0 0 1 00 8 0000000000000000 9 000000000000000000 40 00000000000000000000000000000000000000000000000000000000000000000000000000000000 -1 1 0 0",
  " 07 3 0 0 1 0 7 -1 1 07 8 0000000000000007 9 000000000000000007 40 00000000000000000000000000000000000000000000000000000000000000000000000000000007 -1 1 07 0",
  " 0 0 1 0 0 0 0 0 1 00 8 0000000000000000 9 000000000000000000 40 00000000000000000000000000000000000000000000000000000000000000000000000000000000 -1 1 0 0",
  " 07 3 0 0 1 0 7 -1 1 07 8 0000000000000007 9 000000000000000007 40 00000000000000000000000000000000000000000000000000000000000000000000000000000007 -1 1 0700 0",
  " 070E 11 0 0 0 0 1806 -1 -1 8 000000000000070e 9 00000000000000070e 40 0000000000000000000000000000000000000000000000000000000000000000000000000000070e -1 1 0E07 0",
  " 0 0 1 0 0 0 0 0 1 00 8 0000000000000000 9 000000000000000000 40 00000000000000000000000000000000000000000000000000000000000000000000000000000000 -1 1 0 0",
  " 070E151C232A 43 0 0 0 0 7757065102122 -1 -1 8 0000070e151c232a 9 000000070e151c232a 40 00000000000000000000000000000000000000000000000000000000000000000000070e151c232a -1 1 2A231C150E0700 0",
  " 070E151C232A31 51 0 0 1 0 1985808666143281 -1 -1 8 00070e151c232a31 9 0000070e151c232a31 40 000000000000000000000000000000000000000000000000000000000000000000070e151c232a31 -1 1 312A231C150E07 0",
  " 0 0 1 0 0 0 0 0 1 00 8 0000000000000000 9 000000000000000000 40 00000000000000000000000000000000000000000000000000000000000000000000000000000000 -1 1 0 0",
  " 070E151C232A31 51 0 0 1 0 1985808666143281 -1 -1 8 00070e151c232a31 9 0000070e151c232a31 40 000000000000000000000000000000000000000000000000000000000000000000070e151c232a31 -1 1 312A231C150E0700 0",
  " 070E151C232A3138 59 0 0 0 0 508367018532679992 -1 -1 8 070e151c232a3138 9 00070e151c232a3138 40 0000000000000000000000000000000000000000000000000000000000000000070e151c232a3138 -1 1 38312A231C150E07 0",
  " 0 0 1 0 0 0 0 0 1 00 8 0000000000000000 9 000000000000000000 40 00000000000000000000000000000000000000000000000000000000000000000000000000000000 -1 1 0 0",
  " 070E151C232A3138 59 0 0 0 0 508367018532679992 -1 -1 8 070e151c232a3138 9 00070e151c232a3138 40 0000000000000000000000000000000000000000000000000000000000000000070e151c232a3138 -1 1 38312A231C150E0700 0",
  " 070E151C232A31383F 67 0 0 1 0 18446744073709551615 -1 -1 -1 9 070e151c232a31383f 40 00000000000000000000000000000000000000000000000000000000000000070e151c232a31383f -1 1 3F38312A231C150E07 0",
  " 0 0 1 0 0 0 0 0 1 00 8 0000000000000000 9 000000000000000000 40 00000000000000000000000000000000000000000000000000000000000000000000000000000000 -1 1 0 0",
  " 070E151C232A31383F464D545B6269 115 0 0 1 0 18446744073709551615 -1 -1 -1 -1 40 00000000000000000000000000000000000000000000000000070e151c232a31383f464d545b6269 -1 1 69625B544D463F38312A231C150E0700 0",
  " 070E151C232A31383F464D545B626970 123 0 0 0 0 18446744073709551615 -1 -1 -1 -1 40 000000000000000000000000000000000000000000000000070e151c232a31383f464d545b626970 -1 1 7069625B544D463F38312A231C150E07 0",
  " 0 0 1 0 0 0 0 0 1 00 8 0000000000000000 9 000000000000000000 40 00000000000000000000000000000000000000000000000000000000000000000000000000000000 -1 1 0 0",
  " 070E151C232A31383F464D545B626970777E858C939AA1A8AFB6BDC4CBD2D9E0 251 0 0 0 0 18446744073709551615 -1 -1 -1 -1 40 0000000000000000070e151c232a31383f464d545b626970777e858c939aa1a8afb6bdc4cbd2d9e0 -1 1 E0D9D2CBC4BDB6AFA8A19A938C857E777069625B544D463F38312A231C150E0700 0",
  " 070E151C232A31383F464D545B626970777E858C939AA1A8AFB6BDC4CBD2D9E0E7 259 0 0 1 0 18446744073709551615 -1 -1 -1 -1 40 00000000000000070e151c232a31383f464d545b626970777e858c939aa1a8afb6bdc4cbd2d9e0e7 -1 1 E7E0D9D2CBC4BDB6AFA8A19A938C857E777069625B544D463F38312A231C150E07 0",
  " 0 0 1 0 0 0 0 0 1 00 8 0000000000000000 9 000000000000000000 40 00000000000000000000000000000000000000000000000000000000000000000000000000000000 -1 1 0 0",
  " 1 1 01 1 0 1 1 0 1 -8C939AA1A8AFB6BDC4 72 0 0 0 1 18446744073709551615 1 0 0 1 0 0 0 0 -1 1 0 0 1 0 0 0 0 1 05 3 0 0 1 0 5 -8C939AA1A8AFB6BDC4 72 0 0 0 1 18446744073709551615 1 0 0 1 0 0 1 0 -1 1 0 0 1 0 0 1 0 1 05 3 0 0 1 0 5",
  " 1 0 0 (1000007E)",
  " 1 7 0 (1000007E)",
  " 1 70E151C23 0 (1000007E)",
  " 1 70E151C232A31383F464D545B626970777E858C93 0 (1000007E)",
  " 1 0 0 (1000007E)",
  " 1 -7 0 (1000007E)",
  " 1 -70E151C23 0 (1000007E)",
  " 1 -70E151C232A31383F464D545B626970777E858C93 0 (1000007E)",
  " 1 1",
  " 0 0 1 0 0 0 0 1 0 1 0 1 0 1 0 1 0 0 1 0 0 1 0 0 0 0 1 0 1 1 0 1 1 0 0 1 0 0 0 0 1 1 01 1 1 -01 1 0 0 1 1 1 1 1 FF 1 1 -FF 8 0 0 1 1 255 1 1 FFFFFFFFFFFFFFFF 1 1 -FFFFFFFFFFFFFFFF 64 0 0 1 1 18446744073709551615 (01800077)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -6C 7 0 0 0 1 108 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -1 1 -CAD1D8DFE6EDF4FB 64 0 0 1 1 14614700721957631227 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -2 1 -282F363D444B525960 70 0 0 0 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -3 1 -868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -6 1 -E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -01 1 0 0 1 1 1 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -1 1 -FFFFFFFFFFFFFFFF 64 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " 6C 7 0 0 0 0 108 1 6C 1 D8 1 360000000000000000 1 6C0000000000000000 1 01B000000000000000000000000000000000 0 1 36 6 0 0 0 0 54 1 1B 1 1 6C 1 1 6C 7 0 0 0 0 108 1 1 6D 1 1 6B 7 0 0 1 0 107 1 1 016B 1 1 -93 8 0 0 1 1 147 1 1 01000000000000006B 1 1 -FFFFFFFFFFFFFF93 64 0 0 1 1 18446744073709551507 (01800077)",
  " 1 1 1 6C 7 0 0 0 0 108 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 2D90 14 0 0 0 0 11664 1 01 1 0 1 1 0 1 0 0 1 0 0 0 0 1 0 1 01",
  " -1 -1 1 -CAD1D8DFE6EDF48F 64 0 0 1 1 14614700721957631119 1 5590877E756C6359E4 71 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 6C 7 0 0 0 0 108 1 6C 1 0",
  " -1 -1 1 -282F363D444B5258F4 70 0 0 0 1 18446744073709551615 1 10F3EAE1D8CFC6BDB480 77 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 6C 7 0 0 0 0 108 1 6C 1 0",
  " -1 -2 1 -868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD039F 160 0 0 1 1 18446744073709551615 1 38C3BAB1A89F968D847B726960574E453C32BDB4A4 166 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 6C 7 0 0 0 0 108 1 6C 1 0",
  " -1 -5 1 -E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF691 328 0 0 1 1 18446744073709551615 1 60938A810C6F665D544B423930271E150C02F9F0E7DED5CCC3BAB1A89F968D847B726960574E453C32BC 335 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 6C 7 0 0 0 0 108 1 6C 1 0",
  " 1 1 1 6C 7 0 0 0 0 108 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 6C 7 0 0 0 0 108 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 6C 7 0 0 0 0 108 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 6C 7 0 0 0 0 108 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 6C 7 0 0 0 0 108 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 6B 7 0 0 1 0 107 1 6C 7 0 0 0 0 108 1 6C 7 0 0 0 0 108 0 0 1 0 0 0 0 1 0 1 6C",
  " -1 -1 1 -FFFFFFFFFFFFFF93 64 0 0 1 1 18446744073709551507 1 6BFFFFFFFFFFFFFF94 71 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 6C 7 0 0 0 0 108 1 6C 1 0",
  " CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 CAD1D8DFE6EDF4FB 1 0195A3B1BFCDDBE9F6 1 6568EC6FF376FA7D8000000000000000 1 CAD1D8DFE6EDF4FB0000000000000000 1 032B47637F9BB7D3EC00000000000000000000000000000000 0 1 6568EC6FF376FA7D 63 0 0 1 0 7307350360978815613 1 32B47637F9BB7D3E 1 1 CAD1D8DFE6EDF4FB 1 1 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 1 CAD1D8DFE6EDF4FC 1 1 CAD1D8DFE6EDF4FA 64 0 0 0 0 14614700721957631226 1 1 CAD1D8DFE6EDF5FA 1 1 CAD1D8DFE6EDF3FC 64 0 0 0 0 14614700721957630972 1 1 01CAD1D8DFE6EDF4FA 1 1 -352E272019120B04 62 0 0 0 1 3832043351751920388 (01800077)",
  " 1 1 1 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 CAD1D8DFE6EDF48F 64 0 0 1 0 14614700721957631119 1 5590877E756C6359E4 71 0 0 0 0 18446744073709551615 1 01E0C20212BB179A 57 0 0 0 0 135321302981089178 03 2 0 0 1 0 3 1 03 1 01E0C20212BB179A",
  " 0 0 1 0 0 1 0 0 0 0 1 A0AFD6452DC130ABCE1ECEAC872D6E19 128 0 0 1 0 18446744073709551615 1 01 1 0 1 1 0 1 0 0 1 0 0 0 0 1 0 1 01",
  " -1 -1 1 -276464646464646465 70 0 0 1 1 18446744073709551615 1 1FD631629B0BE65B73DFFDBBE954CD2120 133 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 CAD1D8DFE6EDF4FB 1 0",
  " -1 -2 1 -868D949BA2A9B0B7BEC5CCD310101010100F0F10 160 0 0 0 1 18446744073709551615 1 6A9A02D64581BC256825E3A15F1CDA98561305F1C85DE223F21C72C9 223 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 CAD1D8DFE6EDF4FB 1 0",
  " -1 -5 1 -E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC50202020202020202 328 0 0 0 1 18446744073709551615 1 B55DD4492525B90F752BE29A5310CE8C4A07C58340FEBC7A37F5B3712EECAA6825E3A15F1CDA98561302BDC9F610E94E0F 392 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 CAD1D8DFE6EDF4FB 1 0",
  " 1 1 1 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 CAD1D8DFE6EDF4FA 64 0 0 0 0 14614700721957631226 1 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 0 0 1 0 0 0 0 1 0 1 CAD1D8DFE6EDF4FB",
  " -1 -1 1 -352E272019120B04 62 0 0 0 1 3832043351751920388 1 CAD1D8DFE6EDF4FA352E272019120B05 128 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 CAD1D8DFE6EDF4FB 1 0",
  " 282F363D444B525960 70 0 0 0 0 18446744073709551615 1 282F363D444B525960 1 505E6C7A8896A4B2C0 1 14179B1EA225A92CB00000000000000000 1 282F363D444B5259600000000000000000 1 A0BCD8F5112D49658000000000000000000000000000000000 0 1 14179B1EA225A92CB0 69 0 0 0 0 18446744073709551615 1 0A0BCD8F5112D49658 1 1 282F363D444B525960 1 1 282F363D444B525960 70 0 0 0 0 18446744073709551615 1 1 282F363D444B525961 1 1 282F363D444B52595F 70 0 0 1 0 18446744073709551615 1 1 282F363D444B525A5F 1 1 282F363D444B525861 70 0 0 1 0 18446744073709551615 1 1 292F363D444B52595F 1 1 272F363D444B525961 70 0 0 1 0 18446744073709551615 (01800077)",
  " 1 2 1 282F363D444B525960 70 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 282F363D444B5258F4 70 0 0 0 0 18446744073709551615 1 10F3EAE1D8CFC6BDB480 77 0 0 0 0 18446744073709551615 1 5F40809139961888 63 0 0 0 0 6863627193337387144 0 0 1 0 0 0 0 1 0 1 5F40809139961888",
  " 1 1 1 276464646464646465 70 0 0 1 0 18446744073709551615 1 1FD631629B0BE65B73DFFDBBE954CD2120 133 0 0 0 0 18446744073709551615 1 32 6 0 0 0 0 50 9239E18930D8805A 64 0 0 0 0 10536700782556250202 1 9239E18930D8805A 1 32",
  " 0 0 1 0 0 1 0 0 0 0 1 064EC9A81B5484DD8FAC4D0095DBA0B3E400 139 0 0 0 0 18446744073709551615 1 01 1 0 1 1 0 1 0 0 1 0 0 0 0 1 0 1 01",
  " -1 -1 1 -868D949BA2A9B0B7BEC5CCABABABABABABAAAAAB 160 0 0 1 1 18446744073709551615 1 151EEFB8AAF7D065E95622EFBC895622EFBC60FE924D69B60119CF5720 229 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 282F363D444B525960 70 0 0 0 0 18446744073709551615 1 282F363D444B525960 1 0",
  " -1 -4 1 -E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BE9D9D9D9D9D9D9D9D9D 328 0 0 1 1 18446744073709551615 1 23EF15C9126BE5B0FEA46A2FF622EFBC895622EFBC895622EFBC895622EFBC895622EFBC895622EFBC605C1B6D2002E493E0 398 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 282F363D444B525960 70 0 0 0 0 18446744073709551615 1 282F363D444B525960 1 0",
  " 1 2 1 282F363D444B525960 70 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 2 1 282F363D444B525960 70 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 2 1 282F363D444B525960 70 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 2 1 282F363D444B525960 70 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 2 1 282F363D444B525960 70 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 282F363D444B52595F 70 0 0 1 0 18446744073709551615 1 282F363D444B525960 70 0 0 0 0 18446744073709551615 1 282F363D444B525960 70 0 0 0 0 18446744073709551615 0 0 1 0 0 0 0 1 0 1 282F363D444B525960",
  " 1 1 1 272F363D444B525961 70 0 0 1 0 18446744073709551615 1 282F363D444B525937D0C9C2BBB4ADA6A0 134 0 0 0 0 18446744073709551615 1 28 6 0 0 0 0 40 2F363D444B525988 62 0 0 0 0 3401973932055746952 1 2F363D444B525988 1 28",
  " 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 0 18446744073709551615 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 1 010D1B29374553616F7D8B99A7B5C3D1DFEDFA0816 1 4346CA4DD154D85BDF62E669ED70F477FB7E82058000000000000000 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B0000000000000000 1 021A36526E8AA6C2DEFB17334F6B87A3BFDBF4102C00000000000000000000000000000000 0 1 4346CA4DD154D85BDF62E669ED70F477FB7E8205 159 0 0 1 0 18446744073709551615 1 21A36526E8AA6C2DEFB17334F6B87A3BFDBF4102 1 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 1 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 0 18446744073709551615 1 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040C 1 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040A 160 0 0 0 0 18446744073709551615 1 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD050A 1 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD030C 160 0 0 0 0 18446744073709551615 1 1 868D949BA2A9B0B7BEC5CCD4DAE1E8EFF6FD040A 1 1 868D949BA2A9B0B7BEC5CCD2DAE1E8EFF6FD040C 160 0 0 0 0 18446744073709551615 (01800077)",
  " 1 3 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 2 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD039F 160 0 0 1 0 18446744073709551615 1 38C3BAB1A89F968D847B726960574E453C32BDB4A4 166 0 0 0 0 18446744073709551615 1 013EF0C88D5BA5311BD72A315E789C3B1C5C6AB4 153 0 0 0 0 18446744073709551615 1B 5 0 0 1 0 27 1 1B 1 013EF0C88D5BA5311BD72A315E789C3B1C5C6AB4",
  " 1 2 1 868D949BA2A9B0B7BEC5CCD310101010100F0F10 160 0 0 0 0 18446744073709551615 1 6A9A02D64581BC256825E3A15F1CDA98561305F1C85DE223F21C72C9 223 0 0 1 0 18446744073709551615 1 A9D55FB8EB8AAA9DF1D491F9 96 0 0 1 0 18446744073709551615 3A31F8BD66EB90E8 62 0 0 0 0 4193406220417863912 1 3A31F8BD66EB90E8 1 A9D55FB8EB8AAA9DF1D491F9",
  " 1 1 1 868D949BA2A9B0B7BEC5CCABABABABABABAAAAAB 160 0 0 1 0 18446744073709551615 1 151EEFB8AAF7D065E95622EFBC895622EFBC60FE924D69B60119CF5720 229 0 0 0 0 18446744073709551615 1 03592FFAC87F0261F741605B 90 0 0 1 0 18446744073709551615 0FC31653E5FDD33EEB 68 0 0 1 0 18446744073709551615 1 0FC31653E5FDD33EEB 1 03592FFAC87F0261F741605B",
  " 0 0 1 0 0 1 0 0 0 0 1 46B885DFF7FF269F9B4ADF8A7CE7FCECE921BCE9C6B774CD908C906AEADF165F8962BA6021CE5879 319 0 0 1 0 18446744073709551615 1 01 1 0 1 1 0 1 0 0 1 0 0 0 0 1 0 1 01",
  " -1 -3 1 -E4EBF2F901080F161D242B323940474E555C636A70F1F1F1F1F1F1F1F1F1F1F1F1F1F1F1F1F1F2F2F2 328 0 0 0 1 18446744073709551615 1 78521C06BE78E83DAA5F8E681DE0E25365484A79F7F7F6F6070D13191F252B31373D43494F555B6166E43EC84FA392EC7F198AA12BF9D99A09F83490DF 487 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 0 18446744073709551615 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 1 0",
  " 1 3 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 3 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 3 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 3 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 3 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 2 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040A 160 0 0 0 0 18446744073709551615 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 0 18446744073709551615 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 0 18446744073709551615 0 0 1 0 0 0 0 1 0 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B",
  " 1 2 1 868D949BA2A9B0B7BEC5CCD2DAE1E8EFF6FD040C 160 0 0 0 0 18446744073709551615 1 868D949BA2A9B0B7383838383838383838373737251E17100902FBF5 224 0 0 1 0 18446744073709551615 1 868D949BA2A9B0B84553616F 96 0 0 1 0 18446744073709551615 7D8B99A83C50657A 63 0 0 0 0 9046493224349230458 1 7D8B99A83C50657A 1 868D949BA2A9B0B84553616F",
  " E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 0 18446744073709551615 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 1 01C9D7E5F202101E2C3A48566472808E9CAAB8C6D4E2F0FF0D1B29374553616F7D8B99A7B5C3D1DFEDFA 1 7275F97C8084078B0E9215991CA023A72AAE31B538BC3FC346CA4DD154D85BDF62E669ED70F477FB7E8000000000000000 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD0000000000000000 1 0393AFCBE404203C587490ACC8E5011D3955718DA9C5E1FE1A36526E8AA6C2DEFB17334F6B87A3BFDBF400000000000000000000000000000000 0 1 7275F97C8084078B0E9215991CA023A72AAE31B538BC3FC346CA4DD154D85BDF62E669ED70F477FB7E 327 0 0 0 0 18446744073709551615 1 393AFCBE404203C587490ACC8E5011D3955718DA9C5E1FE1A36526E8AA6C2DEFB17334F6B87A3BFDBF 1 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 1 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 0 18446744073709551615 1 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FE 1 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FC 328 0 0 0 0 18446744073709551615 1 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF7FC 1 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF5FE 328 0 0 0 0 18446744073709551615 1 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC6CCD3DAE1E8EFF6FC 1 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC4CCD3DAE1E8EFF6FE 328 0 0 0 0 18446744073709551615 (01800077)",
  " 1 6 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 5 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF691 328 0 0 1 0 18446744073709551615 1 60938A810C6F665D544B423930271E150C02F9F0E7DED5CCC3BAB1A89F968D847B726960574E453C32BC 335 0 0 0 0 18446744073709551615 1 021EA110871EE3B1FB87722D8087B4CEF29172B2C36BC84ABA33275DF3595708E0A573BD4933EF4249 322 0 0 1 0 18446744073709551615 31 6 0 0 1 0 49 1 31 1 021EA110871EE3B1FB87722D8087B4CEF29172B2C36BC84ABA33275DF3595708E0A573BD4933EF4249",
  " 1 5 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC50202020202020202 328 0 0 0 0 18446744073709551615 1 B55DD4492525B90F752BE29A5310CE8C4A07C58340FEBC7A37F5B3712EECAA6825E3A15F1CDA98561302BDC9F610E94E0F 392 0 0 1 0 18446744073709551615 1 0120F22E3808766D425ACAAE46D96B4CF79AAC6FDC2E16E7AE523F1675036C5BF923 265 0 0 1 0 18446744073709551615 20DB5CC6E9E655AC 62 0 0 0 0 2367588038510794156 1 20DB5CC6E9E655AC 1 0120F22E3808766D425ACAAE46D96B4CF79AAC6FDC2E16E7AE523F1675036C5BF923",
  " 1 4 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BE9D9D9D9D9D9D9D9D9D 328 0 0 1 0 18446744073709551615 1 23EF15C9126BE5B0FEA46A2FF622EFBC895622EFBC895622EFBC895622EFBC895622EFBC895622EFBC605C1B6D2002E493E0 398 0 0 0 0 18446744073709551615 1 05B25FF58A9F2349E9D5EE22A828C85569B3230D7C0A9159E54D28DAD656457CA4 259 0 0 0 0 18446744073709551615 1AE5BF192D6E04357D 69 0 0 1 0 18446744073709551615 1 1AE5BF192D6E04357D 1 05B25FF58A9F2349E9D5EE22A828C85569B3230D7C0A9159E54D28DAD656457CA4",
  " 1 3 1 E4EBF2F901080F161D242B323940474E555C636A70F1F1F1F1F1F1F1F1F1F1F1F1F1F1F1F1F1F2F2F2 328 0 0 0 0 18446744073709551615 1 78521C06BE78E83DAA5F8E681DE0E25365484A79F7F7F6F6070D13191F252B31373D43494F555B6166E43EC84FA392EC7F198AA12BF9D99A09F83490DF 487 0 0 1 0 18446744073709551615 1 01B38B99505D5A6309CE11A1E7C6A742D26F93316A63 169 0 0 1 0 18446744073709551615 39B6F95472AD3FD1BAE5912F5F66134B8A4FD8BC 158 0 0 0 0 18446744073709551615 1 39B6F95472AD3FD1BAE5912F5F66134B8A4FD8BC 1 01B38B99505D5A6309CE11A1E7C6A742D26F93316A63",
  " 0 0 1 0 0 1 0 0 0 0 1 CCB522438599F7D154B625D4F4B64AE3B1E6B348D893AB50B5097F4793947B79C080EC33881B1DC134DC7DB9604536FE6A496A9CAE6EAC35DA68AF7DA1EB2827B8A9C9E7D2584871A2AA5778DD53AAB13609 656 0 0 1 0 18446744073709551615 1 01 1 0 1 1 0 1 0 0 1 0 0 0 0 1 0 1 01",
  " 1 6 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 6 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 6 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 6 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 6 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 5 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FC 328 0 0 0 0 18446744073709551615 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 0 18446744073709551615 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 0 18446744073709551615 0 0 1 0 0 0 0 1 0 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD",
  " 1 5 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC4CCD3DAE1E8EFF6FE 328 0 0 0 0 18446744073709551615 1 E4EBF2F901080F15383838393838383838383838383838383838383838383838383838383838383837332C251E17100903 392 0 0 1 0 18446744073709551615 1 E4EBF2F901080F1702101E2B3A485665576C8195ABC0D5EBE5011D3855718DAAAA 264 0 0 0 0 18446744073709551615 CDF113375A7DA1A7 64 0 0 1 0 14839663375624806823 1 CDF113375A7DA1A7 1 E4EBF2F901080F1702101E2B3A485665576C8195ABC0D5EBE5011D3855718DAAAA",
  " 0 0 1 0 0 0 0 1 0 1 0 1 0 1 0 1 0 0 1 0 0 1 0 0 0 0 1 0 1 1 0 1 1 0 0 1 0 0 0 0 1 1 01 1 1 -01 1 0 0 1 1 1 1 1 FF 1 1 -FF 8 0 0 1 1 255 1 1 FFFFFFFFFFFFFFFF 1 1 -FFFFFFFFFFFFFFFF 64 0 0 1 1 18446744073709551615 (01800077)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -6C 7 0 0 0 1 108 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -1 1 -CAD1D8DFE6EDF4FB 64 0 0 1 1 14614700721957631227 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -2 1 -282F363D444B525960 70 0 0 0 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -3 1 -868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -6 1 -E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -01 1 0 0 1 1 1 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -1 1 -FFFFFFFFFFFFFFFF 64 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " 0 0 1 0 0 0 0 1 0 1 0 1 0 1 0 1 0 0 1 0 0 1 0 0 0 0 1 0 1 1 0 1 1 0 0 1 0 0 0 0 1 1 01 1 1 -01 1 0 0 1 1 1 1 1 FF 1 1 -FF 8 0 0 1 1 255 1 1 FFFFFFFFFFFFFFFF 1 1 -FFFFFFFFFFFFFFFF 64 0 0 1 1 18446744073709551615 (01800077)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -6C 7 0 0 0 1 108 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -1 1 -CAD1D8DFE6EDF4FB 64 0 0 1 1 14614700721957631227 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -2 1 -282F363D444B525960 70 0 0 0 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -3 1 -868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -6 1 -E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -01 1 0 0 1 1 1 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -1 1 -FFFFFFFFFFFFFFFF 64 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " 0 0 1 0 0 0 0 1 0 1 0 1 0 1 0 1 0 0 1 0 0 1 0 0 0 0 1 0 1 1 0 1 1 0 0 1 0 0 0 0 1 1 01 1 1 -01 1 0 0 1 1 1 1 1 FF 1 1 -FF 8 0 0 1 1 255 1 1 FFFFFFFFFFFFFFFF 1 1 -FFFFFFFFFFFFFFFF 64 0 0 1 1 18446744073709551615 (01800077)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -6C 7 0 0 0 1 108 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -1 1 -CAD1D8DFE6EDF4FB 64 0 0 1 1 14614700721957631227 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -2 1 -282F363D444B525960 70 0 0 0 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -3 1 -868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -6 1 -E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -01 1 0 0 1 1 1 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -1 1 -FFFFFFFFFFFFFFFF 64 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " 0 0 1 0 0 0 0 1 0 1 0 1 0 1 0 1 0 0 1 0 0 1 0 0 0 0 1 0 1 1 0 1 1 0 0 1 0 0 0 0 1 1 01 1 1 -01 1 0 0 1 1 1 1 1 FF 1 1 -FF 8 0 0 1 1 255 1 1 FFFFFFFFFFFFFFFF 1 1 -FFFFFFFFFFFFFFFF 64 0 0 1 1 18446744073709551615 (01800077)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -6C 7 0 0 0 1 108 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -1 1 -CAD1D8DFE6EDF4FB 64 0 0 1 1 14614700721957631227 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -2 1 -282F363D444B525960 70 0 0 0 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -3 1 -868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -6 1 -E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -01 1 0 0 1 1 1 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -1 1 -FFFFFFFFFFFFFFFF 64 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " 0 0 1 0 0 0 0 1 0 1 0 1 0 1 0 1 0 0 1 0 0 1 0 0 0 0 1 0 1 1 0 1 1 0 0 1 0 0 0 0 1 1 01 1 1 -01 1 0 0 1 1 1 1 1 FF 1 1 -FF 8 0 0 1 1 255 1 1 FFFFFFFFFFFFFFFF 1 1 -FFFFFFFFFFFFFFFF 64 0 0 1 1 18446744073709551615 (01800077)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -6C 7 0 0 0 1 108 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -1 1 -CAD1D8DFE6EDF4FB 64 0 0 1 1 14614700721957631227 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -2 1 -282F363D444B525960 70 0 0 0 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -3 1 -868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -6 1 -E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -01 1 0 0 1 1 1 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " -1 -1 1 -FFFFFFFFFFFFFFFF 64 0 0 1 1 18446744073709551615 1 0 0 1 0 0 0 0 1 0 0 1 0 0 0 0 0 0 1 0 0 0 0 1 0 1 0",
  " 01 1 0 1 1 0 1 1 01 1 02 1 8000000000000000 1 010000000000000000 1 0400000000000000000000000000000000 0 1 0 0 1 0 0 0 0 1 0 1 1 01 1 1 01 1 0 1 1 0 1 1 1 02 1 1 0 0 1 0 0 0 0 1 1 0100 1 1 -FE 8 0 0 0 1 254 1 1 010000000000000000 1 1 -FFFFFFFFFFFFFFFE 64 0 0 0 1 18446744073709551614 (01800077)",
  " 1 1 1 01 1 0 1 1 0 1 1 0 0 1 0 0 0 0 0 (01800067)",
  " -1 -1 1 -6B 7 0 0 1 1 107 1 6C 7 0 0 0 0 108 1 0 0 1 0 0 0 0 01 1 0 1 1 0 1 1 01 1 0",
  " -1 -1 1 -CAD1D8DFE6EDF4FA 64 0 0 0 1 14614700721957631226 1 CAD1D8DFE6EDF4FB 64 0 0 1 0 14614700721957631227 1 0 0 1 0 0 0 0 01 1 0 1 1 0 1 1 01 1 0",
  " -1 -1 1 -282F363D444B52595F 70 0 0 1 1 18446744073709551615 1 282F363D444B525960 70 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 01 1 0 1 1 0 1 1 01 1 0",
  " -1 -2 1 -868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040A 160 0 0 0 1 18446744073709551615 1 868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD040B 160 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 01 1 0 1 1 0 1 1 01 1 0",
  " -1 -5 1 -E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FC 328 0 0 0 1 18446744073709551615 1 E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC5CCD3DAE1E8EFF6FD 328 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 01 1 0 1 1 0 1 1 01 1 0",
  " 1 1 1 01 1 0 1 1 0 1 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 01 1 0 1 1 0 1 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 01 1 0 1 1 0 1 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 01 1 0 1 1 0 1 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 01 1 0 1 1 0 1 1 0 0 1 0 0 0 0 0 (01800067)",
  " 0 0 1 0 0 1 0 0 0 0 1 01 1 0 1 1 0 1 1 01 1 0 1 1 0 1 0 0 1 0 0 0 0 1 0 1 01",
  " -1 -1 1 -FFFFFFFFFFFFFFFE 64 0 0 0 1 18446744073709551614 1 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 01 1 0 1 1 0 1 1 01 1 0",
  " FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 FFFFFFFFFFFFFFFF 1 01FFFFFFFFFFFFFFFE 1 7FFFFFFFFFFFFFFF8000000000000000 1 FFFFFFFFFFFFFFFF0000000000000000 1 03FFFFFFFFFFFFFFFC00000000000000000000000000000000 0 1 7FFFFFFFFFFFFFFF 63 0 0 1 0 9223372036854775807 1 3FFFFFFFFFFFFFFF 1 1 FFFFFFFFFFFFFFFF 1 1 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 1 010000000000000000 1 1 FFFFFFFFFFFFFFFE 64 0 0 0 0 18446744073709551614 1 1 0100000000000000FE 1 1 FFFFFFFFFFFFFF00 64 0 0 0 0 18446744073709551360 1 1 01FFFFFFFFFFFFFFFE 1 1 0 0 1 0 0 0 0 (01800077)",
  " 1 1 1 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 FFFFFFFFFFFFFF93 64 0 0 1 0 18446744073709551507 1 6BFFFFFFFFFFFFFF94 71 0 0 0 0 18446744073709551615 1 025ED097B425ED09 58 0 0 1 0 170803185867681033 33 6 0 0 1 0 51 1 33 1 025ED097B425ED09",
  " 1 1 1 352E272019120B04 62 0 0 0 0 3832043351751920388 1 CAD1D8DFE6EDF4FA352E272019120B05 128 0 0 1 0 18446744073709551615 1 01 1 0 1 1 0 1 352E272019120B04 62 0 0 0 0 3832043351751920388 1 352E272019120B04 1 01",
  " -1 -1 1 -272F363D444B525961 70 0 0 1 1 18446744073709551615 1 282F363D444B525937D0C9C2BBB4ADA6A0 134 0 0 0 0 18446744073709551615 1 0 0 1 0 0 0 0 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 FFFFFFFFFFFFFFFF 1 0",
  " -1 -2 1 -868D949BA2A9B0B7BEC5CCD2DAE1E8EFF6FD040C 160 0 0 0 1 18446744073709551615 1 868D949BA2A9B0B7383838383838383838373737251E17100902FBF5 224 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 FFFFFFFFFFFFFFFF 1 0",
  " -1 -5 1 -E4EBF2F901080F161D242B323940474E555C636A71787F868D949BA2A9B0B7BEC4CCD3DAE1E8EFF6FE 328 0 0 0 1 18446744073709551615 1 E4EBF2F901080F15383838393838383838383838383838383838383838383838383838383838383837332C251E17100903 392 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 FFFFFFFFFFFFFFFF 1 0",
  " 1 1 1 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 0 0 1 0 0 0 0 0 (01800067)",
  " 1 1 1 FFFFFFFFFFFFFFFE 64 0 0 0 0 18446744073709551614 1 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 1 FFFFFFFFFFFFFFFF 64 0 0 1 0 18446744073709551615 0 0 1 0 0 0 0 1 0 1 FFFFFFFFFFFFFFFF",
  " 0 0 1 0 0 1 0 0 0 0 1 FFFFFFFFFFFFFFFE0000000000000001 128 0 0 1 0 18446744073709551615 1 01 1 0 1 1 0 1 0 0 1 0 0 0 0 1 0 1 01",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 6E457461C8C73556 1 6E457461C8C73556 1 262FBD61465F7062A0 0 1 232964D2D83CF09E0F450A20C1767960C186B264 1 232964D2D83CF09E0F450A20C1767960C186B264 1 959FA2C1405F4A3ED7383BD6CF08A8C5E1225046D7B89A3AC052952111E287D5963F81FA6834B3F78E 1 959FA2C1405F4A3ED7383BD6CF08A8C5E1225046D7B89A3AC052952111E287D5963F81FA6834B3F78E 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 4E644B48EEE6E3C0 1 4E644B48EEE6E3C0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0C0F4C262B2CB934 1 0C0F4C262B2CB934 1 1A51C48878CF50C1E0 0 1 5DE40524BE2CB668C51EC6262D0F0F974CD73AA8 1 5DE40524BE2CB668C51EC6262D0F0F974CD73AA8 1 85628CC026BD1A5C698B746C37FFC20A37448997A3EBD8F4488A00395F3BB5AE6B5C075A7991487B60 1 85628CC026BD1A5C698B746C37FFC20A37448997A3EBD8F4488A00395F3BB5AE6B5C075A7991487B60 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 C488F7DD92C12920 1 C488F7DD92C12920 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 4B11735580B8BF45 1 4B11735580B8BF45 1 0A660B029F046C8820 0 1 014ABD4081F1C2AB1A534D34918D7B364E163B51 1 014ABD4081F1C2AB1A534D34918D7B364E163B51 1 5978BFB4497EB7762E3B53090984DEE0E32067752172793166ABF5606DF9CC83EA0FD442D065046B60 1 5978BFB4497EB7762E3B53090984DEE0E32067752172793166ABF5606DF9CC83EA0FD442D065046B60 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 FCD3FD84DC74B377 1 FCD3FD84DC74B377 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 1B 0 1 0 1 0 1 02F5AA45916BBA6003 0 1 28F829A6079EBE9F9FABA1BFF3ADF02404D16E27 1 28F829A6079EBE9F9FABA1BFF3ADF02404D16E27 1 BBE5FF1A89F523C4A19AD81B726477294A5BC115097EF84FB3581DFB5BB6DAA9B84DBABA0C741A35E3 1 BBE5FF1A89F523C4A19AD81B726477294A5BC115097EF84FB3581DFB5BB6DAA9B84DBABA0C741A35E3 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 46E8AE5E61DD5235 1 46E8AE5E61DD5235 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 1B 0 1 0 1 0 1 121ECBB6DD42CF16E3 0 1 44E39EF6D4574423A446C2758658B8FB4760DAB7 1 44E39EF6D4574423A446C2758658B8FB4760DAB7 1 13BB1A330F9A1A7063F0F7ECABA27D8ED275760D095F95286EA47F086E233E960FD3DAE094B02E3C25 1 13BB1A330F9A1A7063F0F7ECABA27D8ED275760D095F95286EA47F086E233E960FD3DAE094B02E3C25 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 BB35AA602419E3E5 1 BB35AA602419E3E5 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 1B 0 1 0 1 0 1 10E781C90B3914A993 0 1 638345BE3BBE6BD17E3B74680A10318FA8F465B4 1 638345BE3BBE6BD17E3B74680A10318FA8F465B4 1 385A6DFBA4A0F341A86903C13368FC4E4981088E5B6D27D7D60ABC7F885545DB2595FC529CF433EAEA 1 385A6DFBA4A0F341A86903C13368FC4E4981088E5B6D27D7D60ABC7F885545DB2595FC529CF433EAEA 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 39661A2A9AFBFEC5 1 39661A2A9AFBFEC5 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 A98AEC1B9C6527A3 1 A98AEC1B9C6527A3 1 0 0 1 78934EE535A148C79FDC96F1A1DDBAD1BCD55903 1 78934EE535A148C79FDC96F1A1DDBAD1BCD55903 1 2347941C8348681A045F6CD376A24CB9162BB405CAD39F88E223AA69D033DAECEDC019320D7A827DC4 1 2347941C8348681A045F6CD376A24CB9162BB405CAD39F88E223AA69D033DAECEDC019320D7A827DC4 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 41FD6E3E04B1DC1B 1 41FD6E3E04B1DC1B (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 CA65E6F188B3EEDD 1 CA65E6F188B3EEDD 1 0 0 1 1ACEDEDF41337EDF942A330D088A9CF27CE044B9 1 1ACEDEDF41337EDF942A330D088A9CF27CE044B9 1 466D55A7E8A681C57D1EEE74A66EDDBF86B1499867AAA4B9A9B82516E02427C024CCE453E42D031A10 1 466D55A7E8A681C57D1EEE74A66EDDBF86B1499867AAA4B9A9B82516E02427C024CCE453E42D031A10 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 64A8D25063056E92 1 64A8D25063056E92 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 1A4B971B5AE05E33 1 1A4B971B5AE05E33 1 0 0 1 5B8DB939671E565935C8B4621A8C679D8E8CD270 1 5B8DB939671E565935C8B4621A8C679D8E8CD270 1 95D0D78B0F4AFFDDEA828DC54422F50DBB3994AEFDAD957D3C87DB92447EFC44A54E0F6483D63E835C 1 95D0D78B0F4AFFDDEA828DC54422F50DBB3994AEFDAD957D3C87DB92447EFC44A54E0F6483D63E835C 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 022F530FD60EB26E 1 022F530FD60EB26E (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 1B 0 1 7D8EBD3740CA2022 1 7D8EBD3740CA2022 1 24B6AE03E384B345F3 0 1 0 1 0 1 2DB2C822B1B0197DCE5E28A069D31A71B76D291166C9A0103F971975A5314BFD891D2F847C098A63BF 1 2DB2C822B1B0197DCE5E28A069D31A71B76D291166C9A0103F971975A5314BFD891D2F847C098A63BF 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 3E73D4C9AB2739EB 1 3E73D4C9AB2739EB (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 1B 0 1 A42FFFE69911FB9E 1 A42FFFE69911FB9E 1 15D05C08F0D5CEA7F3 0 1 0 1 0 1 11F43D45B970B7FF2E6E248B757C583E34A13AA8DEA6B6B75A29628874DB966216ED9534E6AE63147A 1 11F43D45B970B7FF2E6E248B757C583E34A13AA8DEA6B6B75A29628874DB966216ED9534E6AE63147A 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 F6EE389055E2E17F 1 F6EE389055E2E17F (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 1B 0 1 29AB6CCB3752241E 1 29AB6CCB3752241E 1 2236310659ADFB05E3 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 F60D346011566DDA 1 F60D346011566DDA (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 25 0 1 08E6FF00AAAEFAC0 1 08E6FF00AAAEFAC0 1 026FD1A999ADCB1F45 0 1 5BCA0B93FE5AE3C73E4E58132DF2E08F71A880E9 1 5BCA0B93FE5AE3C73E4E58132DF2E08F71A880E9 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 74600A21784644C7 1 74600A21784644C7 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 01 0 1 BCA0ED78FF09A6ED 1 BCA0ED78FF09A6ED 1 0421A3D576626218A5 0 1 0ABAFA1DC6F37C069BBA6075FC1BACC09028565F 1 0ABAFA1DC6F37C069BBA6075FC1BACC09028565F 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 873D6D863253C8C3 1 873D6D863253C8C3 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 49 0 1 2B05CB9F27CACD45 1 2B05CB9F27CACD45 1 12B308D05BFE88A255 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 B7C238B75280D995 1 B7C238B75280D995 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 0 0 1 0 1 0 1 0 0 1 0 1 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 1B 0 1 3DC9CBEABE400BFB 1 3DC9CBEABE400BFB 1 1010041829601BD27F 0 1 7CF034587D95C6750A9C65EA89D738A8AFF8F1FD 1 7CF034587D95C6750A9C65EA89D738A8AFF8F1FD 1 66ECB2A46D8BC29AFBCD5A4A5243372D6DA9C625EA47902156329CF8F3FDBAAE7482550F47FF5F9C6D 1 66ECB2A46D8BC29AFBCD5A4A5243372D6DA9C625EA47902156329CF8F3FDBAAE7482550F47FF5F9C6D 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 1B 0 1 4912AC6F9F89C4D9 1 4912AC6F9F89C4D9 1 20F63951B56333D23F 0 1 16BDA3562A6D3AFE548F2DB196E8F79804B96F5E 1 16BDA3562A6D3AFE548F2DB196E8F79804B96F5E 1 472840BAC58757DAC29B7D9AFCE58E266A3C2766F06A0C4AE4B3085A9A60B8DCB210EED37ABB40A431 1 472840BAC58757DAC29B7D9AFCE58E266A3C2766F06A0C4AE4B3085A9A60B8DCB210EED37ABB40A431 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 01 0 1 01 0 1 01 1 01 1 01 0 1 01 1 01 1 01 1 01 1 01 0 1 01 0 1 01 0 1 01 0 1 01 0 1 0 1 0 1 01 1 01 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 0 0 1 1B 0 1 8237AE79AC77EF67 1 8237AE79AC77EF67 1 1A8FF93BE28A4B7C1F 0 1 25ED1518FF26AA976C4DC4EC7948145912CC888B 1 25ED1518FF26AA976C4DC4EC7948145912CC888B 1 66EDDF0A0F9B215C3606705A8D2B6EA41C0C6F72FF73DA2CD3BB93C49090E42C38105436B8F2E41636 1 66EDDF0A0F9B215C3606705A8D2B6EA41C0C6F72FF73DA2CD3BB93C49090E42C38105436B8F2E41636 0 0 0 0 0 0 0 0 0 0 1 0 1 0 1 0 1 0 (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066) (01800066)",
  " 1 -1 0 -1 1 0 1",
  " 0 0 0 0 0 0 (01800076) (01800076) (01800076) (01800076) (01800076) (01800076)",
  " 1 1 0 0 0 0 0 (01800076) (01800076) (01800076) (01800076) (01800076)",
  " 1 1 1 1 1 1 1 1 1 1 1 1 0 0 (01800076) (01800076)",
  " 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1",
  " 1 0 0 0 0 0 (01800073) (01800073) (01800073) (01800073) (01800073)",
  " 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 1 1 1 1 1 1 1 1 1",
  " 1 1 0 0 (01800073) (018C0102)",
  " 1 0 0 1 0 0 1 1 1 1 1 1 1 0 0 1 1 1 1 0 0 1 0 0 1 1 1 1 1 1 1 1 1 1 0 0 1 0 0 1 0 0 1 0 0 1 1 1 1 1 1 1 1 0",
  " 1 1 0 0 1",
  " 1 1 0 65 -1",
  " 1 1 0 65 -1",
  " 1 0 0 0",
  " 1 FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A63A3620FFFFFFFFFFFFFFFF 768 0 0 1 0 18446744073709551615 0",
  " 1 FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381FFFFFFFFFFFFFFFF 1024 0 0 1 0 18446744073709551615 0",
  " 1 FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA237327FFFFFFFFFFFFFFFF 1536 0 0 1 0 18446744073709551615 0",
  " 1 FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AACAA68FFFFFFFFFFFFFFFF 2048 0 0 1 0 18446744073709551615 0",
  " 1 FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AAAC42DAD33170D04507A33A85521ABDF1CBA64ECFB850458DBEF0A8AEA71575D060C7DB3970F85A6E1E4C7ABF5AE8CDB0933D71E8C94E04A25619DCEE3D2261AD2EE6BF12FFA06D98A0864D87602733EC86A64521F2B18177B200CBBE117577A615D6C770988C0BAD946E208E24FA074E5AB3143DB5BFCE0FD108E4B82D120A93AD2CAFFFFFFFFFFFFFFFF 3072 0 0 1 0 18446744073709551615 0",
  " 1 FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AAAC42DAD33170D04507A33A85521ABDF1CBA64ECFB850458DBEF0A8AEA71575D060C7DB3970F85A6E1E4C7ABF5AE8CDB0933D71E8C94E04A25619DCEE3D2261AD2EE6BF12FFA06D98A0864D87602733EC86A64521F2B18177B200CBBE117577A615D6C770988C0BAD946E208E24FA074E5AB3143DB5BFCE0FD108E4B82D120A92108011A723C12A787E6D788719A10BDBA5B2699C327186AF4E23C1A946834B6150BDA2583E9CA2AD44CE8DBBBC2DB04DE8EF92E8EFC141FBECAA6287C59474E6BC05D99B2964FA090C3A2233BA186515BE7ED1F612970CEE2D7AFB81BDD762170481CD0069127D5B05AA993B4EA988D8FDDC186FFB7DC90A6C08F4DF435C934063199FFFFFFFFFFFFFFFF 4096 0 0 1 0 18446744073709551615 0",
  " 1 FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AAAC42DAD33170D04507A33A85521ABDF1CBA64ECFB850458DBEF0A8AEA71575D060C7DB3970F85A6E1E4C7ABF5AE8CDB0933D71E8C94E04A25619DCEE3D2261AD2EE6BF12FFA06D98A0864D87602733EC86A64521F2B18177B200CBBE117577A615D6C770988C0BAD946E208E24FA074E5AB3143DB5BFCE0FD108E4B82D120A92108011A723C12A787E6D788719A10BDBA5B2699C327186AF4E23C1A946834B6150BDA2583E9CA2AD44CE8DBBBC2DB04DE8EF92E8EFC141FBECAA6287C59474E6BC05D99B2964FA090C3A2233BA186515BE7ED1F612970CEE2D7AFB81BDD762170481CD0069127D5B05AA993B4EA988D8FDDC186FFB7DC90A6C08F4DF435C93402849236C3FAB4D27C7026C1D4DCB2602646DEC9751E763DBA37BDF8FF9406AD9E530EE5DB382F413001AEB06A53ED9027D831179727B0865A8918DA3EDBEBCF9B14ED44CE6CBACED4BB1BDB7F1447E6CC254B332051512BD7AF426FB8F401378CD2BF5983CA01C64B92ECF032EA15D1721D03F482D7CE6E74FEF6D55E702F46980C82B5A84031900B1C9E59E7C97FBEC7E8F323A97A7E36CC88BE0F1D45B7FF585AC54BD407B22B4154AACC8F6D7EBF48E1D814CC5ED20F8037E0A79715EEF29BE32806A1D58BB7C5DA76F550AA3D8A1FBFF0EB19CCB1A313D55CDA56C9EC2EF29632387FE8D76E3C0468043E8F663F4860EE12BF2D5B0B7474D6E694F91E6DCC4024FFFFFFFFFFFFFFFF 6144 0 0 1 0 18446744073709551615 0",
  " 1 FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AAAC42DAD33170D04507A33A85521ABDF1CBA64ECFB850458DBEF0A8AEA71575D060C7DB3970F85A6E1E4C7ABF5AE8CDB0933D71E8C94E04A25619DCEE3D2261AD2EE6BF12FFA06D98A0864D87602733EC86A64521F2B18177B200CBBE117577A615D6C770988C0BAD946E208E24FA074E5AB3143DB5BFCE0FD108E4B82D120A92108011A723C12A787E6D788719A10BDBA5B2699C327186AF4E23C1A946834B6150BDA2583E9CA2AD44CE8DBBBC2DB04DE8EF92E8EFC141FBECAA6287C59474E6BC05D99B2964FA090C3A2233BA186515BE7ED1F612970CEE2D7AFB81BDD762170481CD0069127D5B05AA993B4EA988D8FDDC186FFB7DC90A6C08F4DF435C93402849236C3FAB4D27C7026C1D4DCB2602646DEC9751E763DBA37BDF8FF9406AD9E530EE5DB382F413001AEB06A53ED9027D831179727B0865A8918DA3EDBEBCF9B14ED44CE6CBACED4BB1BDB7F1447E6CC254B332051512BD7AF426FB8F401378CD2BF5983CA01C64B92ECF032EA15D1721D03F482D7CE6E74FEF6D55E702F46980C82B5A84031900B1C9E59E7C97FBEC7E8F323A97A7E36CC88BE0F1D45B7FF585AC54BD407B22B4154AACC8F6D7EBF48E1D814CC5ED20F8037E0A79715EEF29BE32806A1D58BB7C5DA76F550AA3D8A1FBFF0EB19CCB1A313D55CDA56C9EC2EF29632387FE8D76E3C0468043E8F663F4860EE12BF2D5B0B7474D6E694F91E6DBE115974A3926F12FEE5E438777CB6A932DF8CD8BEC4D073B931BA3BC832B68D9DD300741FA7BF8AFC47ED2576F6936BA424663AAB639C5AE4F5683423B4742BF1C978238F16CBE39D652DE3FDB8BEFC848AD922222E04A4037C0713EB57A81A23F0C73473FC646CEA306B4BCBC8862F8385DDFA9D4B7FA2C087E879683303ED5BDD3A062B3CF5B3A278A66D2A13F83F44F82DDF310EE074AB6A364597E899A0255DC164F31CC50846851DF9AB48195DED7EA1B1D510BD7EE74D73FAF36BC31ECFA268359046F4EB879F924009438B481C6CD7889A002ED5EE382BC9190DA6FC026E479558E4475677E9AA9E3050E2765694DFC81F56E880B96E7160C980DD98EDD3DFFFFFFFFFFFFFFFFF 8192 0 0 1 0 18446744073709551615 0",
  " 1",
  " 1 1 0 (01800076)",
  " 1 1 0 (01800076)",
  " 1 1 0 (01800076)",
  " 1 1 0 (01800076)",
  " 1 1 0 (01800076)",
  " 1 1 0 (01800076)",
  " 1 1 1 | 1 1 1",
  " 1 1 0 (01800076)",
  " 1 1 1 | 1 1 1",
  " 1 1 1 | 1 1 1 1 1",
  " 1 1 1 | 1 1 1",
  " 1 1 0 (01800076)",
  " 1 1 1 | 1 1 1",
  " 1 1 0 (01800076)",
  " 1 1 1 | 1 1 1",
  " 1 1 1 | 1 1 1 1 1",
  " 1 1 1 | 1 1 1",
  " 1 1 1 | 1 1 1 1 1",
  " 1 1 1 | 1 1 1 1 1 1 | 1 1 1 01 1 1 1 | 1 1 1 17 1 1 | 1 1 1 17",
  " 1 1 1 | 1 1 1 1 1 1 1 1 | 1 1 1 03 1 1 1 1 1 | 1 1 1 17 1 1 1 1 | 1 1 1 17 1 1",
  " 1 1 1 | 1 1 1 1 1 1 | 1 1 1 01 1 1 1 | 1 1 1 17 1 1 | 1 1 1 17",
  " 1 1 1 | 1 1 1 1 1 1 1 1 | 1 1 1 03 1 1 1 1 1 | 1 1 1 17 1 1 1 1 | 1 1 1 17 1 1",
  " 1 1 1 | 1 1 1 1 1 1 | 1 1 1 01 1 1 1 | 1 1 1 17 1 1 | 1 1 1 17",
  " 1 1 1 | 1 1 1 1 1 1 1 1 | 1 1 1 03 1 1 1 1 1 | 1 1 1 17 1 1 1 1 | 1 1 1 17 1 1",
  " 1 1 1 | 1 1 1 1 1 1 | 1 1 1 01 1 1 1 | 1 1 1 17 1 1 | 1 1 1 17",
  " 1 1 1 | 1 1 1 1 1 1 1 1 | 1 1 1 03 1 1 1 1 1 | 1 1 1 17 1 1 1 1 | 1 1 1 17 1 1",
  " 1 1 1 | 1 1 1 1 1 1 | 1 1 1 01 1 1 1 | 1 1 1 17 1 1 | 1 1 1 17",
  " 1 1 1 | 1 1 1 1 1 1 1 1 | 1 1 1 03 1 1 1 1 1 | 1 1 1 17 1 1 1 1 | 1 1 1 17 1 1",
  " 1 1 1 | 1 1 1 1 1 1 | 1 1 1 01 1 1 1 | 1 1 1 17 1 1 | 1 1 1 17",
  " 1 1 1 | 1 1 1 1 1 1 1 1 | 1 1 1 03 1 1 1 1 1 | 1 1 1 17 1 1 1 1 | 1 1 1 17 1 1",
  " 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 09FFFFFFE9",
  " 1 1 1 1 1 1 1 1 0 1 09FFFFFFE9",
  " 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 9FFFFFFFFFFFFFE9",
  " 1 1 1 1 1 1 1 1 0 1 9FFFFFFFFFFFFFE9",
  " 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 013FFFFFFFFFFFFFE9",
  " 1 1 1 1 1 1 1 1 0 1 013FFFFFFFFFFFFFE9",
  " 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 27FFFFFFFFFFFFFFE9",
  " 1 1 1 1 1 1 1 1 0 1 27FFFFFFFFFFFFFFE9",
  " 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 17",
  " 1 1 1 1 1 1 1 0 1 9FFFFFFFFFFFFFFFFFFFFFE9",
  " 1 1 1 1 1 1 1 1 0 1 9FFFFFFFFFFFFFFFFFFFFFE9",
  " 0 1 1 1 1 1 1 1 1 1 1 1 1",
  " 0 0 0 0 (078C0102) (078C0102) (078C0102) (078C0102)",
  " number 2 1 1 00",
  " number 2 1 1 07",
  " number 2 9 1 c4bdb6afa8a19a938c",
  " number 1 10 1 3c424950575e656c73ff",
  " number 1 3 1 7b81ff",
  " number 2 0 1 ",
  " number 2 4 1 67452301",
  " text 4 9 1 736f6d65207465787400",
  " start 4 4 1 736f6d6500",
  " octets 5 11 1 151c232a31383f464d545b",
  " nothing 5 0 1 ",
  " 1 1 1 1 1 1 1 1 1 1 1 1",
  " 0 0 0 0 (078C0102) (078C0102) (078C0102) (078C0102)",
  " 1 number 2 1 1 00",
  " number 2 1 1 07",
  " number 2 9 1 050000000000000000",
  " number 1 10 1 3c424950575e656c73ff",
  " number 1 3 1 7b81ff",
  " number 2 0 1 ",
  " number 2 4 1 67452301",
  " text 4 9 1 736f6d65207465787400",
  " start 4 4 1 736f6d6500",
  " octets 5 11 1 151c232a31383f464d545b",
  " nothing 5 0 1 ",
  " 1 1 number 2 20 1 (078C0102)"]

/-- spec 021 FR25: what the same calls print here is what they print in the release. -/
def are_as_released : Bool := (printed variables back fun c openssl => do
  let outside := others c openssl
  let through := through outside
  begin_ outside
  calls_2 outside) == wanted

#guard are_as_released

end NodeHost.Calls.NumbersTest
