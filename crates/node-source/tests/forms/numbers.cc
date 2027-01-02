#include <cstdint>
#include <cstddef>
enum { PLAIN_ONE = 1, PLAIN_TWO };
namespace sample {

typedef unsigned char u8;
enum class Small : uint8_t { kA = 1, kB = 200 };
enum Plain { kNo, kHigh = 0x80000000 };
struct Bits { unsigned a : 3; unsigned b : 5; int c; };
union Both { uint32_t n; uint8_t bytes[4]; };
struct Pair { int a; int b; };

// widths and signs
int narrow_enum(int x) { return static_cast<int>(static_cast<Small>(x)); }
int enum_from_memory(const u8* p) { const Small* s = reinterpret_cast<const Small*>(p); return static_cast<int>(*s); }
int64_t high_enum() { Plain p = kHigh; return p; }
int bit_field(int x) { Bits b; b.a = x; b.b = x; b.c = 0; return b.a * 100 + b.b; }
int union_bytes(uint32_t x) { Both b; b.n = x; return b.bytes[1]; }
int shift_in_sign(int x) { return x << 31; }
int long_shift() { int one = 1; return one << 31; }
uint32_t negated_unsigned() { return -1U; }
int64_t negated_in_long() { return -1U; }
int64_t literal_wraps() { return 0xffffffffU + 1; }
int64_t literal_long() { return 0xffffffffU + 1L; }
int64_t max_plus(uint32_t x) { return x + 1; }
int char_sign(char c) { return c; }
int char_escape() { return L'\xff'; }
int multi_char() { return 'ab'; }
int hex_float() { return 0x1p4 == 16.0; }
int neg_div(int a, int b) { return a / b * 1000 + a % b; }
int64_t mixed(int a, unsigned b) { return a < b; }
int minus_unsigned(unsigned a, unsigned b) { return (a - b) > 0; }
int64_t sum_of_shorts(uint16_t a, uint16_t b) { return a * b; }
uint8_t plus_eq(uint8_t a, int b) { a += b; return a; }
int bool_sum(bool a, bool b) { return a + b; }
int not_not(int a) { return !!a + ~a; }
int tern_sign(int c, int a, unsigned b) { return (c ? a : b) > 0; }

// floats
double float_mul(float a, float b, float c) { return a * b + c; }
double float_lit() { return 0.1f; }
double float_of_int(int n) { return static_cast<float>(n); }
int to_int(double d) { return static_cast<int>(d); }
int float_eq(float a) { return a == 0.1; }
double float_div(float a, float b) { float c = a / b; return c; }

// order
int assign_order(int* p) { int i = 0; p[i] = i = 2; return p[0] * 10 + p[2]; }
int bump(int* n) { *n += 1; return *n; }
int args_order(int* n) { int a = bump(n); return a * 10 + bump(n); }
int comma(int* n) { return bump(n), bump(n); }
int and_then(int* n) { return (bump(n) > 100 && bump(n) > 0) ? *n : *n * 10; }
int post_in_index(int* p) { int i = 0; p[i++] = 7; p[i++] = 8; return p[0] * 100 + p[1] * 10 + i; }
int compound_left(int* p) { int i = 0; p[i++] += 5; return p[0] * 10 + i; }

// objects
int copies() { Pair a = {1, 2}; Pair b = a; b.a = 9; return a.a * 10 + b.a; }
int by_reference() { Pair a = {1, 2}; Pair& b = a; b.a = 9; return a.a * 10 + b.a; }
int by_const_ref(const int& x, int* p) { *p = 5; return x; }
int aliased() { int x = 1; return by_const_ref(x, &x); }
int array_copy() { int a[3] = {1, 2, 3}; int* p = a; p[1] = 7; return a[1]; }
int array_of_pairs() { Pair a[2] = {{1, 2}, {3, 4}}; Pair* p = a; p++; p->a = 8; return a[1].a; }
int array_part() { int a[4] = {5}; return a[0] * 10 + a[3]; }

// loops
int loop(int n) { int s = 0; for (int i = 0; i < n; i++) { if (i == 2) continue; if (i == 5) break; s += i; } return s; }
int do_loop() { int i = 0, s = 0; do { i++; if (i == 2) continue; s += i; } while (i < 4); return s; }
int switched(int x) { int s = 0; switch (x) { case 1: s += 1; case 2: s += 2; break; default: s += 100; case 3: s += 3; } return s; }
int switch_in_loop() { int s = 0; for (int i = 0; i < 4; i++) { switch (i) { case 1: continue; case 3: s += 100; break; } s += i; } return s; }
int gone(int x) { int s = 0; if (x) goto end; s = 1; end: s += 10; return s; }
int from_its_number() { Pair a = {1, 2}; uintptr_t n = reinterpret_cast<uintptr_t>(&a); return reinterpret_cast<Pair*>(n)->b; }
int number_of_a_place() { Pair a = {1, 2}; uintptr_t n = reinterpret_cast<uintptr_t>(&a); return reinterpret_cast<uintptr_t>(&a.b) - n; }
int aligned_number() { int64_t a = 3; return reinterpret_cast<uintptr_t>(&a) % 8; }
int number_in_bytes(int i) { Pair a = {1, 2}; Pair* p = &a; u8 b[8]; for (int k = 0; k < 8; k++) b[k] = reinterpret_cast<u8*>(&p)[k]; return b[i] == (reinterpret_cast<uintptr_t>(&a) >> (8 * i) & 255); }
int pointer_from_bytes() { Pair a = {1, 2}; Pair* p = &a; Pair* q = nullptr; for (int k = 0; k < 8; k++) reinterpret_cast<u8*>(&q)[k] = reinterpret_cast<u8*>(&p)[k]; return q->b; }
int function_from_its_number(int x) { uintptr_t n = reinterpret_cast<uintptr_t>(&narrow_enum); return reinterpret_cast<int (*)(int)>(n)(x); }
int go_back() { int i = 0; again: i++; if (i < 5) goto again; return i; }
int beside_a_constant(int k) { int s = PLAIN_TWO; for (unsigned k = 1; k < 3; k++) { if (k == 2) return s + PLAIN_ONE * 10; s += k; } return k; }
int go_in(int i, int n) { int s = 0; goto in; for (; i < n; i++) { in: s = s * 10 + i; if (i == 4) continue; s += 1; } return s; }
int go_in_while(int n) { int s = 0; goto in; while (n > 0) { in: s = s * 10 + n; if (n == 7) break; n--; } return s * 100 + n; }
int go_in_behind(int i, int n) { int s = 0, k = 7; goto in; for (; i < n; i++) { k = i * 2; if (k == 6) continue; if (k > 9) break; in: s = s * 10 + k; } return s * 100 + i; }
int nested() { int s = 0; for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) { if (j == 1) break; s += i * 3 + j; } return s; }
int early(int x) { for (;;) { if (x > 3) return x; x++; } }
int default_first(int x) { switch (x) { default: return 1; case 4: return 2; } }
int empty_case(int x) { int s = 0; switch (x) { case 1: case 2: s = 5; } return s; }
int statics() { static int n = 3; n++; return n; }
int statics_twice() { statics(); return statics(); }
// What a pointer leads to can be constant without the pointer being so: others can change where it leads.
const char* leads_to = "ab"; int pointer_to_constant() { int n = leads_to[0]; leads_to = "xy"; return n * 1000 + leads_to[0]; }
static const int kFirst[] = {3, 4}; static const int* in_table = nullptr; int pointer_begins_null(int i) { int n = in_table == nullptr ? 1 : 0; in_table = kFirst + i; return n * 10 + *in_table; }
const char* const kStays = "cd"; int constant_pointer() { return kStays[1]; }

// strings
int text_sign() { const char* s = "\xff\x01"; return s[0]; }
int text_escape() { return sizeof("a\0b\101"); }
int text_unsigned() { const unsigned char* s = reinterpret_cast<const unsigned char*>("\xfe"); return s[0]; }
int split_text() { return sizeof("ab\
cd"); }


// without pointers
int c_enum_from_memory() { u8 b[2] = {200, 1}; return enum_from_memory(b); }
int c_assign_order() { int p[4] = {5, 6, 7, 8}; return assign_order(p); }
int c_args_order() { int n = 1; return args_order(&n); }
int c_comma() { int n = 1; return comma(&n); }
int c_and_then() { int n = 1; return and_then(&n); }
int c_post_in_index() { int p[3] = {1, 2, 3}; return post_in_index(p); }
int c_compound_left() { int p[3] = {1, 2, 3}; return compound_left(p); }

}  // namespace sample
