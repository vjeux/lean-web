#include <cstdint>
#include <cstddef>
#include <cstring>
#include <compare>
#include <utility>
#include <type_traits>

namespace sample {

struct count { int a; };
int variable_with_a_types_name(int count, int b) { return (count) - b; }
int three_way(int a, int b) { return (a <=> b) < 0; }
int three_way_bare(int a, int b) { return a <=> b < 0; }
uint64_t wide_product(uint64_t a, uint64_t b) { __uint128_t p = (__uint128_t) a * b; return p >> 64; }
uint64_t wide_unsigned(uint64_t a, uint64_t b) { unsigned __int128 p = (unsigned __int128) a * b; return p >> 64; }
int new_with_values() { int* p = new int[3]{4, 5, 6}; int s = p[0] * 100 + p[1] * 10 + p[2]; delete[] p; return s; }
int new_with_zeros() { int* p = new int[3](); int s = p[0] + p[1] + p[2]; delete[] p; return s; }
typedef int64_t Other;
int local_typedef() { typedef uint8_t Other; return static_cast<Other>(300); }
int local_using() { using Other = uint8_t; return static_cast<Other>(300); }
int local_enum() { enum { kA = 4, kB }; return kB; }
int local_struct() { struct P { int a = 3; int b; }; P p; p.b = 4; return p.a * p.b; }
template <typename... T> int left_fold(T... a) { return (... - a); }
template <typename... T> int right_fold(T... a) { return (a - ...); }
int folds() { return left_fold(10, 3, 2) * 100 + right_fold(10, 3, 2); }
struct Holder { int n = 1; int copy() { auto f = [*this]() { return n; }; n = 5; return f(); } int same() { auto f = [this]() { return n; }; n = 5; return f(); } };
int captures_a_copy() { Holder h; return h.copy(); }
int captures_this() { Holder h; return h.same(); }
int lambda_keeps() { int n = 1; auto f = [n]() mutable { return ++n; }; f(); return f() * 10 + n; }
int lambda_by_reference() { int n = 1; auto f = [&n]() { return ++n; }; f(); return f() * 10 + n; }
int lambda_value_at_capture() { int n = 1; auto f = [n]() { return n; }; n = 7; return f(); }
template <typename F> struct Held { F f; int n; explicit Held(F&& g) : f(std::move(g)), n(1) {} Held(Held&& o) : f(std::move(o.f)), n(o.n + 1) {} int run() { return f() * 10 + n; } };
struct Keeper { int a = 7; Keeper* other = nullptr; int held_this() { Held h([this]() { return a; }); Held g(std::move(h)); return g.run(); } };
int lambda_moved_with_this() { Keeper k; return k.held_this(); }
int lambda_moved_with_a_reference() { int n = 2; int* p = &n; Held h([&]() { return *p + n; }); Held g(std::move(h)); n = 4; return g.run(); }
int lambda_copied_with_a_reference() { int n = 2; auto f = [&n](int k) { return n += k; }; auto g = f; g(3); return f(1) * 10 + n; }
int lambda_as_pointer(int n) { int (*f)(int, int) = [](int a, int b) { return a * 10 + b; }; return f(n, 2); }
void lambda_sets(int* p, void (*f)(int*)) { f(p); }
int lambda_handed_over() { int n = 5; lambda_sets(&n, [](int* p) { *p = *p + 2; }); return n; }
struct Two { int a; int b; };
int lambda_gives_an_object(int n) { Two (*f)(Two, int) = [](Two t, int k) { return Two{t.b + k, t.a}; }; Two r = f(Two{1, 2}, n); return r.a * 10 + r.b; }
int lambda_of_any_type(int n) { int (*f)(int) = [](auto k) { return static_cast<int>(sizeof(k)) + k; }; long (*g)(long) = [](auto k) { return static_cast<long>(sizeof(k)) + k; }; return f(n) * 100 + static_cast<int>(g(n)); }
int separators() { return 1'000 + 0b1010 + 010 + 0xFFu; }
int adjacent_text() { return sizeof("ab" "cd"); }
int wide_text() { const char16_t* s = u"a\u20ac"; return s[1]; }
int raw_text() { return sizeof(R"x(a"b\n)x"); }
int raw_unit() { const char* s = R"(\n)"; return s[1]; }
int octal_escape() { const char* s = "\1018"; return s[0] * 100 + s[1]; }
int long_double_size() { return sizeof(long double); }
double long_double_sum() { long double a = 1.0L; for (int i = 0; i < 60; i++) a = a / 2; a = a + 1.0L; return a == 1.0L ? 1 : 0; }
#define TWICE(x) ((x) + (x))
#define JOIN(a, b) a##b
#define TEXT(x) #x
#define COUNT_ARGS(...) sizeof(#__VA_ARGS__)
int macro_twice(int n) { return TWICE(n++); }
int macro_join() { int xy = 3; return JOIN(x, y); }
int macro_text() { return sizeof(TEXT(a  +  "b\n")); }
int macro_args() { return COUNT_ARGS(a, b,c); }
#if defined(NEVER) || (2 > 1 && !defined(NEVER))
int condition() { return 1; }
#else
int condition() { return 2; }
#endif
#if -1 > 0u
int sign_in_if() { return 1; }
#else
int sign_in_if() { return 2; }
#endif
#if (0xffffffffffffffff + 1) == 0
int width_in_if() { return 1; }
#else
int width_in_if() { return 2; }
#endif
int ternary_chain(int a) { return a < 0 ? -1 : a > 0 ? 1 : 0; }
int precedence(int a, int b) { return a & b == b; }
int precedence_shift(int a, int b) { return a << 1 + b; }
int unary_chain(int a) { return - -a + !!a; }
int cast_binds(int a) { return (uint8_t) a + 1; }
int sizeof_binds(int a) { return sizeof(int) + a; }
int pointer_cast(int a) { int b = a; return *(int*) &b * 2; }
int comma_in_for() { int s = 0; for (int i = 0, j = 10; i < j; i++, j--) s += j - i; return s; }
int nested_ternary_assign(int a) { int x = 0, y = 0; (a ? x : y) = 5; return x * 10 + y; }
int dangling_else(int a, int b) { int r = 0; if (a) if (b) r = 1; else r = 2; return r; }
int empty_for() { int i = 0; for (; i < 5; i++); return i; }
int array_of_arrays() { int a[2][3] = {{1, 2, 3}, {4, 5, 6}}; return a[1][0] * 10 + a[0][2]; }
int array_size() { int a[2][3]; return sizeof(a) / sizeof(a[0]) * 10 + sizeof(a[0]) / sizeof(int); }
int function_pointer(int a) { int (*f)(int) = &unary_chain; return f(a) + (*f)(a); }
int default_argument(int a, int b = 7) { return a * b; }
int uses_default() { return default_argument(2) + default_argument(2, 1); }
int overloaded(int) { return 1; }
int overloaded(double) { return 2; }
int overloaded(const char*) { return 3; }
int overloaded(bool) { return 4; }
int overloaded(unsigned) { return 5; }
int overloaded(long) { return 6; }
int overloads() { short s = 1; return overloaded(1) * 100000 + overloaded(1.5f) * 10000 + overloaded("") * 1000 + overloaded(true) * 100 + overloaded(1u) * 10 + overloaded(s) + overloaded('a') + overloaded(1L); }
constexpr int kSome = 3 * 4 + 1;
enum Fruit : unsigned char { kApple = 250, kPear, kPlum = kPear + 3 };
int constants() { return kSome * 1000 + kPlum; }
int offset() { struct S { char a; int b; short c; double d; }; return offsetof(S, d) * 100 + sizeof(S); }
int class_size() { struct E {}; struct F { E e; char c; }; struct B { unsigned a : 3; unsigned b : 5; char c; }; return sizeof(E) * 100 + sizeof(F) * 10 + sizeof(B); }
int union_size() { union U { char a[5]; int b; }; return sizeof(U); }
int aligned_size() { struct alignas(16) A { char c; }; return sizeof(A); }

}  // namespace sample
