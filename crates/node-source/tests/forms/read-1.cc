#include <new>
namespace sample {
// 1 an upcast of null to a second base
struct A1 { long a; }; struct B1 { long b; }; struct D1 : A1, B1 { long d; };
int upcast_null() { D1* d = nullptr; B1* b = d; return b == nullptr; }
// 2 overriding without `override`
struct V { virtual int f() { return 1; } }; struct W : V { int f() { return 2; } }; struct X : W { int f() { return 3; } };
int overrides() { X x; W* w = &x; return w->f(); }
// 3 `if` with an expression first
int if_init(int n) { int x = 0; if (x = n; x > 5) return 1; return 2; }
// 4 a case in an inner statement
int duff(int n) { int r = 0; switch (n) { case 0: do { r += 1; case 1: r += 10; } while (r < 5); } return r; }
// 5 a bit field that is counted up
struct Bits { unsigned a : 2; unsigned b : 6; };
int bits_up() { Bits b; b.a = 3; b.b = 1; int r = ++b.a; return r * 10 + b.a; }
// 6 no name for a bit field, with a list
struct Hole { unsigned a : 3; unsigned : 5; unsigned b : 8; };
int hole(int n) { unsigned k = n; Hole h = {k & 7, 9}; return h.a * 100 + h.b; }
// 7 packed, and alignas of a field
struct __attribute__((packed)) P { char a; int b; };
int packed() { return sizeof(P); }
struct Q { char a; alignas(16) char b; char c; };
int aligned() { return __builtin_offsetof(Q, b) * 100 + __builtin_offsetof(Q, c); }
struct U0 { char a; int : 5; };
int unnamed_align() { return sizeof(U0); }
#pragma pack(push, 1)
struct R { char a; long b; };
#pragma pack(pop)
int pragma_pack() { return sizeof(R); }
// 8 a constant that isn't one
int g = 1; const int K = g + 1;
int late_constant() { g = 5; int r = K; g = 1; return r; }
// 9 an array at a place
int placed() { int b[4] = {9, 9, 9, 9}; int* q = new (b) int[3](); return q[0] * 1000 + q[1] * 100 + q[2] * 10 + b[3]; }
// 10 the object of a call, and its arguments
struct N { int v; int f(int k) { return v * 10 + k; } };
int object_first() { N n[2] = {{1}, {2}}; N* p = n; return (*p).f((p = n + 1)->v); }
// 11 a class with its own `=`: the right side first
struct E { int v; E(int n) : v(n) {} E(const E& o) : v(o.v) {} E& operator=(const E& o) { v = o.v; return *this; } };
int right_first() { E e[3] = {E(1), E(2), E(3)}; E* p = e; *p++ = *p; return e[0].v * 10 + e[1].v; }
// 12 text of 16 bits
int surrogates() { const char16_t* s = u"\U0001F600"; const char16_t* t = u"😀"; return s[0] == 0xD83D && t[1] == 0xDE00; }
// 13 the variable of a condition ends, also when the condition doesn't hold
int ended = 0; struct Z { int n; Z(int k) : n(k) {} ~Z() { ended += 1; } explicit operator bool() const { return n > 0; } };
int condition_ends() { ended = 0; int k = 2; while (Z z = Z(k)) { k--; } return ended; }
// 14 the sign of a zero
int abs_zero() { double z = -0.0; double a = __builtin_fabs(z); return 1.0 / a > 0; }
// 15 deleting by a second base
struct A2 { long a = 1; virtual ~A2() {} }; struct B2 { long b = 2; virtual ~B2() { ended += 10; } }; struct D2 : A2, B2 { ~D2() { ended += 100; } };
int delete_second() { ended = 0; B2* b = new D2; delete b; return ended; }
// 16 a function that is only called `move`
int move(int& x) { x += 1; return x; }
int own_move() { int x = 1; int y = sample::move(x); return y * 10 + x; }
// 17 parameters under another name
typedef unsigned int u32; struct T1 { virtual int f(u32 x) { return 1; } }; struct T2 : T1 { int f(unsigned x) override { return 2; } };
int other_name() { T2 t; T1* p = &t; return p->f(0); }
// 18 atomics by places
int atomic_store() { long x = 1, y = 7; __atomic_store(&x, &y, 5); return (int)x; }
int control(int n) { return n * 2 + 1; }
}
