#include <string.h>
extern "C" { long strtol(const char*, char**, int); void* malloc(unsigned long); void free(void*); void* calloc(unsigned long, unsigned long); }
inline void* operator new(unsigned long, void* p) noexcept { return p; }
namespace sample {
// 0 a bool beside another one
struct F { bool a : 1; bool b : 1; }; int bool_bits() { F f; f.a = false; f.b = true; return f.a * 10 + f.b; }
// 1 a field without a name, and more behind it
struct Hole { unsigned a : 3; unsigned : 5; unsigned b : 8; unsigned c : 8; }; int hole(int n) { unsigned k = n; Hole h = {k & 7, 2, 3}; return h.a * 100 + h.b * 10 + h.c; }
// 2 alignas of a field
struct Q { char a; alignas(16) char b; char c; }; int align_place() { Q q; return (int)(((char*)&q.b - (char*)&q) * 100 + ((char*)&q.c - (char*)&q)); }
// 3 an own `operator new`
int news = 0; char room[64]; struct O { int v; void* operator new(unsigned long) { news += 1; return room; } void operator delete(void*) { news += 10; } }; int own_new() { news = 0; O* o = new O; o->v = 1; int r = room[0]; delete o; return r * 100 + news; }
// 4 a variable of an earlier case
int case_variable(int n) { switch (n) { case 1: int y; y = 5; return y; case 2: y = 7; return y; } return 0; }
// 5 the size of a reference
template <class T> int size_of_it() { return sizeof(T); } int size_of_reference() { return size_of_it<char&>(); }
// 6 the variable of a condition ends behind the last expression of `for`
int log = 0; struct Z { int n; Z(int k) : n(k) {} ~Z() { log = log * 10 + 1; } explicit operator bool() const { return n > 0; } }; int for_order() { log = 0; for (int k = 1; Z z = Z(k); k--, log = log * 10 + 2) { } return log; }
// 7 `|=` that is no member: the right side first
enum Fl : int { F0 = 0, F1 = 1, F2 = 2 }; Fl& operator|=(Fl& a, Fl b) { a = Fl((int)a | (int)b); return a; } int nonmember_order() { Fl f[3] = {F0, F1, F2}; Fl* p = f; *p++ |= *(p + 1); return (int)f[0] * 10 + (int)(p - f); }
// 8 to 11 the library
int no_end() { char s[3] = {'a', 'b', 'c'}; return strncmp(s, "abx", 10) < 0; }
int found_early() { char s[3] = {'a', 'b', 'c'}; return (int)((char*)memchr(s, 'b', 100) - s); }
int too_large() { return strtol("99999999999999999999", nullptr, 10) == 0x7fffffffffffffff; }
int too_many() { return calloc(0x100000000, 0x100000001) == nullptr; }
// 12 a value of a field that asks the object itself
struct S { int a = 3; int b = a + 1; }; struct H { int a = 100; int g() { S s{}; return s.b; } }; int own_this() { H h; return h.g(); }
int no_this() { S s{}; return s.b; }
// 14 what is known before the program begins
extern int late; int early = late + 1; int late = 10 / 2; int begin_order() { return early; }
// 15 an override that gives another class
struct P1 { long x = 1; }; struct P2 { long y = 2; }; struct C : P1, P2 {}; struct M { P2 p; virtual P2* make() { return &p; } }; struct N : M { C c; C* make() override { return &c; } }; int other_class() { N n; M* m = &n; return (int)m->make()->y; }
// 17 the value of a named constant of a function
int counter = 0; int next() { return ++counter; } int local_constant() { counter = 0; const int k = next(); int s = 0; for (int i = 0; i < 3; i++) s += k; return s * 10 + counter; }
int lambda_constant() { counter = 0; const int k = next(); auto f = [=] { return k + k; }; return f() * 10 + counter; }
// 19 the constant of a class
int seed = 4; struct Cs { static const int k; }; const int Cs::k = next() + 40; int class_constant() { return Cs::k - Cs::k; }
// 20 a negative zero, printed and compared
int less_or_same(int n) { double z = n == 0 ? -0.0 : 0.0; return (z == 0.0) * 10 + (1 / z < 0); }
// 21 a conditional place
int place_of_two(int n) { int a = 1, b = 2; (n ? a : b) = 9; return a * 10 + b; }
// 22 `delete[]` of a derived pointer, and of null
int freed = 0; struct G { int v; ~G() { freed = freed * 10 + v; } }; int delete_many() { freed = 0; G* g = new G[3]{{1}, {2}, {3}}; delete[] g; G* none = nullptr; delete[] none; return freed; }
// 23 a call of a base that is asked by name
struct Ba { virtual int f() { return 1; } }; struct De : Ba { int f() override { return Ba::f() + 10; } }; int by_name() { De d; Ba* b = &d; return b->f() * 100 + b->Ba::f(); }
// 24 comma, and a conditional without a value
int twice() { counter = 0; int r = (next() ? (void)next() : (void)0, 5); return r * 10 + counter; }
// 25 an array of arrays, and one that begins from another
struct Two { int m[2][2]; }; int arrays() { Two t = {{{1, 2}, {3, 4}}}; Two u = t; u.m[1][0] = 9; return t.m[1][0] * 10 + u.m[1][0]; }
// 26 a union through two parts
union Un { unsigned n; unsigned char b[4]; }; int through() { Un u; u.n = 0x01020304; u.b[0] = 9; return (int)(u.n & 0xffff); }
// 27 minus of the least number, in a wider type
int widest() { int n = -2147483647 - 1; long m = -(long)n; return m == 2147483648L; }
}
