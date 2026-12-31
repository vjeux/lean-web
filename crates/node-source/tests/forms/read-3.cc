#include <new>
struct Pool { static int abs(int x); }; 
#ifdef MAIN
int Pool::abs(int x) { return x * 100; }
#endif
namespace sample {
int nothrow_new() { int* p = new (std::nothrow) int(5); int r = *p; delete p; return r; }
int case_variable(int n) { switch (n) { case 1: int y; y = 5; return y; case 2: y = 7; return y; } return 0; }
int list_new(int n) { int* p = new int[n]{1, 2}; int r = p[0] * 100 + p[1] * 10 + p[n - 1]; delete[] p; return r; }
int switch_init(int n) { int x; switch (x = n + 1; x) { case 2: return 20; case 3: return 30; } return 0; }
int own_name(int n) { return Pool::abs(n); }
struct Sg { int a : 3; int b : 5; }; int signed_bits(int n) { Sg s; s.a = n; s.b = -n; return s.a * 100 + s.b; }
int atomic_pointer() { int a = 1, b = 2; int* p = &a; int* q = &b; __atomic_store(&p, &q, 5); return p == &b; }
int atomic_exchange() { long a = 1, b = 2, c = 0; __atomic_exchange(&a, &b, &c, 5); return a * 10 + c; }
struct S { int a = 3; int b = a + 1; }; int no_this() { S s{}; return s.b; }
struct Bt { bool on : 1; unsigned n : 7; }; int bool_flag() { Bt b{}; b.n = 5; return b.on; }
struct Bc { unsigned char kind : 4; unsigned char flag : 1; bool last : 1; }; int three_bits() { Bc b = {3, 0, true}; return b.kind * 100 + b.flag * 10 + b.last; }
int step_compound() { struct { unsigned a : 3; } x = {7}; return (x.a += 2) * 10 + x.a++; }
struct Vb { virtual int f(int) { return 1; } int g() { return f(1); } }; struct Vd : Vb { int f(int) { return 2; } }; int through_base() { Vd d; return d.g() * 10 + d.f(1); }
int conversions(int n) { signed char c = n; unsigned char u = n; return c + u; }
int comma_order() { int x = 1; int y = (x = 2, x) + x; return y; }
struct T3 { int v; T3(int n) : v(n) {} ~T3() {} }; int cond_class(int n) { T3 t = n ? T3(1) : T3(2); return t.v; }
int short_circuit(int n) { int k = 0; bool b = n > 1 && ++k > 0 || (k += 10) > 100; return k * 10 + b; }
struct Bz { int a; int b; Bz() = default; }; int zeroed() { Bz* z = new Bz(); int r = z->a + z->b; delete z; return r; }
struct Hv { long tag = 9; }; struct Hx : Hv { int x; }; int down_null() { Hv* h = nullptr; Hx* x = static_cast<Hx*>(h); return x == nullptr; }
struct Le { long l = 5; }; struct Ri { long r = 6; }; struct Bo : Le, Ri { }; int down_second_null() { Ri* r = nullptr; Bo* b = static_cast<Bo*>(r); return b == nullptr; }
int ref_null_base(int n) { Bo o; Bo* p = n ? &o : nullptr; Ri* r = p; return r ? (int)r->r : 0; }
}
