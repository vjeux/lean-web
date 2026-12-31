extern "C" void* malloc(unsigned long);
namespace sample {
struct Hi { unsigned a : 3; unsigned : 5; unsigned b : 8; int c; int d; }; int hole_and_int() { Hi h = {1, 2, 3, 4}; return h.a * 1000 + h.b * 100 + h.c * 10 + h.d; }
int atomic_compare() { int a = 1, c = 3; int* p = &a; int* want = &a; int* q = &c; bool r = __atomic_compare_exchange(&p, &want, &q, false, 5, 5); return (p == &c) * 10 + r; }
int big_malloc() { void* p = malloc(0x7fffffffffffffff); return p == nullptr; }
struct Opt { bool x : 1; bool y : 1; bool z : 1; Opt() : x(false), y(true), z(false) {} }; int options() { Opt o; return o.x * 100 + o.y * 10 + o.z; }
struct Aa { virtual ~Aa() {} virtual int size() const { return 1; } }; struct Bb : Aa { int size() const { return 2; } }; struct Cc : Bb { int size() const override { return 3; } }; int mixed() { Cc c; const Bb& b = c; return b.size(); }
}
