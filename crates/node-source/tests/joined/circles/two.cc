#include "shared.h"
extern "C" { int c_variable = 40; }
namespace sample {
extern bool is_there;
int odd(int n) { return n == 0 ? 0 : even(n - 1); }
int Loud::sum(int depth) const { return v * 100 * depth + (next ? next->sum(depth + 1) : 0); }
int count_down(int n, int by) { if (n <= 0) return 0; return 1 + down(n % 2 ? count_down : count_down, n - by); }
int through_table(int i, int n) { const Entry& e = entries[i]; return e.f ? e.f(n, 2) * 10 + e.plain(n) : -1; }
static int helper(int n) { return apply([](int k) { return k * 2; }, n); }
int lambda_there(int n) { return helper(n); }
static int local(int n) { struct L { int k; int m; virtual int g() { return k + m; } }; L l; l.k = n; l.m = 200; return l.g(); }
int local_class_there(int n) { return local(n); }
Holder<int>* holder_there(int v) { Doubled<int>* d = new Doubled<int>; d->t = v; return d; }
long long_holder_there(long v) { Holder<long> h; h.t = v; Holder<long>* p = &h; return p->get(); }
int traits_there() { return Traits<int>::seen + Traits<char>::width * 100; }
Derived* Derived::other() { c += 1; return this; }
int Derived::which() { return 10 + c; }
Base2* base2_there(Derived* d) { return d->other(); }
int through_base2_there(Base2* b) { return b->b * 10 + b->kind(); }
Member member_there(int which) { switch (which) { case 0: return &Calc::plus; case 1: return &Calc::times; default: return &Calc::late; } }
int Calc2::late(int n) { return n * 100 + k; }
int call_member_there(Calc* c, Member m, int n) { return (c->*m)(n); }
Color color_there(int n) { return n ? Color::Blue : Color::Red; }
Big big_there(int n) { Big b; b.a[4] = n; return b; }
int take_big_there(Big b) { b.a[0] = 50; int s = 0; for (int x : b.a) s += x; return s; }
int default_there(int a, int b) { return a * 10 + b; }
int several(long a) { return (int)a + 5; }
extern const int constant_there = 6;
Counted counted_there() { return Counted(); }
}
