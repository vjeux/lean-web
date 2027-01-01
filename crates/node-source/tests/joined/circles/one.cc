#include "shared.h"
namespace sample {
bool is_there = true;
int even(int n) { return n == 0 ? 1 : odd(n - 1); }
int Node::sum(int depth) const { return v + (next ? next->sum(depth + 1) : 0); }
Node::~Node() { delete next; }
static int add(int a, int b) { return a + b; }
static int same(int a) { return a; }
const Entry entries[3] = {{"add", add, same}, {"none", nullptr, nullptr}, {"count", count_down, even}};
int down(Fold f, int n) { return f(n, 1); }
static int total = 0;
int begun(int by) { total = total * 10 + by; return total; }
static int helper(int n) { return apply([](int k) { return k + 1; }, n); }
static int local(int n) { struct L { int k; virtual int g() { return k + 100; } }; L l; l.k = n; return l.g(); }
Derived* Derived::self() { c += 1; return this; }
int Derived::kind() { return 22; }
int Calc::times(int n) { return n * k; }
int c_plain = 3;
extern "C" int plain_c(int n) { return n + c_variable; }
int several(int a) { return a + 1; }
int several(const char* a) { return a[0]; }
int unset;
int Counted::alive = 0;
int counted_by_value_there(Counted c) { return Counted::alive; }
}
using namespace sample;
int circle(int n) { return even(n) * 10 + odd(n); }
int circle_of_objects() { Node* n = new Node(1, new Loud(2, new Node(3, new Loud(4, nullptr)))); int r = n->sum(0); delete n; return r; }
int circle_of_pointers(int n) { return down(count_down, n); }
int tables(int i) { return through_table(i, 6); }
int lambdas() { int a = helper(3); int b = lambda_there(3); int c = helper(4); return a * 10000 + b * 100 + c; }
int local_classes() { return local(1) * 1000 + local_class_there(1); }
int holders() { Holder<int>* h = holder_there(21); int r = h->get(); delete h; Doubled<long> d; d.t = 4; return r * 100 + (int)d.get() + (int)long_holder_there(5) * 10000; }
int names_of_c(int n) { return plain_c(n); }
int begun_once() { return total; }
int traits() { return Traits<int>::width * 1000 + Traits<int>::seen + traits_there(); }
int results() { Derived d; Base1* b = &d; Base1* s = b->self(); Base2* o = base2_there(&d); return (s == b) * 10000 + s->which() * 100 + through_base2_there(o); }
int results_there() { Derived d; Base2* o = &d; Base2* p = o->other(); return (p == o) * 1000 + p->kind(); }
int members(int which) { Calc c; c.k = 4; Calc2 d; d.k = 5; return (c.*member_there(which))(10) * 1000 + call_member_there(&d, &Calc::late, 10); }
int members_equal() { return (member_there(0) == &Calc::plus) * 10 + (member_there(1) == &Calc::plus); }
int colors(int n) { return (int)color_there(n); }
int bigs(int n) { Big b = big_there(n); return b.a[4] * 100 + take_big_there(b) + b.a[0]; }
int defaults() { return default_there(1) * 100 + default_there(1, 2); }
int overloads() { return several(1) * 10000 + several(2L) * 100 + several("a"); }
int unset_and_constant() { return unset * 10 + constant_there; }
int counted() { { Counted a = counted_there(); counted_by_value_there(a); Counted b(a); } int r = Counted::alive; Counted::alive = 0; return r; }
int names_in_table() { int r = 0; for (int i = 0; i < 3; i++) r = r * 100 + entries[i].name[0]; return r; }
int shared_flag() { return inline_variable; }
