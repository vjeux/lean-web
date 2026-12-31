namespace v { struct L { int n; }; }
namespace sample {
struct Base { virtual int f(v::L l) { return 1; } virtual int g(const v::L& l) { return 1; } };
using v::L; struct Der : Base { int f(L l) override { return 2; } int g(const L& l) override { return 2; } };
int scoped_name() { Der d; Base* b = &d; L l{0}; return b->f(l) * 10 + b->g(l); }
int nested_case(int n, int m) { int r = 0; switch (n) { case 1: r = 1; break; case 2: if (m) { case 3: r = 30 + n; break; } r = 20; break; default: r = 99; } return r; }
}
