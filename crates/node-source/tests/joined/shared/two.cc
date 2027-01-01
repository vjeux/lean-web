#include "shared.h"
namespace sample {
int started = counter * 2;
const char* const greeting = "hello";
static int own_name() { return 2; }
int own_name_there() { return own_name(); }
static int hidden = 1000;
namespace { struct Own { int a; virtual int f() { return 22; } }; }
int struct_of_own_there() { Own o; Own* p = &o; return p->f(); }
Square::Square(int i, int s) : Shape(i), side(s) {}
int Square::area() const { return side * side; }
const char* Square::name() const { return "square"; }
Both::Both(int s) : Square(9, s) {}
int Both::other() const { return 71; }
int Both::area() const { return Square::area() + 1; }
struct Line : Shape { int length; Line(int l) : Shape(3), length(l) {} int area() const override { return 0; } int sides() const override { return 1; } ~Line() { note(length); } };
Shape* make(int kind, int size) {
  if (kind == 0) return new Square(1, size);
  if (kind == 1) return new Line(size);
  return new Both(size);
}
int ask(const Shape* s) { return s->area() * 10 + s->sides() + s->twice(); }
static int minus(int n) { return n - hidden; }
static int times(int n) { return n * 3; }
Step step_of(int which) { switch (which) { case 0: return minus; case 1: return times; default: return own_name_there() > 5 ? minus : times; } }
int run(Step s, int n) { return s(n); }
int boxes_there(int v) { Box<int> a(v), b(v); return Box<int>::made * 10 + larger(a.get(), 0) + next_number(); }
int length_there(const char* s) { int n = 0; while (s[n]) n++; return n; }
const void* text_there() { return "four"; }
int shared_static_there(int by) { return shared_static(by); }
}
// In no namespace, as in C: each of these names is also that of a variable in the other file.
static int by_file(int n) { return n + 5; }
static int twice(int n) { return by_file(n) * 2; }
int used_there(int n) { return twice(n) + by_file(n); }
namespace sample {
}
