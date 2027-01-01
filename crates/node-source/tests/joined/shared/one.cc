#include "shared.h"
namespace sample {
int counter = 5;
int log_ = 0;
void note(int n) { log_ = log_ * 7 + n; }
int log_of_ends() { return log_; }
static int own_name() { return 1; }
int own_name_here() { return own_name(); }
static int hidden = 3;
namespace { struct Own { int a; virtual int f() { return 11; } }; }
Shape::Shape(int i) : id(i) {}
Shape::~Shape() { note(id); }
const char* Shape::name() const { return "shape"; }
int early = started + 1;
static int plus(int n) { return n + hidden; }
int bump() { hidden += 1; counter += hidden; return counter; }
int table[4] = {1, 2, 3, 4};
}
using namespace sample;
int functions_of_another() { return bump() + own_name_there(); }
int own_names() { return own_name_here() * 10 + own_name_there(); }
int own_classes() { Own o; return o.f() * 100 + struct_of_own_there(); }
int variables() { counter = 40; int a = bump(); counter += 1; return a * 1000 + counter; }
int virtual_calls(int kind) { Shape* s = make(kind, 6); int r = ask(s) + s->area() * 1000; delete s; return r; }
int virtual_names(int kind) { Shape* s = make(kind, 6); const char* n = s->name(); int r = n[0] * 1000 + n[1]; delete s; return r; }
int ends(int kind) { Shape* s = make(kind, 2); delete s; return log_of_ends(); }
int pointers(int which) { return run(step_of(which), 5) + run(plus, 100) * 1000; }
int own_pointer() { Step s = plus; return s(4) + (s == step_of(9)); }
int inline_static() { int a = next_number(); int b = boxes_there(1); return a * 1000 + b + next_number(); }
int templates() { Box<int> b(3); boxes_there(2); return Box<int>::made * 1000 + b.get() + larger(4, 9); }
int texts() { return length_there("four") * 10 + length_there(greeting); }
int text_bytes() { return greeting[1]; }
int before_main() { return started * 100 + early; }
int noted() { { Noted a(3); Noted b(2); } return log_of_ends(); }
int second_base() { Both b(3); Second* s = &b; Shape* p = &b; return s->other() * 1000 + p->twice() + p->sides(); }
int second_base_there() { Both b(3); return ask(&b); }
int shared_statics() { int a = shared_static(4); int b = shared_static_there(9); return a * 100 + b * 10 + log_of_ends(); }
int arrays() { table[2] += 5; return table[2] * 10 + length_there("") + table[3]; }
int variable_like_a_function(int by_file) { int twice = by_file * 2; return twice + used_there(1) * 100; }
static int own_here(int n) { return n + 1; }
int variable_like_its_own(int n) { int r = own_here(n); { int own_here = r * 2; r = own_here + 3; } return r + own_here(0); }
