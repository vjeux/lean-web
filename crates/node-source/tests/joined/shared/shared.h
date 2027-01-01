#include <stddef.h>
namespace sample {
// A class whose functions stand in different files, and one of which nobody gives a body.
struct Shape {
  int id;
  explicit Shape(int i);
  virtual ~Shape();
  virtual int area() const = 0;
  virtual int sides() const { return 0; }
  virtual const char* name() const;
  int twice() const { return 2 * area(); }
};
struct Second { long tag = 7; virtual int other() const { return 70; } virtual ~Second() {} };
struct Square : Shape {
  int side;
  Square(int i, int s);
  int area() const override;
  int sides() const override { return 4; }
  const char* name() const override;
};
struct Both : Second, Square {
  Both(int s);
  int other() const override;
  int area() const override;
};
Shape* make(int kind, int size);
int ask(const Shape* s);
extern int counter;
extern int started;
extern const char* const greeting;
int bump();
inline int next_number() { static int n = 10; return ++n; }
template <typename T> struct Box { T value; static int made; Box(T v) : value(v) { made += 1; } T get() const { return value; } };
template <typename T> int Box<T>::made = 0;
template <typename T> T larger(T a, T b) { return a < b ? b : a; }
typedef int (*Step)(int);
Step step_of(int which);
int run(Step s, int n);
int boxes_there(int v);
int log_of_ends();
void note(int n);
struct Noted { int n; Noted(int m) : n(m) { note(m); } ~Noted() { note(-n); } };
int own_name_here();
int own_name_there();
int length_there(const char* s);
const void* text_there();
int struct_of_own_there();
inline int shared_static(int by) { struct Kept { int v; Kept(int x) : v(x) { note(x); } }; static Kept k(by); k.v += 1; return k.v; }
int shared_static_there(int by);
extern int table[4];
}
int used_there(int n);
