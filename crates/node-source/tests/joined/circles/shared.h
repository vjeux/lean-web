namespace sample {
// Circles through both files: by name, by an object, by a pointer.
int even(int n);
int odd(int n);
struct Node { Node* next; int v; Node(int v, Node* n) : next(n), v(v) {} virtual int sum(int depth) const; virtual ~Node(); };
struct Loud : Node { using Node::Node; int sum(int depth) const override; };
typedef int (*Fold)(int, int);
struct Entry { const char* name; Fold f; int (*plain)(int); };
extern const Entry entries[3];
int through_table(int i, int n);
int down(Fold f, int n);
int count_down(int n, int by);
// A template that both files fill in with lambdas of their own.
template <typename F> int apply(F f, int n) { static int calls = 0; calls += 1; return f(n) * 10 + calls; }
int lambda_there(int n);
int local_class_there(int n);
template <typename T> struct Holder { T t; virtual T get() const { return t; } virtual ~Holder() {} };
template <typename T> struct Doubled : Holder<T> { T get() const override { return this->t * 2; } };
Holder<int>* holder_there(int v);
long long_holder_there(long v);
// One with a name of C.
extern "C" int plain_c(int n);
extern "C" { extern int c_variable; }
// Begun once, whoever has it.
int begun(int by);
inline int inline_variable = begun(5);
template <typename T> struct Traits { static const int width = sizeof(T); static int seen; };
template <typename T> int Traits<T>::seen = begun(1);
int traits_there();
// A result of another class.
struct Base1 { int a = 1; virtual Base1* self() { return this; } virtual int which() { return 1; } virtual ~Base1() {} };
struct Base2 { int b = 2; virtual Base2* other() { return this; } virtual int kind() { return 2; } virtual ~Base2() {} };
struct Derived : Base1, Base2 { int c = 3; Derived* self() override; Derived* other() override; int which() override; int kind() override; };
Base2* base2_there(Derived* d);
int through_base2_there(Base2* b);
// Members by a pointer.
struct Calc { int k; int plus(int n) { return n + k; } int times(int n); virtual int late(int n) { return n - k; } };
typedef int (Calc::*Member)(int);
struct Calc2 : Calc { int late(int n) override; };
Member member_there(int which);
int call_member_there(Calc* c, Member m, int n);
enum class Color : unsigned char { Red = 1, Blue = 200 };
Color color_there(int n);
struct Big { int a[5]; Big() { for (int i = 0; i < 5; i++) a[i] = i; } };
Big big_there(int n);
int take_big_there(Big b);
int default_there(int a, int b = 7);
int several(int a);
int several(long a);
int several(const char* a);
extern int unset;
extern const int constant_there;
struct Counted { static int alive; Counted() { alive += 1; } Counted(const Counted&) { alive += 10; } ~Counted() { alive -= 1; } };
Counted counted_there();
int counted_by_value_there(Counted c);
}
