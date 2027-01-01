//! runs=1
#include <math.h>
#include <fenv.h>
#include <stdio.h>
int table[3] = {1, 2, 3}; int counter;
int plain(int x) [[unsequenced]] { return x * 2; }
int sum(const int *restrict p) [[unsequenced]] { return p[0] + p[1] + p[2]; }
void fill(int *restrict p, int v) [[reproducible]] { for (int i = 0; i < 3; i++) p[i] = v; }
int keeps(void) [[reproducible]] { static int n; n = 5; return n; }
int counts(void) [[reproducible]] { static int n; return ++n; }
int reads(void) [[unsequenced]] { return counter; }
void writes(void) [[reproducible]] { counter = 3; }
int adds(int *p) [[reproducible]] { return ++*p; }
int prints(void) [[reproducible]] { puts("x"); return 0; }
double norm(const double v[static 3]) [[reproducible]] { extern typeof(hypot) [[unsequenced]] hypot; return hypot(v[2], hypot(v[1], v[0])); }
int main(int argc, char **argv) {
  double x[3] = {3, 4, 12}; int b[3]; fill(b, 4);
  printf("%d %d %d %d %g\n", plain(4), sum(table), b[1], keeps(), norm(x));
  switch (argc) {
  case 2: counts(); break;
  case 3: reads(); counter = 7; reads(); break;
  case 4: writes(); break;
  case 5: adds(&counter); break;
  case 6: prints(); break;
  case 7: { extern typeof(sqrt) [[unsequenced]] sqrt; sqrt(-1); break; }
  }
  puts("end");
}
