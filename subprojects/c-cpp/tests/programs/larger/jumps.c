//! runs=1
#include <setjmp.h>
#include <stdio.h>
jmp_buf b;
void f(int n) { longjmp(b, n); }
int main(int argc, char **argv) {
  volatile int k = 0;
  switch (setjmp(b)) { case 0: puts("first"); f(1); case 1: puts("one"); k++; if (k < 3) f(1); break; }
  if (setjmp(b) == 0) f(7); else puts("back");
  if (!setjmp(b)) f(2);
  (void)setjmp(b);
  if (argc > 1) { int r = setjmp(b); printf("%d\n", r); }
}
