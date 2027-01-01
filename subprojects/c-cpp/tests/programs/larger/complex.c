//! runs=1
#include <stdio.h>
#include <complex.h>
#include <math.h>
#define P(f) do { double complex w = f(z); printf("  " #f " %.16g %.16g\n", creal(w), cimag(w)); } while (0)
int main(void) {
  double v[] = {0.0, -0.0, 1.0, -1.0, 0.75, -2.5, 3.0, 1e-3, 700.0, INFINITY, -INFINITY, NAN};
  int n = sizeof v / sizeof *v;
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {
    double complex z = CMPLX(v[i], v[j]);
    printf("%g %g\n", creal(z), cimag(z));
    P(cacos); P(casin); P(catan); P(ccos); P(csin); P(ctan); P(cacosh); P(casinh); P(catanh); P(ccosh); P(csinh); P(ctanh); P(cexp); P(clog); P(csqrt); P(cproj); P(conj);
    printf("  abs %.16g arg %.16g\n", cabs(z), carg(z));
  }
  double complex a = cpow(CMPLX(1, 2), CMPLX(3, -1)), b = cpow(CMPLX(2, 0), CMPLX(0.5, 0)), c = cpow(I, 2);
  printf("%.16g %.16g %.16g %.16g %.16g %.16g\n", creal(a), cimag(a), creal(b), cimag(b), creal(c), cimag(c));
  double complex p = (1 + 2 * I) * (3 - I), q = p / (1 + I);
  printf("%g %g %g %g\n", creal(p), cimag(p), creal(q), cimag(q));
}
