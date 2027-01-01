//! runs=1
#include <stdio.h>
#include <math.h>
#include <float.h>
#include <limits.h>
#include <errno.h>
int main(void) {
  double xs[] = {0.0, -0.0, 0.1, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.7, 10.0, 25.0, 30.5, 100.0, 170.5, 171.7, -0.3, -1.0, -1.5, -2.5, -10.25, -30.0, 1e-5, 1e-20, 1e-310, 1e300, INFINITY, -INFINITY, NAN};
  for (int i = 0; i < (int)(sizeof xs / sizeof *xs); i++) {
    double x = xs[i];
    printf("%g: erf %.17g erfc %.17g tgamma %.17g lgamma %.17g\n", x, erf(x), erfc(x), tgamma(x), lgamma(x));
    printf("  ceil %g floor %g trunc %g round %g rint %g roundeven %g logb %g sqrt %.17g\n", ceil(x), floor(x), trunc(x), round(x), rint(x), roundeven(x), logb(x), sqrt(x));
    int e; double f; double m = frexp(x, &e); if (isfinite(x)) printf("  frexp %g %d ", m, e); m = modf(x, &f); printf("modf %g %g\n", m, f);
    printf("  sinh %.17g cosh %.17g tanh %.17g exp %.17g expm1 %.17g log1p %.17g\n", sinh(x), cosh(x), tanh(x), exp(x), expm1(x), log1p(x));
    printf("  class %d %d %d %d\n", fpclassify(x), !!isnan(x), !!signbit(x), !!isnormal(x));
    errno = 0; double l = log(x); printf("  log %.17g errno %d\n", l, errno);
  }
  printf("%.17g %.17g %.17g %.17g\n", pow(2, 0.5), pow(-8, 1.0/3), pow(1e200, 2), pow(2, -1080));
  printf("%.17g %.17g %.17g\n", hypot(3, 4), hypot(1e300, 1e300), cbrt(27));
  printf("%g %g %g\n", fmod(5.5, 2), remainder(5.5, 2), fmod(-5.5, 2));
  int q; double r = remquo(29.5, 2, &q); printf("%g %d\n", r, q);
  printf("%g %g %g %g\n", fmax(1, NAN), fmin(1, 2), fdim(5, 3), fma(2, 3, 4));
  printf("%.17g %.17g %.17g\n", nextafter(1, 2), nextafter(0, 1), nextafter(DBL_MAX, INFINITY));
  printf("%ld %ld %lld\n", lrint(2.5), lround(2.5), llrint(-3.7));
  printf("%La %.20Lg\n", sinl(1.0L), expl(1.0L));
  printf("%.9g %.9g\n", sinf(1.0f), powf(3.0f, 0.5f));
  printf("%.17g %.17g\n", ldexp(1, -1074), scalbn(1.5, 1023));
  printf("%d %d %d\n", ilogb(8), ilogb(0.1), ilogb(1e-310));
  printf("%d %d %d\n", isless(1.0, 2.0), isunordered(1.0, NAN), isgreaterequal(2.0, 2.0));
  return 0;
}
