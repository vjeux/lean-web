//! runs=1
#include <stdio.h>
#include <tgmath.h>
#include <stdbit.h>
#include <stdckdint.h>
#include <limits.h>
#define T(x) _Generic((x), int: "int", _Decimal64: "d64", double complex: "double complex", float: "float", _Decimal32: "d32", long double complex: "long complex", double: "double", _Decimal128: "d128", float complex: "float complex", long double: "long", default: "?")
int main(void) {
  float f = 2; double d = 2; long double l = 2; int n = 2; double complex z = CMPLX(1, 2); _Decimal64 e = 2.00DD; _Decimal32 e3 = 3.5DF;
  printf("%s %s %s %s %s %s\n", T(sqrt(f)), T(sqrt(d)), T(sqrt(l)), T(sqrt(n)), T(sqrt(z)), T(fabs(z)));
  printf("%s %s %s %s\n", T(pow(f, n)), T(pow(f, l)), T(exp(e)), T(pow(e3, n)));
  printf("%s %s %s %s\n", T(creal(f)), T(carg(z)), T(fadd(d, d)), T(quantize(e, e3)));
  printf("%g %g %Lg %g\n", sqrt(f), sin(1.0), exp(l), hypot(3, 4.0f));
  printf("%DDf %Df\n", sqrt(2.0DL), e / 3);
  printf("%u %u %u %u\n", stdc_leading_zeros(1u), stdc_count_ones((unsigned char)0xf7), stdc_bit_width(1000ul), stdc_first_trailing_one(8ull));
  printf("%u %lu %d\n", (unsigned)stdc_bit_floor((unsigned short)1000), stdc_bit_ceil(1000ul), stdc_has_single_bit(64u));
  int r; bool o = ckd_add(&r, INT_MAX, 1); printf("%d %d\n", o, r); o = ckd_mul(&r, 1000l, 1000l); printf("%d %d\n", o, r); unsigned char c; o = ckd_sub(&c, 3, 5); printf("%d %d\n", o, c);
}
