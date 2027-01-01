//! runs=1 whole
#define __STDC_WANT_IEC_60559_TYPES_EXT__
#include <stdio.h>
#include <tgmath.h>
#define T(x) printf("%s\n", _Generic((x), double: "double", _Float32: "f32", float: "float", _Float64: "f64", _Float32x: "f32x", _Float64x: "f64x", _Float128: "f128", _Float64x complex: "f64xc", _Float128 complex: "f128c", _Decimal32: "d32", _Decimal64: "d64", default: "other"))
int main(void) {
  int n = 2; float f = 2; double d = 2; long double ld = 2; double complex dc = 2; _Float32x f32x = 2; _Float64 f64 = 2; _Float64x complex f64xc = 2; _Float64x f64x = 2; _Float128 f128 = 2; _Float32 f32 = 2;
  T(cos(f64xc)); T(pow(dc, f128)); T(pow(f64, d)); T(pow(d, f32x)); T(pow(f32, n)); T(pow(f32x, n)); T(fsub(d, ld)); T(dsub(d, f32)); T(f32add(f64x, f64)); T(f32xsqrt(n)); T(f32fma(f32x, n, f32x)); T(f32add(f32, f32)); T(f32xsqrt(f32)); T(f64div(f32x, f32x));
  T(d32add(n, n));
}
