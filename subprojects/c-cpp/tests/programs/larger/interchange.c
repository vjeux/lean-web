//! runs=1 whole
#define __STDC_WANT_IEC_60559_TYPES_EXT__
#include <stdio.h>
#include <math.h>
#include <float.h>
#include <stdlib.h>
#include <complex.h>
#include <tgmath.h>
int main(void) {
  _Float32 a = 1.5f32; _Float64x b = 2.25f64x; _Float128 c = 0.1f128; _Float16 d = 1.0f16 / 3;
  char s[80];
  strfromf32(s, 80, "%.10g", a); puts(s); strfromf128(s, 80, "%.40g", c); puts(s); strfromf16(s, 80, "%.10g", d); puts(s);
  printf("%d %d %d %d\n", FLT16_MANT_DIG, FLT128_DIG, FLT64X_MAX_EXP, FLT32X_DECIMAL_DIG);
  _Float128 r = sqrtf128(2.0f128); strfromf128(s, 80, "%.36g", r); puts(s);
  r = sin(1.0f128); strfromf128(s, 80, "%.36g", r); puts(s);
  _Float32 n = f32addf64(1.0f64, 0x1p-30f64); strfromf32(s, 80, "%a", n); puts(s);
  unsigned char e[16]; _Decimal64 x = 12345.678DD; encodedecd64(e, &x); for (int i = 0; i < 8; i++) printf("%02x", e[7 - i]); puts("");
  encodebind64(e, &x); for (int i = 0; i < 8; i++) printf("%02x", e[7 - i]); puts(""); _Decimal64 y; decodebind64(&y, e); printf("%d\n", x == y);
  for (int i = 0; i < 1000; i++) { _Decimal32 z = i * 1000 + (999 - i), w; encodedecd32(e, &z); decodedecd32(&w, e); if (z != w) printf("wrong %d\n", i); }
  unsigned char f[20]; c = 1.1f128; encodef128(f, &c); unsigned char g[2]; f16encf128(g, f); printf("%02x%02x\n", g[1], g[0]);
  _Float64 complex z = csqrtf64(-4.0f64); printf("%g\n", (double)cimag(z));
  printf("%d %d\n", _Generic(a + b, _Float64x: 1, default: 0), _Generic(a + 1.0f, _Float32: 1, default: 0));
}
