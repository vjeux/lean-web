// What `...` is, and what is printed: each function is asked by its name.
#include <stdarg.h>
#include <stdio.h>
#include <string.h>

namespace sample {

int sum(int n, ...) { va_list ap; va_start(ap, n); int r = 0; for (int i = 0; i < n; i++) r = r * 10 + va_arg(ap, int); va_end(ap); return r; }
int sum_of_three() { return sum(3, 1, 2, 3); }
int sum_of_none() { return sum(0); }
double mixed(const char* form, ...) {
  va_list ap; va_start(ap, form); double r = 0;
  for (; *form; form++) switch (*form) { case 'd': r += va_arg(ap, int); break; case 'l': r += va_arg(ap, long); break; case 'f': r += va_arg(ap, double); break; case 's': r += strlen(va_arg(ap, const char*)); break; }
  va_end(ap); return r;
}
double all_kinds() { return mixed("dlfs", 1, 20L, 0.5, "abc"); }
int twice(int n, ...) { va_list a, b; va_start(a, n); va_copy(b, a); int x = va_arg(a, int); int y = va_arg(b, int); va_end(b); va_end(a); return x * 10 + y; }
int copied_list() { return twice(1, 7, 8); }
unsigned long hash(const char* p, int n) { unsigned long h = 5381; for (int i = 0; i < n; i++) h = h * 33 + (unsigned char)p[i]; return h; }
template <typename... A> unsigned long shown(const char* form, A... a) { char b[80]; memset(b, 1, sizeof b); int n = snprintf(b, sizeof b, form, a...); return hash(b, sizeof b) * 1000 + n; }
unsigned long plain() { return shown("abc"); }
unsigned long percent() { return shown("%d%% of %u", 40, 7u); }
unsigned long negative() { return shown("%d %i", -40, -2147483647 - 1); }
unsigned long wide() { return shown("[%5d] [%-5d] [%05d] [%+d] [% d]", 42, 42, -42, 42, 42); }
unsigned long exact_digits() { return shown("[%.3d] [%8.3d] [%-8.3d] [%08.3d] [%.0d]", 7, 7, 7, 7, 0); }
unsigned long hexadecimal() { return shown("%x %X %#x %#x %04x %08lx", 0xabcu, 0xabcu, 0xabcu, 0u, 0x1fu, 0xdeadbeefUL); }
unsigned long sizes() { return shown("%hhd %hd %ld %lld %zu %hhu %hu", 300, 70000, -5000000000L, 5000000000LL, sizeof(int), 300, 70000); }
unsigned long letters() { return shown("%c%c%3c%-3c|", 'a', 'b', 'c', 'd'); }
unsigned long texts() { return shown("%s [%6s] [%-6s] [%.2s] [%6.2s]", "one", "two", "three", "four", "five"); }
unsigned long stars() { return shown("[%*d] [%*d] [%.*s] [%.*s]", 5, 42, -5, 42, 2, "abc", -1, "abc"); }
unsigned long not_ended() { char a[3] = {'x', 'y', 'z'}; return shown("%.3s", a); }
unsigned long no_text() { return shown("%s %.3s|", (const char*)nullptr, (const char*)nullptr); }
unsigned long fractions() { return shown("%f %.2f %.0f %.0f %.0f %.1f", 1.5, 2.675, 0.5, 1.5, 2.5, 0.25); }
unsigned long small_fractions() { return shown("%.3f %.10f %5.1f %-7.2f| %07.2f %+.1f", 0.0005, 1e-7, 3.14159, -2.5, -2.5, 0.0); }
unsigned long large_fractions() { return shown("%.0f %.2f", 1e22, 123456789012345680.0); }
unsigned long negative_zero() { return shown("%.1f %.0f", -0.0, -0.4); }
int cut_off() { char b[4] = {1, 1, 1, 1}; int n = snprintf(b, sizeof b, "%d", 123456); return n * 1000 + b[2] * 10 + b[3]; }
int only_counted() { return snprintf(nullptr, 0, "%s:%d", "host", 8080); }
int one_byte() { char b[2] = {9, 9}; int n = snprintf(b, 1, "abc"); return n * 100 + b[0] * 10 + b[1]; }
int through(char* b, size_t n, const char* form, ...) { va_list ap; va_start(ap, form); int r = vsnprintf(b, n, form, ap); va_end(ap); return r; }
unsigned long through_a_list() { char b[40]; int n = through(b, sizeof b, "%s-%ld", "x", 77L); return hash(b, n + 1); }

}
