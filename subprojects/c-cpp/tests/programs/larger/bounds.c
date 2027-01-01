//! runs=1 whole
#define __STDC_WANT_LIB_EXT1__ 1
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <wchar.h>
void handler(const char *restrict msg, void *restrict p, errno_t e) { printf("[%s %d]\n", msg, e); }
int cmp(const void *a, const void *b, void *c) { int *n = c; ++*n; return *(const int *)a - *(const int *)b; }
int main(void) {
  set_constraint_handler_s(handler);
  char a[8]; printf("%d ", strcpy_s(a, sizeof a, "hello")); puts(a);
  printf("%d ", strcpy_s(a, sizeof a, "hello there")); printf("<%s>\n", a);
  strcpy_s(a, 8, "ab"); printf("%d %s\n", strcat_s(a, 8, "cde"), a); printf("%d <%s>\n", strcat_s(a, 8, "cdef"), a);
  printf("%d %s\n", strncpy_s(a, 8, "abcdefghijk", 3), a); printf("%d\n", memcpy_s(a, 8, "xy", 9)); printf("%d\n", a[0]);
  char t[] = "a,b;;c"; char *p; rsize_t n = sizeof t; for (char *s = strtok_s(t, &n, ",;", &p); s; s = strtok_s(NULL, &n, ",;", &p)) printf("<%s> %zu\n", s, n);
  char b[30]; printf("%d ", sprintf_s(b, 5, "%d", 123456)); printf("%d ", snprintf_s(b, 5, "%d", 123456)); puts(b); printf("%d\n", printf_s("%s\n", (char *)0)); printf("%d\n", printf_s("%n\n", (int *)0));
  char w[5]; int x; printf("%d ", sscanf_s("word 12", "%s %d", w, (rsize_t)5, &x)); printf("%s %d\n", w, x); printf("%d\n", sscanf_s("words 12", "%s %d", w, (rsize_t)5, &x));
  int v[] = {5, 3, 9, 1}, count = 0; printf("%d\n", qsort_s(v, 4, sizeof *v, cmp, &count)); printf("%d %d %d %d %d\n", v[0], v[1], v[2], v[3], count > 0); int k = 9; int *f = bsearch_s(&k, v, 4, sizeof *v, cmp, &count); printf("%td\n", f - v);
  time_t z = 0; struct tm tm; printf("%d\n", gmtime_s(&z, &tm) == &tm); char c[26]; printf("%d %s", asctime_s(c, 26, &tm), c); printf("%d\n", ctime_s(c, 20, &z));
  strerror_s(b, 10, 2); puts(b); printf("%zu\n", strerrorlen_s(2));
  wchar_t q[4]; size_t r; printf("%d ", mbstowcs_s(&r, q, 4, "abcdef", 3)); printf("%zu %ls\n", r, q); printf("%d %zu\n", mbstowcs_s(&r, q, 4, "abcdef", 4), r);
  printf("%d ", wcstombs_s(&r, b, 4, L"abc", 10)); printf("%zu %s\n", r, b);
  FILE *o; printf("%d %d\n", fopen_s(&o, "/none", "r") != 0, o == NULL);
  set_constraint_handler_s(NULL); strcpy_s(NULL, 1, "");
}
