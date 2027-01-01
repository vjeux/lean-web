//! runs=1
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <ctype.h>
#include <stdint.h>
#include <limits.h>
static int cmp(const void *a, const void *b) { int x = *(const int *)a, y = *(const int *)b; return (x > y) - (x < y); }
int main(int argc, char **argv) {
  printf("hello %d %s %c %5.2f|%-5d|%05d|%x|%#x|%o|%e|%g|%a\n", 42, "world", 'x', 3.14159, 7, 42, 255u, 255u, 8u, 12345.678, 0.0001, 1.0);
  int a[] = {5, 3, 9, 1, 7, 2, 8};
  qsort(a, sizeof a / sizeof *a, sizeof *a, cmp);
  for (size_t i = 0; i < sizeof a / sizeof *a; i++) printf("%d ", a[i]);
  puts("");
  int key = 7; int *p = bsearch(&key, a, 7, sizeof(int), cmp);
  printf("found at %td\n", p - a);
  char buf[20]; snprintf(buf, sizeof buf, "%s-%ld", "abc", -123456789L); puts(buf);
  char *q = malloc(10); strcpy(q, "xyz"); strcat(q, "123"); printf("%zu %s\n", strlen(q), q); free(q);
  printf("%ld %d\n", strtol("  -0x1fz", 0, 16), atoi("99"));
  printf("%.17g %.3Lf\n", strtod("0.1", 0), 2.5L);
  printf("%d %d %d\n", INT_MAX, INT_MIN, (int)sizeof(intmax_t));
  int x, y; char w[10]; printf("%d ", sscanf("12 34 foo", "%d %d %9s", &x, &y, w)); printf("%d %d %s\n", x, y, w);
  return 3;
}
