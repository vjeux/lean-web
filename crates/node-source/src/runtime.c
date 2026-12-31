// The compiled library beside the Lean: it does the calls of a script and says what can be seen of each. The memory of the script and of `malloc` is a
// region of its own, in which every read and write of the library is looked at, so that a call that C++ gives no meaning says so.
#include <setjmp.h>
#include <signal.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef void (*Call)(const unsigned long *, unsigned long *);
extern const Call calls[];
extern void addresses(void **, void **, void **);

#define REGION (64UL << 20)
// The room between two objects: more than any structure has, so that a place outside of one isn't in the next one.
#define GAP 4096
#define MOST_BYTES (1UL << 20)
#define MOST_CALLS 4096
#define MOST_GIVEN 1024
#define MOST_OBJECTS 65536

static unsigned char *region, *shadow;
static size_t used;
static struct object { size_t at, size; int alive; long label; } objects[MOST_OBJECTS];
static int object_count;
static void *of_calls[MOST_CALLS], *of_given[MOST_GIVEN], **of_variables;
static int call_count, given_count, variable_count;
static sigjmp_buf back;
static int is_inside;
static char why[128];

static void leave(const char *reason, const void *at) {
  if (!is_inside) return;
  is_inside = 0;
  snprintf(why, sizeof why, "%s", reason);
  (void)at;
  siglongjmp(back, 1);
}

// 0: nothing is there, 1: room that nobody has written, 2: written, 3: given back.
// The variables and texts of the library, by their places.
static struct global { const unsigned char *at; size_t size; } globals[65536];
static int global_count;
struct asan_global { const void *at; size_t size, with_room; const void *name, *module; unsigned long has_begin, where, odr; };
static int by_place(const void *a, const void *b) { const struct global *p = a, *q = b; return p->at < q->at ? -1 : p->at > q->at; }
void __asan_register_globals(struct asan_global *g, size_t n) {
  for (size_t i = 0; i < n && global_count < 65536; i++) globals[global_count++] = (struct global){g[i].at, g[i].size};
}
void __asan_unregister_globals(struct asan_global *g, size_t n) { (void)g; (void)n; }
void __asan_before_dynamic_init(const void *m) { (void)m; }
void __asan_after_dynamic_init(void) {}
// The one that begins at a place or before it.
static const struct global *global_of(const unsigned char *at) {
  int lo = 0, hi = global_count - 1, best = -1;
  while (lo <= hi) { int m = (lo + hi) / 2; if (globals[m].at <= at) { best = m; lo = m + 1; } else hi = m - 1; }
  return best >= 0 ? &globals[best] : 0;
}
extern char __executable_start, _end;
static int is_place(unsigned long v) {
  return (v >= (unsigned long)region && v < (unsigned long)region + REGION) || (v >= (unsigned long)&__executable_start && v < (unsigned long)&_end) || v >> 40 == 0x7f;
}

static void look(const void *p, size_t n, int is_write) {
  if (!is_inside) return;
  const unsigned char *at = p;
  if (at < region || at >= region + REGION) {
    if (at < (unsigned char *)&__executable_start || at >= (unsigned char *)&_end) return;
    const struct global *g = global_of(at);
    if (g && at + n > g->at + g->size) leave("outside of an object", p);
    if (!is_write && n < 8 && g && ((at - g->at) & ~7) + 8 <= g->size) {
      unsigned long whole;
      memcpy(&whole, g->at + ((at - g->at) & ~7), 8);
      if (is_place(whole) && g->size >= 8 && ((unsigned long)g->at & 7) == 0) leave("a number from the bytes of a pointer", p);
    }
    return;
  }
  size_t k = (size_t)(at - region);
  if (!is_write && n < 8 && shadow[k] == 2) {
    // A part of a pointer is no number that anybody knows.
    unsigned long whole;
    memcpy(&whole, region + (k & ~(size_t)7), 8);
    if (is_place(whole) && shadow[k & ~(size_t)7] == 2) leave("a number from the bytes of a pointer", p);
  }
  for (size_t i = 0; i < n; i++) {
    unsigned char s = shadow[k + i];
    if (s == 0) leave("outside of an object", p);
    if (s == 3) leave("an object that has ended", p);
    if (is_write) shadow[k + i] = 2; else if (s == 1) leave("never written", p);
  }
}

static void *make(size_t n, int state) {
  size_t at = used + GAP;
  at = (at + 15) & ~(size_t)15;
  if (n > MOST_BYTES || at + n + GAP > REGION || object_count >= MOST_OBJECTS) leave("no more memory", 0);
  used = at + n;
  objects[object_count++] = (struct object){at, n, 1, -1};
  memset(shadow + at, state, n);
  return region + at;
}

static int which(const void *p) {
  const unsigned char *at = p;
  if (at < region || at >= region + REGION) return -1;
  size_t k = (size_t)(at - region);
  int lo = 0, hi = object_count - 1, best = -1;
  while (lo <= hi) { int m = (lo + hi) / 2; if (objects[m].at <= k) { best = m; lo = m + 1; } else hi = m - 1; }
  return best >= 0 && k <= objects[best].at + objects[best].size ? best : -1;
}

// What the library calls instead of C's own functions.
void *x_malloc(size_t n) { return n >> 47 ? 0 : make(n, 1); }
void *x_calloc(size_t n, size_t m) {
  size_t all;
  if (__builtin_mul_overflow(n, m, &all) || all >> 47) return 0;
  void *p = make(all, 2);
  memset(p, 0, all);
  return p;
}
void x_free(void *p) {
  if (!p) return;
  int i = which(p);
  if (i < 0 || !objects[i].alive || region + objects[i].at != p) { leave("memory that was given back already", p); return; }
  objects[i].alive = 0;
  memset(shadow + objects[i].at, 3, objects[i].size);
}
void *x_realloc(void *p, size_t n) {
  if (p && !n) { x_free(p); return 0; }
  if (n >> 47) return 0;
  void *q = make(n, 1);
  if (!p) return q;
  int i = which(p);
  if (i < 0 || !objects[i].alive) { leave("memory that was given back already", p); return 0; }
  size_t m = objects[i].size < n ? objects[i].size : n;
  memcpy(q, p, m);
  memcpy(shadow + ((unsigned char *)q - region), shadow + objects[i].at, m);
  x_free(p);
  return q;
}
static void looked(const void *p, size_t n, int is_write) { if (n) look(p, n, is_write); }
// What nobody has written can be copied, and stays so.
void *x_memcpy(void *a, const void *b, size_t n) {
  if (!n) return a;
  const unsigned char *from = b; unsigned char *to = a;
  int of = from >= region && from < region + REGION, into = to >= region && to < region + REGION;
  if (is_inside && of) for (size_t i = 0; i < n; i++) { unsigned char s = shadow[(size_t)(from - region) + i]; if (s == 0 || s == 3) leave(s ? "an object that has ended" : "outside of an object", b); }
  looked(a, n, 1);
  if (of && into) memmove(shadow + (to - region), shadow + (from - region), n);
  return memmove(a, b, n);
}
void *x_memmove(void *a, const void *b, size_t n) { return x_memcpy(a, b, n); }
void *x_memset(void *a, int c, size_t n) { looked(a, n, 1); return memset(a, c, n); }
extern void compared(const void *a, const void *b, size_t n);
int x_memcmp(const void *a, const void *b, size_t n) {
  looked(a, n, 0); looked(b, n, 0); compared(a, b, n);
  int c = memcmp(a, b, n); return c < 0 ? -1 : c > 0;
}
size_t x_strlen(const char *a) { size_t n = 0; for (;; n++) { look(a + n, 1, 0); if (!a[n]) return n; } }
int x_strncmp(const char *a, const char *b, size_t n) {
  for (size_t i = 0; i < n; i++) { look(a + i, 1, 0); look(b + i, 1, 0); compared(a + i, b + i, 1); if (a[i] != b[i]) return (unsigned char)a[i] < (unsigned char)b[i] ? -1 : 1; if (!a[i]) return 0; }
  return 0;
}
int x_strcmp(const char *a, const char *b) { return x_strncmp(a, b, (size_t)-1); }
void *x_memchr(const void *a, int c, size_t n) { looked(a, n, 0); return (void *)memchr(a, c, n); }
char *x_strchr(const char *a, int c) { size_t n = x_strlen(a); return (char *)memchr(a, c, n + 1); }
char *x_strrchr(const char *a, int c) { x_strlen(a); return (char *)strrchr(a, c); }
char *x_strcpy(char *a, const char *b) { return x_memcpy(a, b, x_strlen(b) + 1); }
int x_vsnprintf(char *a, size_t n, const char *format, va_list list) {
  int r = vsnprintf(a, n, format, list);
  if (r >= 0 && n) { char *b = a; size_t m = (size_t)r + 1 < n ? (size_t)r + 1 : n; looked(b, m, 1); }
  return r;
}
int x_snprintf(char *a, size_t n, const char *format, ...) {
  va_list list;
  va_start(list, format);
  int r = x_vsnprintf(a, n, format, list);
  va_end(list);
  return r;
}

#define ACCESS(n) \
  void __asan_load##n##_noabort(uintptr_t p) { look((void *)p, n, 0); } \
  void __asan_store##n##_noabort(uintptr_t p) { look((void *)p, n, 1); }
ACCESS(1) ACCESS(2) ACCESS(4) ACCESS(8) ACCESS(16)
void __asan_loadN_noabort(uintptr_t p, size_t n) { look((void *)p, n, 0); }
void __asan_storeN_noabort(uintptr_t p, size_t n) { look((void *)p, n, 1); }
void *__asan_memcpy(void *a, const void *b, size_t n) { return x_memcpy(a, b, n); }
void *__asan_memmove(void *a, const void *b, size_t n) { return x_memcpy(a, b, n); }
void *__asan_memset(void *a, int c, size_t n) { return x_memset(a, c, n); }
void __asan_handle_no_return(void) {}
void __asan_alloca_poison(uintptr_t a, size_t n) { (void)a; (void)n; }
void __asan_allocas_unpoison(uintptr_t a, uintptr_t b) { (void)a; (void)b; }

// Pointers into two objects have no distance.
void __sanitizer_ptr_sub(const void *a, const void *b) {
  if (!is_inside || a == b) return;
  const unsigned char *p = a, *q = b;
  int of = p >= region && p < region + REGION, to = q >= region && q < region + REGION;
  if (of != to || (of && which(p) != which(q))) leave("the distance of pointers into two objects", a);
}
void __sanitizer_ptr_cmp(const void *a, const void *b) { (void)a; (void)b; }

// Which lines were reached.
static uint32_t guards;
static unsigned char *hit;
static uint32_t *fresh;
static uint32_t fresh_count;
static const uintptr_t *pcs;
void __sanitizer_cov_trace_pc_guard_init(uint32_t *a, uint32_t *b) { if (a == b || *a) return; for (uint32_t *p = a; p < b; p++) *p = ++guards; }
void __sanitizer_cov_pcs_init(const uintptr_t *a, const uintptr_t *b) { (void)b; pcs = a; }
// How often a call may come to a place: the Lean does the same steps, and more slowly.
#define MOST_STEPS 300000
static uint32_t steps;
void __sanitizer_cov_trace_pc_guard(uint32_t *g) {
  if (!is_inside || !hit) return;
  if (++steps > MOST_STEPS) leave("too long", 0);
  if (hit[*g]) return;
  hit[*g] = 1;
  fresh[fresh_count++] = *g;
}
void __sanitizer_cov_trace_pc_indir(uintptr_t p) { (void)p; }

// Which numbers the library compares, so that the next script can have them.
#define SEEN 512
static struct { uint64_t a, b; uint8_t n; } seen[SEEN];
static uint32_t seen_count;
static void saw(uint64_t a, uint64_t b, int n) { if (is_inside && a != b) { uint32_t i = seen_count++ % SEEN; seen[i].a = a; seen[i].b = b; seen[i].n = (uint8_t)n; } }
void __sanitizer_cov_trace_cmp1(uint8_t a, uint8_t b) { saw(a, b, 1); }
void __sanitizer_cov_trace_cmp2(uint16_t a, uint16_t b) { saw(a, b, 2); }
void __sanitizer_cov_trace_cmp4(uint32_t a, uint32_t b) { saw(a, b, 4); }
void __sanitizer_cov_trace_cmp8(uint64_t a, uint64_t b) { saw(a, b, 8); }
void __sanitizer_cov_trace_const_cmp1(uint8_t a, uint8_t b) { saw(a, b, 1); }
void __sanitizer_cov_trace_const_cmp2(uint16_t a, uint16_t b) { saw(a, b, 2); }
void __sanitizer_cov_trace_const_cmp4(uint32_t a, uint32_t b) { saw(a, b, 4); }
void __sanitizer_cov_trace_const_cmp8(uint64_t a, uint64_t b) { saw(a, b, 8); }
void __sanitizer_cov_trace_switch(uint64_t v, uint64_t *cases) { for (uint64_t i = 0; i < cases[0]; i++) if (i < 24 || cases[2 + i] == v) saw(cases[2 + i], v, (int)(cases[1] / 8)); }
void __sanitizer_cov_trace_div4(uint32_t v) { (void)v; }
void __sanitizer_cov_trace_div8(uint64_t v) { (void)v; }
void __sanitizer_cov_trace_gep(uintptr_t v) { (void)v; }
static struct { unsigned char a[32], b[32]; uint8_t n; } texts[64];
static uint32_t text_count;
void compared(const void *a, const void *b, size_t n) {
  if (!is_inside || n == 0 || memcmp(a, b, n) == 0) return;
  uint32_t i = text_count++ % 64; size_t m = n > 32 ? 32 : n;
  memcpy(texts[i].a, a, m); memcpy(texts[i].b, b, m); texts[i].n = (uint8_t)m;
}

// Functions that others give: they write down that they were called, and give the next answer.
static unsigned long answers[256], asked_with[1024][14];
static unsigned char is_pointer[256];
static uint32_t answer_count, asked_count;
// What a function that others give writes: at the place that its argument `at` is, at most `most` bytes, or as many as the argument `most` says.
static struct write { uint32_t at, by_argument, most, n; unsigned char bytes[512]; } writes[256][2];
static uint32_t write_count[256];
// Functions of others that get a place for bytes and how many.
static struct { void *f; int at; } filled[MOST_GIVEN];
static int filled_count;
void is_filled(void *f, int at) { filled[filled_count].f = f; filled[filled_count++].at = at; }
static const unsigned char *top_of_stack;
unsigned long asked(void *f, const unsigned long *a, unsigned long n) {
  uint32_t i = asked_count++;
  if (i < 1024) { asked_with[i][0] = n; asked_with[i][1] = (unsigned long)f; for (unsigned long k = 0; k < n && k < 12; k++) asked_with[i][k + 2] = a[k]; }
  if (i > 100000) leave("too many calls of others", 0);
  for (int k = 0; k < filled_count; k++) if (filled[k].f == f) {
    unsigned char *p = (unsigned char *)a[filled[k].at];
    size_t m = a[filled[k].at + 1] < 512 ? a[filled[k].at + 1] : 512;
    if (p >= region && p < region + REGION) {
      int ok = 1;
      for (size_t j = 0; ok && j < m; j++) { unsigned char s = shadow[(size_t)(p - region) + j]; ok = s == 1 || s == 2; }
      if (ok && m) { memset(p, 0, m); memset(shadow + (p - region), 2, m); }
    } else if (p > (unsigned char *)__builtin_frame_address(0) && p < top_of_stack) memset(p, 0, m);
  }
  for (uint32_t k = 0; i < answer_count && i < 256 && k < write_count[i]; k++) {
    const struct write *w = &writes[i][k];
    if (w->at >= n || (w->by_argument && w->most >= n)) continue;
    // The place of something says no size.
    unsigned long most = w->by_argument ? (is_place(a[w->most]) ? 0 : a[w->most]) : w->most;
    size_t m = w->n < most ? w->n : most;
    unsigned char *p = (unsigned char *)a[w->at];
    if (p >= region && p < region + REGION) {
      int ok = 1;
      for (size_t j = 0; ok && j < m; j++) { unsigned char s = shadow[(size_t)(p - region) + j]; ok = s == 1 || s == 2; }
      if (ok && m) { memcpy(p, w->bytes, m); memset(shadow + (p - region), 2, m); }
    } else if (p > (unsigned char *)__builtin_frame_address(0) && p < top_of_stack) memcpy(p, w->bytes, m);
  }
  return i < answer_count && i < 256 ? answers[i] : 0;
}
// The same for a function that gives a number: a pointer is none.
unsigned long asked_number(void *f, const unsigned long *a, unsigned long n) {
  uint32_t i = asked_count;
  unsigned long v = asked(f, a, n);
  return i < 256 && is_pointer[i] ? 0 : v;
}

static void caught(int s) {
  if (!is_inside) _exit(99);
  is_inside = 0;
  snprintf(why, sizeof why, "%s", s == SIGILL || s == SIGTRAP ? "no meaning" : s == SIGALRM ? "too long" : s == SIGABRT ? "abort" : s == SIGFPE ? "a division by zero" : "outside of an object");
  siglongjmp(back, 1);
}

static void put(const void *p, size_t n) { fwrite(p, 1, n, stdout); }
static void put32(uint32_t v) { put(&v, 4); }
static void put64(uint64_t v) { put(&v, 8); }
static uint32_t get32(void) { uint32_t v = 0; if (fread(&v, 4, 1, stdin) != 1) _exit(0); return v; }
static uint64_t get64(void) { uint64_t v = 0; if (fread(&v, 8, 1, stdin) != 1) _exit(0); return v; }

static size_t *variable_sizes;

// The pointer at a place, when the place can be read.
static unsigned long loaded(unsigned long p) {
  unsigned char *at = (unsigned char *)p;
  int ok = at >= region && at + 8 <= region + REGION;
  for (int i = 0; ok && i < 8; i++) ok = shadow[(size_t)(at - region) + (size_t)i] == 2;
  for (int i = 0; !ok && i < variable_count; i++) ok = of_variables[i] && at >= (unsigned char *)of_variables[i] && at + 8 <= (unsigned char *)of_variables[i] + variable_sizes[i];
  unsigned long v = 0;
  if (ok) memcpy(&v, at, 8);
  return v;
}

// A value of the script. 0: a number; 2: a function that others give; 3: a function of the library; 4: a place: an address, and how many bytes further, then the
// pointer that is there and how many bytes further, and so on.
static uint32_t last_kind;
static unsigned long value(void) {
  uint32_t kind = last_kind = get32();
  uint64_t v = get64();
  switch (kind) {
    case 2: return (unsigned long)of_given[v];
    case 3: return (unsigned long)of_calls[v];
    case 4: {
      uint32_t n = get32();
      unsigned long p = v;
      for (uint32_t i = 0; i < n; i++) { uint32_t k = get32(); if (i) p = loaded(p); if (p) p += k; }
      if (get32()) p = loaded(p);
      return p;
    }
    default: return (unsigned long)v;
  }
}

static unsigned char **before_variables;

int main(void) {
  static unsigned char out[1 << 20];
  top_of_stack = __builtin_frame_address(0);
  setvbuf(stdout, (char *)out, _IOFBF, sizeof out);
  region = mmap((void *)0x100000000000UL, REGION, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  shadow = mmap(0, REGION, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (region == MAP_FAILED || shadow == MAP_FAILED) return 3;
  hit = calloc(guards + 2, 1); fresh = calloc(guards + 2, 4);
  static stack_t stack; stack.ss_sp = malloc(1 << 16); stack.ss_size = 1 << 16; sigaltstack(&stack, 0);
  struct sigaction act; memset(&act, 0, sizeof act); act.sa_handler = caught; act.sa_flags = SA_ONSTACK | SA_NODEFER;
  sigaction(SIGSEGV, &act, 0); sigaction(SIGBUS, &act, 0); sigaction(SIGILL, &act, 0); sigaction(SIGTRAP, &act, 0); sigaction(SIGFPE, &act, 0); sigaction(SIGABRT, &act, 0); sigaction(SIGALRM, &act, 0);
  qsort(globals, (size_t)global_count, sizeof *globals, by_place);
  call_count = (int)get32(); given_count = (int)get32(); variable_count = (int)get32();
  of_variables = calloc((size_t)variable_count + 1, sizeof(void *));
  before_variables = calloc((size_t)variable_count + 1, sizeof(void *)); variable_sizes = calloc((size_t)variable_count + 1, sizeof(size_t));
  addresses(of_calls, of_given, of_variables);
  for (int i = 0; i < variable_count; i++) {
    variable_sizes[i] = get32();
    if (of_variables[i] && variable_sizes[i]) { before_variables[i] = malloc(variable_sizes[i]); memcpy(before_variables[i], of_variables[i], variable_sizes[i]); }
  }
  put32(guards); put64((uint64_t)(uintptr_t)&main); put64((uint64_t)(uintptr_t)shadow);
  for (uint32_t i = 0; i < guards; i++) { put64(pcs ? pcs[2 * i] : 0); put64(pcs ? pcs[2 * i + 1] : 0); }
  for (int i = 0; i < call_count; i++) put64((uint64_t)(uintptr_t)of_calls[i]);
  for (int i = 0; i < given_count; i++) put64((uint64_t)(uintptr_t)of_given[i]);
  for (int i = 0; i < variable_count; i++) put64((uint64_t)(uintptr_t)of_variables[i]);
  fflush(stdout);
  size_t high = 0;
  for (;;) {
    uint32_t what = get32();
    switch (what) {
      case 0: {  // a new script
        for (int i = 0; i < object_count; i++) { memset(region + objects[i].at, 0xAA, objects[i].size); memset(shadow + objects[i].at, 0, objects[i].size); }
        used = 0; object_count = 0;
        for (int i = 0; i < variable_count; i++) if (before_variables[i] && memcmp(of_variables[i], before_variables[i], variable_sizes[i])) memcpy(of_variables[i], before_variables[i], variable_sizes[i]);
        break;
      }
      case 1: { size_t n = get64(); void *p = make(n, 2); if (n && fread(p, 1, n, stdin) != n) _exit(0); break; }  // an object with bytes
      case 2: {  // a value at a place
        unsigned long at = value(); uint32_t n = get32(); unsigned long x = value();
        int ok = (unsigned char *)at >= region && (unsigned char *)at + n <= region + REGION;
        for (uint32_t i = 0; ok && i < n; i++) { unsigned char s = shadow[(unsigned char *)at - region + i]; ok = s == 1 || s == 2; }
        if (ok) { memcpy((void *)at, &x, n); memset(shadow + ((unsigned char *)at - region), 2, n); }
        break;
      }
      case 3: {  // a call
        uint32_t f = get32(), n = get32(); unsigned long a[24], r[4] = {0};
        for (uint32_t i = 0; i < n; i++) { unsigned long v = value(); if (i < 24) a[i] = v; }
        answer_count = get32();
        for (uint32_t i = 0; i < answer_count; i++) {
          unsigned long v = value();
          uint32_t j = i < 256 ? i : 255, m = get32();
          answers[j] = v; is_pointer[j] = last_kind != 0; write_count[j] = m < 2 ? m : 2;
          for (uint32_t k = 0; k < m; k++) {
            struct write *w = &writes[j][k < 2 ? k : 1];
            w->at = get32(); w->by_argument = get32(); w->most = get32(); w->n = get32();
            if (w->n > 512 || fread(w->bytes, 1, w->n, stdin) != w->n) _exit(5);
          }
        }
        asked_count = 0; seen_count = 0; text_count = 0; steps = 0;
        int ok = 1;
        if (sigsetjmp(back, 1) == 0) { alarm(2); is_inside = 1; calls[f](a, r); is_inside = 0; } else ok = 0;
        is_inside = 0; alarm(0);
        put32((uint32_t)ok);
        if (!ok) { uint32_t m = (uint32_t)strlen(why); put32(m); put(why, m); }
        put64(r[0]);
        put32(asked_count > 1024 ? 1024 : asked_count);
        for (uint32_t i = 0; i < asked_count && i < 1024; i++) for (int k = 0; k < 14; k++) put64(asked_with[i][k]);
        // What a call without a meaning has reached counts for nothing.
        if (!ok) { for (uint32_t i = 0; i < fresh_count; i++) hit[fresh[i]] = 0; fresh_count = 0; }
        put32(fresh_count); for (uint32_t i = 0; i < fresh_count; i++) put32(fresh[i]);
        fresh_count = 0;
        uint32_t m = seen_count < SEEN ? seen_count : SEEN; put32(m);
        for (uint32_t i = 0; i < m; i++) { put64(seen[i].a); put64(seen[i].b); put32(seen[i].n); }
        m = text_count < 64 ? text_count : 64; put32(m);
        for (uint32_t i = 0; i < m; i++) { put32(texts[i].n); put(texts[i].a, 32); put(texts[i].b, 32); }
        put32((uint32_t)object_count);
        for (int i = 0; i < object_count; i++) { put64(objects[i].at); put64(objects[i].size); put32((uint32_t)objects[i].alive); }
        fflush(stdout);
        break;
      }
      case 4: { put32(1); fflush(stdout); break; }  // everything before is done
      case 7: { memset(hit, 0, guards + 2); break; }  // forget what was reached
      default: _exit(4);
    }
  }
}
