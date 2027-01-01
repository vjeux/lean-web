//! runs=1
#include <stdio.h>
#include <threads.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <errno.h>
atomic_int counter; int plain; mtx_t m; cnd_t c; int ready; thread_local int own = 7; once_flag once = ONCE_FLAG_INIT; tss_t key;
void first(void) { puts("once"); }
void gone(void *p) { printf("destroyed %d\n", *(int *)p); free(p); }
int work(void *arg) {
  int n = *(int *)arg;
  call_once(&once, first);
  for (int i = 0; i < 100; i++) { counter++; atomic_fetch_add_explicit(&counter, 1, memory_order_relaxed); }
  for (int i = 0; i < 50; i++) { mtx_lock(&m); plain++; mtx_unlock(&m); }
  own += n; errno = n;
  int *p = malloc(sizeof *p); *p = n; tss_set(key, p);
  mtx_lock(&m); while (!ready) cnd_wait(&c, &m); mtx_unlock(&m);
  return own * 10 + errno;
}
int spin(void *arg) { _Atomic int *f = arg; while (atomic_load_explicit(f, memory_order_acquire) == 0) ; return plain; }
int main(void) {
  mtx_init(&m, mtx_plain); cnd_init(&c); tss_create(&key, gone);
  thrd_t t[3]; int n[3] = {1, 2, 3};
  for (int i = 0; i < 3; i++) if (thrd_create(&t[i], work, &n[i]) != thrd_success) return 1;
  thrd_sleep(&(struct timespec){.tv_nsec = 1000000}, NULL);
  mtx_lock(&m); ready = 1; cnd_broadcast(&c); mtx_unlock(&m);
  for (int i = 0; i < 3; i++) { int r; thrd_join(t[i], &r); printf("result %d\n", r); }
  printf("%d %d %d %d\n", counter, plain, own, errno);
  _Atomic int flag = 0; thrd_t s; thrd_create(&s, spin, &flag); plain = 42; atomic_store_explicit(&flag, 1, memory_order_release); int r; thrd_join(s, &r); printf("%d\n", r);
  int e = 5; _Atomic int x = 4; bool ok = atomic_compare_exchange_strong(&x, &e, 9); printf("%d %d\n", ok, e); ok = atomic_compare_exchange_strong(&x, &e, 9); printf("%d %d %d\n", ok, e, x);
  atomic_flag f = ATOMIC_FLAG_INIT; printf("%d ", atomic_flag_test_and_set(&f)); printf("%d ", atomic_flag_test_and_set(&f)); atomic_flag_clear(&f); printf("%d\n", atomic_flag_test_and_set(&f));
  _Atomic unsigned char u = 250; u += 10; printf("%d %d %d\n", u, atomic_fetch_sub(&u, 5), u); atomic_uint z = 0xf0; atomic_fetch_xor(&z, 0xff); printf("%x\n", z);
  return 0;
}
