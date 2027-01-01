# Two fences between a store and a load keep nothing in order in C23

**Clause**: ISO/IEC 9899:2024 (C23) 7.17.3.1, paragraphs 9 to 11, with paragraph 6; in the other language ISO/IEC 14882:2024 (C++23) [atomics.order], paragraph 4. Both are cited by their numbers only.

**What the text says.** Paragraph 6 puts the operations with `memory_order_seq_cst` into one order, and says what a load that is one of them can read. The paragraphs 9 to 11 add what fences with `memory_order_seq_cst` do: for a fence in front of a load that is ordered behind a store, for a store in front of a fence that is ordered before a load, and for two stores with fences between them. There is none for a store in front of one fence and a load behind another one.

**The problem.** Of two threads each stores into an object of its own, comes to such a fence, and loads the object of the other one, all with `memory_order_relaxed`. By the letter both loads can read the value from before. In C++23 that is no execution: its paragraph 4 has the case as its last one. C17 had it too, in 7.17.3p11, so that C23 has lost it where the paragraphs were written anew.

## A program

```c
#include <stdatomic.h>
#include <threads.h>
atomic_int x, y;
int a, b;
int f(void *p) { atomic_store_explicit(&x, 1, memory_order_relaxed); atomic_thread_fence(memory_order_seq_cst); a = atomic_load_explicit(&y, memory_order_relaxed); return 0; }
int g(void *p) { atomic_store_explicit(&y, 1, memory_order_relaxed); atomic_thread_fence(memory_order_seq_cst); b = atomic_load_explicit(&x, memory_order_relaxed); return 0; }
```

C23 by its letter: `a` and `b` can both be 0. C++23: they can't.

**What compilers do.** Not run. On x86-64 a fence of this kind is an instruction that both languages have alike, and nobody builds another one for C.

**What the transcription does.** `Atomics` has the rules of both languages, `.c` and `.cpp`, and a run in C can have both zeros.

**Known elsewhere.** Not searched yet. We did not report it.
