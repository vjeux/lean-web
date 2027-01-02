/* What the program of Opus gets before each of its files (RFC 6716, Appendix A, `Makefile`): its version, that it is not part of another program, and that
 * the word `restrict` says nothing. Arrays whose size is known only when the program runs get their place in a memory that the program itself keeps, which
 * is what it does when neither `USE_ALLOCA` nor `VAR_ARRAYS` is defined; the samples are the same. That memory has to be larger than `arch.h` has it by
 * itself: 120 ms of two channels take 46,080 bytes, and those of a packet with several streams are there twice. A compiler that is not gcc 3.4 or later
 * has no instruction to count zeros, and the program does that itself. */
#define OPUS_VERSION "1.0.0"
#define OPUS_BUILD
#define restrict
#define __GNUC_PREREQ(major, minor) 0
#define GLOBAL_STACK_SIZE 300000
