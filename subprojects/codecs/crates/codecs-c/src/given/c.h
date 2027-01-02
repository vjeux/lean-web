/* What a compiler gives a program (C17, 7): the types and functions that these programs use. An address has 32 bits here, and so has a
 * size: a program that says what a format is does not depend on that. */
#ifndef GIVEN_C
#define GIVEN_C
typedef unsigned int size_t;
typedef int ptrdiff_t;
typedef int intptr_t;
typedef unsigned int uintptr_t;
typedef signed char int8_t;
typedef short int16_t;
typedef int int32_t;
typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef int jmp_buf[1];
typedef int va_list;
#define NULL ((void *)0)
#define CHAR_BIT 8
#define INT_MAX 2147483647
int abs(int of);
void *memmove(void *to, const void *from, size_t size);
void *malloc(size_t size);
void *calloc(size_t count, size_t size);
void *memalign(size_t alignment, size_t size);
void free(void *of);
void *memset(void *to, int value, size_t size);
void *memcpy(void *to, const void *from, size_t size);
void assert(int holds);
int setjmp(jmp_buf here);
void longjmp(jmp_buf there, int value);
void va_start(va_list of, const char *last);
void va_end(va_list of);
int vsnprintf(char *to, size_t size, const char *format, va_list of);
#endif
