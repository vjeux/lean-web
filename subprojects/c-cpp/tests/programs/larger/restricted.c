//! runs=1
#include <stdio.h>
/* Pointers with `restrict`, used as they may be (C23 6.7.4.2): apart from each other, two that only read, in a structure, in blocks within one another, and as an object of the file. */
void move(int *restrict to, int *restrict from, int count) { for (; count > 0; count--) *to++ = *from++; }
void add(int *restrict to, int *restrict one, int *restrict other, int count) { for (int i = 0; i < count; i++) to[i] = one[i] + other[i]; }
int row[60], first[8] = {1, 2, 3, 4}, second[8] = {10, 20, 30, 40}, third[8];
int *restrict whole;
struct list { float *restrict items; int length; };
struct list list_of(float *items, int length) { struct list own; own.items = items; own.length = length; return own; }
int main(void) {
  for (int i = 0; i < 30; i++) row[i] = i;
  move(row + 30, row, 30);
  add(third, first, first, 4);
  printf("%d %d\n", row[59], third[3]);
  float numbers[4] = {0.5f};
  struct list own = list_of(numbers, 4);
  own.items[1] = own.items[0] * own.length;
  printf("%g\n", own.items[1]);
  {
    int *restrict outer = first;
    { int *restrict inner = outer; inner[0] = second[1]; }
    printf("%d\n", outer[0]);
  }
  whole = second;
  whole[2]++;
  printf("%d %d\n", first[0], whole[2]);
}
