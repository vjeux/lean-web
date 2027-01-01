#include "b.h"
static int hidden = 7;
extern int shared;
int table[3] = {10, 20, 30};
int add(struct P p) { shared++; return p.x + p.y; }
int other(void) { return hidden; }
