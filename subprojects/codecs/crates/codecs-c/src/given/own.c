/* A program of our own, in which C means something that is easily read otherwise: numbers that go round, signs, what is done first, and places in memory.
 * `Codecs.C.MachineTest` runs what is made of it, and compares it with what a compiler makes of it. */
#include <assert.h>
#include <math.h>
#include <setjmp.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

typedef struct
{
    short x;
    unsigned char kind : 2;
    unsigned char rest : 6;
    int at[3];
} spot;

struct pair
{
    int a, b;
};

static const unsigned char table[2][3] = { { 1, 2, 3 }, { 250, 251, 252 } };
static int calls;

static int next(void)
{
    return ++calls;
}

/* A `short` and an `unsigned char` keep their lowest bits. */
int rounds(int a, unsigned char b)
{
    short s = a;
    b += 200;
    return s * 1000 + b;
}

/* The sign goes with the one shift, and not with the other. */
unsigned int shifts(int a)
{
    return (unsigned int)(a >> 2) ^ ((unsigned int)a >> 28) ^ (1u << 3);
}

/* A quotient goes towards 0, and the rest has the sign of what is divided. */
int divides(int a, int b)
{
    return a / b * 100 + a % b;
}

/* Beside a number without a sign another one has none. */
int mixed(int a, unsigned int b)
{
    return a < b ? 1 : 2;
}

/* Fields of some bits, and records that are copied. */
int spots(int a)
{
    spot s, t;
    spot *p = &t;

    memset(&s, 0, sizeof(s));
    s.x = (short)a;
    s.kind = a;
    s.rest = a >> 2;
    s.at[2] = -7;
    t = s;
    p->at[1] = p->x + p->kind;
    return p->at[1] * 10 + p->rest + p->at[2];
}

/* `continue` still does what stands at the end of the head, and an address goes on by its values. */
int walks(int n)
{
    int i, sum = 0;
    const unsigned char *p = table[0];

    for (i = 0; i < n; i++)
    {
        if (i == 1)
            continue;
        if (i == 5)
            break;
        sum = sum * 3 + *p++;
    }

    return sum + (int)(p - table[0]) * 1000;
}

/* What is behind `&&` and `||` is done only where it decides. */
int decides(int a)
{
    int r;

    calls = 0;
    r = a && next() || next() && a;
    return r * 10 + calls;
}

/* The same for the two sides of `?`. */
int one_of(int a)
{
    calls = 0;
    return (a > 2 ? next() * 2 : -next()) * 10 + calls;
}

/* A comparison that reads memory is a number beside another one. */
int reads(int a)
{
    int b[1];

    b[0] = a;
    return (a > 3 ? 7 : (*b == 3)) + 10 * (*b == 1);
}

/* The side that is not taken still has a say in the type: here the number has no sign. */
int unsigned_all_the_same(int a)
{
    return (1 ? a - 2 : 70000u) / 2 > 5;
}

int jumps(int a)
{
    int n = 0;

again:
    n++;
    if (n < a)
        goto again;
    if (n > 3)
        goto out;
    n += 100;
out:
    return n;
}

int chooses(int a)
{
    switch (a)
    {
    case 1:
    case 2:
        return 12;
    case 3:
        a = 30;
        break;
    default:
        a = -1;
    }

    return a;
}

/* What `++` gives is the number of before or that of after. */
int orders(int a)
{
    int b[3] = { 0 };
    int i = 0;

    b[i++] = a;
    b[i] = b[i - 1]++ + 1;
    do
    {
        a--;
    }
    while (a > 0);
    b[2] = --b[1] + 1;
    return b[0] * 10000 + b[1] * 100 + b[2] * 10 + i + a;
}

/* A record that comes back has a place of its own. */
static struct pair swapped(struct pair own)
{
    struct pair other;

    other.a = own.b;
    other.b = own.a++;
    return other;
}

int pairs(int a)
{
    struct pair one, two;

    one.a = a;
    one.b = 5;
    two = swapped(one);
    return two.a * 100 + two.b * 10 + (one.a == a);
}

static void gives_up(jmp_buf there, int a)
{
    calls = 7;
    if (a > 2)
        longjmp(there, 1);
    calls = 8;
}

/* What was done before a `longjmp` stays. */
int leaves(int a)
{
    jmp_buf there;

    calls = 0;
    if (!setjmp(there))
        gives_up(there, a);
    return calls;
}

/* A `float` has the digits of its type and a `double` has more, and a quotient of whole numbers is whole before it is either. */
int reals(int of)
{
    int a = of % 5000;
    float f = a * .1f;
    double d = a * .1;
    float q = a / 4;

    return (int)(f * 7) * 100 + (int)(d * 7.) + (int)(q + .5f) + (f == d) * 1000;
}

typedef struct
{
    float at[2];
    double wide;
    long long long_;
} real_spot;

static const float halves[3] = { .5f, 1.5f, -2.5e0f };

/* Real numbers and those of 64 bits in records, in rows and in tables. */
int real_places(int a)
{
    real_spot r;
    float *p = r.at;
    int i;

    r.wide = halves[2] * a;
    r.long_ = (long long)a * a;
    for (i = 0; i < 2; i++)
        *p++ = halves[i] * (a & 255) + i;
    return (int)r.at[0] * 1000 + (int)r.at[1] + (int)(r.wide < r.at[1]) * 7 + (int)(r.long_ >> 33) + (int)((unsigned long long)r.long_ >> 3);
}

/* What `math.h` has, to six digits. */
int mathematics(int a)
{
    double x = (a & 15) * .37 + .1;

    return (int)floor(.5 + 1e6 * sqrt(x)) ^ (int)floor(.5 + 1e6 * exp(-x)) ^ (int)floor(.5 + 1e6 * log(x)) ^
           (int)floor(.5 + 1e6 * cos(x)) ^ (int)floor(.5 + 1e6 * atan2(x, 2.5 - x)) ^ (int)floor(.5 + 1e6 * fabs(x - 3));
}

/* A function that calls itself. */
int falls(int a)
{
    if (a <= 0)
        return 1;
    return falls(a - 1) * 2 + a;
}

/* One whose last argument is open. */
static int asked(int what, ...)
{
    int r = 0;
    va_list rest;

    va_start(rest, what);
    switch (what)
    {
    case 1:
    {
        int *to = va_arg(rest, int *);
        *to = 7;
    }
    break;
    case 2:
        r = va_arg(rest, int);
        break;
    }
    va_end(rest);
    return r;
}

int asks(int a)
{
    int x = a;

    if (a & 1)
        asked(1, &x);
    else
        x = asked(2, a + 3);
    return x;
}

/* Bytes that go to a place that they are partly at already. */
int moved(int a)
{
    unsigned char b[6] = { 1, 2, 3, 4, 5, 6 };

    b[0] = a;
    memmove(b + 1, b, 4);
    memmove(b, b + 2, 3);
    return ((b[0] * 10 + b[1]) * 10 + b[2]) * 1000 + (b[3] * 10 + b[4]) * 10 + b[5];
}

/* The ends that C has no value for. */
int ends(int a)
{
    int *p = malloc(8);

    if (a == 1)
        return 5 / (a - 1);
    if (a == 2)
        assert(a == 3);
    if (a == 3)
        return p[2];
    if (a == 4)
        return *(int *)0;
    if (a == 5)
        return p[1];
}
