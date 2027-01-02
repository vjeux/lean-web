/* The functions of C's library that take a number with a point (C17, 7.12), as far as these programs use them. What they give is in `Codecs.C.Real`: the
 * number of the type that is nearest to what the function is in mathematics. */
#ifndef GIVEN_MATH
#define GIVEN_MATH
#include "c.h"
double atan2(double y, double x);
double cos(double x);
double exp(double x);
double fabs(double x);
double floor(double x);
double log(double x);
double sqrt(double x);
#endif
