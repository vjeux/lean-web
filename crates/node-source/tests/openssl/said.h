// How the calls in the files beside this one say what they give. Each file is an addon for the pinned Node (`addon.cc`) and, by our own reader of C++, a test in Lean (`lean/NodeHost/Calls`): both print the same lines. So a file here
// calls only what Node's own C++ calls too, and each call is a statement of its own, since C++ has no order among arguments.
#pragma once

#include <openssl/err.h>

#include <cstdio>
#include <cstring>
#include <initializer_list>

namespace {

void N(long n) { printf(" %ld", n); }
void S(const char* text) { printf(" %s", text == nullptr ? "null" : text); }
void Bytes(const unsigned char* p, size_t n) {
  printf(" ");
  for (size_t i = 0; i < n; i++) printf("%02x", p[i]);
}

// An error as `ERR_print_errors_cb` gives it, without what only OpenSSL's own files know: which function raised it, in which file and line. What is left is its number, and what is said besides.
int Error(const char* line, size_t size, void*) {
  const char* p = strstr(line, ":error:") + 7;
  printf(" (%.8s", p);
  for (int colons = 0; colons < 6; p++) colons += *p == ':';
  const int rest = static_cast<int>(line + size - 1 - p);
  printf("%s%.*s)", rest == 0 ? "" : " ", rest, p);
  return 1;
}

// The end of a line: the errors that are there, the earliest first. Then there are none. Whoever reads the lines has this one also when the process ends in the next one.
void End() {
  ERR_print_errors_cb(Error, nullptr);
  printf("\n");
  fflush(stdout);
}

}  // namespace
