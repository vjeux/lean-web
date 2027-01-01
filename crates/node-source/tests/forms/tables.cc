#include <cstdint>
#include <array>
#include <cstddef>

// Tables that the compiler works out: each from a lambda without a name that is called at once, in a namespace, in none, in a class, and beside others on one line.
constexpr auto outside_of_all = []() consteval {
  std::array<int, 4> table{};
  for (int i = 0; i < 4; ++i) table[i] = i * i + 1;
  return table;
}();

namespace sample {

static constexpr std::array<uint8_t, 16> kTable = []() consteval {
  std::array<uint8_t, 16> table{};
  for (int i = 0; i < 16; ++i) table[i] = 255;
  for (int i = 3; i <= 5; ++i) table[i] = static_cast<uint8_t>(i * 2);
  return table;
}();

constexpr auto of_two = []() consteval {
  std::array<std::array<char, 4>, 3> result{};
  for (uint8_t i = 0; i < 3; i++) {
    switch (i) {
      case 1:
        result[i] = {{'%', '2', '0', 0}};
        break;
      default:
        result[i] = {{static_cast<char>('a' + i), 0, 0, 0}};
        break;
    }
  }
  return result;
}();

namespace inner {
static const std::array<int, 3> beside = []() { return std::array<int, 3>{4, 5, 6}; }(), after = []() { return std::array<int, 3>{7, 8, 9}; }();
}  // namespace inner

namespace {
constexpr int alone = []() { int n = 1; for (int i = 1; i < 6; ++i) n *= i; return n; }();
}  // namespace

struct Holder {
  static constexpr std::array<int, 2> own = []() consteval { return std::array<int, 2>{11, 12}; }();
  static inline int counted = [] { int n = 0; for (int i = 0; i < 5; ++i) n += i; return n; }();
};

// One that needs the one before it.
static const int from_table = [] { return kTable[4] + inner::after[1]; }();

consteval int squared(int n) { return n * n; }

int outside_table(int i) { return outside_of_all[i]; }
int table(int i) { return kTable[i]; }
int second(int i, int k) { return of_two[i][k]; }
int two_on_a_line(int i) { return inner::beside[i] * 10 + inner::after[i]; }
int number_alone() { return alone; }
int of_a_class(int i) { return Holder::own[i] + Holder::counted; }
int needs_another() { return from_table; }
int by_function() { return squared(7) + squared(3); }
int by_local_lambda(int n) {
  auto f = [](int k) constexpr { return k + 1; };
  return f(n) + f(2);
}
int by_static_of_a_function(int i) {
  static constexpr std::array<int, 3> own = []() consteval {
    std::array<int, 3> a{};
    for (int k = 0; k < 3; ++k) a[k] = 100 + k;
    return a;
  }();
  return own[i];
}

}  // namespace sample
