#include "shared.h"
namespace sample {
using Map = std::unordered_multimap<std::string, size_t>;
static int sizes(int n) { Map all; size_t k = n; all.emplace("one", k); all.emplace("one", k + 1); int s = 0; for (const auto& p : all) s += static_cast<int>(p.second) * static_cast<int>(p.first.size()); return s; }
static int pairs(int n) { std::pair<std::string, size_t> p("four", n); auto q = std::make_pair(std::string("xy"), size_t{3}); return static_cast<int>(p.first.size() * p.second + q.first.size() * q.second); }
}
using namespace sample;
int filled_in_twice(int n) { return sizes(n) * 1000 + sizes_there(n); }
int pairs_of_both(int n) { return pairs(n) * 1000 + pairs_there(n); }
int pairs_without_values() { std::array<std::pair<std::string_view, std::string_view>, 3> all; all[1] = {"ab", "cde"}; int s = 0; for (const auto& [a, b] : all) s = s * 100 + static_cast<int>(a.size() * 10 + b.size()); return s; }
int pair_of_numbers_without_values() { std::pair<int, std::string> p; std::array<std::pair<int, long>, 2> all{}; return p.first + static_cast<int>(p.second.size()) + all[1].first + static_cast<int>(all[0].second) + 5; }
