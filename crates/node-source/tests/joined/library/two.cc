#include "shared.h"
namespace sample {
using Map = std::unordered_multimap<std::string, Large>;
static int sizes(int n) { Map all; Large k{"large", n}; all.emplace("one", k); all.emplace("one", Large{"larger", n + 1}); int s = 0; for (const auto& p : all) s += p.second.n * static_cast<int>(p.second.name.size()); return s; }
static int pairs(int n) { std::pair<std::string, Large> p("four", Large{"abc", n}); auto q = std::make_pair(std::string("xyz"), Small{3}); return static_cast<int>(p.first.size()) * p.second.n + static_cast<int>(p.second.name.size()) + static_cast<int>(q.first.size()) * q.second.n; }
int sizes_there(int n) { return sizes(n); }
int pairs_there(int n) { return pairs(n); }
}
