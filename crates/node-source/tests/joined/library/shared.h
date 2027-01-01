#include <array>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
namespace sample {
// Functions of the library that each file fills in for its own types. What a file calls its parts says nothing in the other one, where the same name can be that of another part.
struct Small { int n; };
struct Large { std::string name; int n; };
int sizes_there(int n);
int pairs_there(int n);
}
