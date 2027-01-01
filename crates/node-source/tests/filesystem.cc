// What `std::filesystem` gives for calls of every kind, with the numbers of its errors: a line for each. `NodeHost.FilesystemTest` makes the same calls in Lean.
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>

namespace fs = std::filesystem;

int main(int, char** arguments) {
  // The directory that it works in, whose name is `/r` in what it prints.
  const fs::path r = fs::absolute(arguments[1]);
  std::error_code e;
  const auto own = [&](const fs::path& p) { std::string s = p.string(); return s.starts_with(r.string()) ? "/r" + s.substr(r.string().size()) : s; };
  const auto truth = [&](const char* what, bool given) { std::cout << what << ": " << given << " " << e.value() << "\n"; };
  const auto path = [&](const char* what, const fs::path& given) { std::cout << what << ": \"" << own(given) << "\" " << e.value() << "\n"; };
  const auto kind = [&](const char* what, fs::file_status s) { std::cout << what << ": " << int(s.type()) << " " << unsigned(s.permissions()) << " " << e.value() << "\n"; };
  const auto nothing = [&](const char* what) { std::cout << what << ": " << e.value() << "\n"; };
  const auto has = [&](const char* name) { std::ifstream f(r / name); std::cout << name << " has " << std::string(std::istreambuf_iterator<char>(f), {}) << "\n"; };
  fs::create_directories(r / "d/e", e);
  std::ofstream(r / "a") << "one";
  std::ofstream(r / "b") << "two";
  fs::create_symlink("nowhere", r / "l", e);
  using enum fs::copy_options;
  truth("copy to itself", fs::copy_file(r / "a", r / "a", e));
  truth("copy on another", fs::copy_file(r / "a", r / "b", e));
  truth("copy a directory", fs::copy_file(r / "d", r / "x", e));
  truth("copy on a directory", fs::copy_file(r / "a", r / "d", e));
  truth("copy nothing", fs::copy_file(r / "no", r / "x", e));
  truth("copy and let be", fs::copy_file(r / "a", r / "b", skip_existing, e));
  has("b");
  truth("copy over", fs::copy_file(r / "a", r / "b", overwrite_existing, e));
  has("b");
  truth("copy a link", fs::copy_file(r / "l", r / "x", e));
  truth("copy into nothing", fs::copy_file(r / "a", r / "no/x", e));
  truth("copy itself over", fs::copy_file(r / "a", r / "a", overwrite_existing, e));
  truth("equal without both", fs::equivalent(r / "no", r / "other", e));
  truth("equal without one", fs::equivalent(r / "a", r / "other", e));
  truth("equal", fs::equivalent(r / "a", r / "d/../a", e));
  kind("status of nothing", fs::status(r / "no", e));
  kind("link status of nothing", fs::symlink_status(r / "no", e));
  kind("link status below a file", fs::symlink_status(r / "a/b", e));
  kind("status of a link", fs::status(r / "l", e));
  kind("link status of a link", fs::symlink_status(r / "l", e));
  kind("status of a file", fs::status(r / "a", e));
  truth("a directory again", fs::create_directory(r / "d", e));
  truth("a directory on a file", fs::create_directory(r / "a", e));
  truth("directories", fs::create_directories(r / "m/n/", e));
  truth("directories again", fs::create_directories(r / "m/n", e));
  truth("directories below a file", fs::create_directories(r / "a/n", e));
  truth("directories with points", fs::create_directories(r / "m/../q/./r", e));
  path("canonical", fs::weakly_canonical(r / "d/../l/../zz/./y", e));
  fs::current_path("/");
  path("canonical from here", fs::weakly_canonical("nope/x", e));
  path("canonical of nothing", fs::weakly_canonical("", e));
  path("whole", fs::absolute("x/../y", e));
  path("whole of nothing", fs::absolute("", e));
  path("a link", fs::read_symlink(r / "l", e));
  path("a link of a file", fs::read_symlink(r / "a", e));
  path("a link of nothing", fs::read_symlink(r / "no", e));
  truth("remove nothing", fs::remove(r / "no", e));
  truth("remove a directory", fs::remove(r / "d", e));
  truth("remove a file", fs::remove(r / "b", e));
  std::cout << "remove all of nothing: " << fs::remove_all(r / "no", e);
  std::cout << " " << e.value() << "\n";
  std::cout << "remove all: " << fs::remove_all(r / "d", e);
  std::cout << " " << e.value() << "\n";
  using enum fs::perm_options;
  fs::permissions(r / "a", fs::perms(0400), replace, e);
  nothing("permissions");
  fs::permissions(r / "a", fs::perms(0022), add, e);
  nothing("more permissions");
  fs::permissions(r / "a", fs::perms(0020), fs::perm_options::remove, e);
  nothing("fewer permissions");
  kind("and then", fs::status(r / "a", e));
  fs::permissions(r / "l", fs::perms(0400), replace | nofollow, e);
  nothing("permissions of a link");
  fs::permissions(r / "no", fs::perms(0400), replace, e);
  nothing("permissions of nothing");
  const fs::directory_iterator end;
  fs::directory_iterator i(r / "no", e);
  truth("entries of nothing", i == end);
  i = fs::directory_iterator(r / "a", e);
  truth("entries of a file", i == end);
  i = fs::directory_iterator(r / "q/r", e);
  truth("entries of an empty directory", i == end);
  i = fs::directory_iterator(r / "q", e);
  truth("entries", i == end);
  std::cout << "an entry: \"" << own(i->path()) << "\"\n";
  i.increment(e);
  truth("the next one", i == end);
  fs::create_symlink("x", r / "a", e);
  nothing("a link on a file");
  fs::create_symlink("", r / "s", e);
  nothing("a link to nothing");
  fs::copy_symlink(r / "l", r / "k", e);
  nothing("copy a link as one");
  path("and that", fs::read_symlink(r / "k", e));
}
