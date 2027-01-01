#include "shared.h"
namespace sample {
int log_ = 0;
static int own(int n) { return n * 10; }
int report(int n) { log_ += n; return n; }
int log_of_reports() { return log_; }
int there(int n) { return own(n); }
Plugin::Plugin(int i) : id(i) {}
int Plugin::late() const { return 3; }
Other::Other() : Plugin(9) {}
}
