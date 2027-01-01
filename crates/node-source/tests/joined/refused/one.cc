#include "shared.h"
namespace sample {
static int own(int n) { return n + 1; }
int late_of(const Plugin* p) { return p->late(); }
}
using namespace sample;
int reported(int n) { return n > 3 ? report(n) : n; }
int pointed(int n) { Step s = n > 3 ? report : there; return s(n); }
int by_itself(int n) { return n > 3 ? own(n) : 2; }
int own_there(int n) { return there(n); }
int begun(int n) { if (n > 3) { Plugin p(n); return p.ask(); } return 4; }
int decided(int n) { Other* o = 0; if (n > 3) o = new Other(); return o ? late_of(o) : 6; }
int before(int n) { int a = there(1); return n > 3 ? a + report(n) : a + log_of_reports(); }
