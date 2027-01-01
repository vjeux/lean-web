namespace sample {
// What a program must not do: `report` has steps in the other file, `own` in both and only this one's is refused, and `Plugin` begins with one that is.
int report(int n);
int log_of_reports();
struct Plugin { int id; explicit Plugin(int i); int ask() const { return id; } virtual int late() const; virtual ~Plugin() {} };
struct Other : Plugin { Other(); int late() const override { return 5; } };
typedef int (*Step)(int);
int there(int n);
}
