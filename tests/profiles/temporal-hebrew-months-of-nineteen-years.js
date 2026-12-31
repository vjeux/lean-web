// not yet: javascriptcore
// The months between two days are the whole months of the calendar and the days that are left (sec-temporal-nonisodateuntil of the proposal "Intl era and
// monthCode"). Between some days of the Hebrew calendar that are 222 to 234 months apart, or 235 more for each nineteen years more, JavaScriptCore counts one month too many and refuses what is left.
// Backwards it does as the text says. A sum that ends in one of these months is a month too late.
const from = Temporal.PlainDate.from("1903-03-14[u-ca=hebrew]"), to = Temporal.PlainDate.from("1922-03-14[u-ca=hebrew]");
const caught = (run) => { try { return run().toString(); } catch (e) { return e.name; } };
const months = (one, two, options) => caught(() => one.until(two, { largestUnit: "month", ...options }));
log(months(from, to), months(to, from), months(from, to, { smallestUnit: "month" }), caught(() => from.since(to, { largestUnit: "month" })));
log(caught(() => from.until(to, { largestUnit: "year" })), caught(() => new Temporal.Duration(0, 0, 0, 6850).round({ largestUnit: "month", relativeTo: from })));
log(months(from, from.add({ days: 6500 })), months(from, from.add({ days: 7000 })), months(from.withCalendar("coptic"), to.withCalendar("coptic")));
const late = Temporal.PlainDate.from({ calendar: "hebrew", year: 5783, monthCode: "M11", day: 15 });
for (const [year, month] of [[5802, 5], [5802, 6], [5821, 5], [5821, 6], [5840, 5], [5840, 6]]) {
  const first = Temporal.PlainDate.from({ calendar: "hebrew", year, month, day: 14 });
  log(year, month, months(late, first), months(first, late));
}
log([223, 224, 229, 230, 458, 459, 464, 465, 699, 700].map((n) => `${n}: ${late.add({ months: n }).toPlainYearMonth().monthCode}`).join(", "));
/* v8, spidermonkey, test262:
"P234M29D" "-P234M28D" "P234M" "-P234M29D"
"P18Y11M29D" "P231M28D"
"P220M3D" "P237M" "P247M"
5802 5 "P228M28D" "-P228M29D"
5802 6 "P229M29D" "-P229M29D"
5821 5 "P463M28D" "-P463M29D"
5821 6 "P464M29D" "-P464M29D"
5840 5 "P698M28D" "-P698M29D"
5840 6 "P699M29D" "-P699M29D"
"223: M11, 224: M12, 229: M05, 230: M06, 458: M11, 459: M12, 464: M05, 465: M06, 699: M05, 700: M06"
javascriptcore:
"RangeError" "-P234M28D" "P235M" "RangeError"
"P18Y11M29D" "RangeError"
"P220M3D" "P237M" "P247M"
5802 5 "RangeError" "-P228M29D"
5802 6 "RangeError" "-P229M29D"
5821 5 "RangeError" "-P463M29D"
5821 6 "RangeError" "-P464M29D"
5840 5 "RangeError" "-P698M29D"
5840 6 "RangeError" "-P699M29D"
"223: M11, 224: M01, 229: M06, 230: M06, 458: M11, 459: M01, 464: M06, 465: M06, 699: M06, 700: M06"
*/
