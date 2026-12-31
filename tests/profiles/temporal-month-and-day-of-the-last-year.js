// not yet: spidermonkey
// A month and a day can come with a year, which only says how many days the month has. The date in that year has to be one that there is, and
// SpiderMonkey also asks for a day in the range of all dates: in the first and in the last year it refuses a month outside of the range.
const day = (year, monthCode, day) => {
  try { return Temporal.PlainMonthDay.from({ calendar: "gregory", year, monthCode, day }).toString(); } catch (e) { return e.name; }
};
log(day(275760, "M12", 3), day(275760, "M09", 13), day(275761, "M01", 1));
log(day(-271821, "M01", 3), day(-271821, "M04", 19), day(-271822, "M12", 31));
const other = (calendar, year, monthCode, day) => {
  try { return Temporal.PlainMonthDay.from({ calendar, monthCode, day }).with({ year }).toString(); } catch (e) { return e.name; }
};
log(other("gregory", 275760, "M12", 3), other("gregory", 275760, "M09", 13), other("japanese", -271821, "M04", 18));
/* v8, javascriptcore, test262:
"1972-12-03[u-ca=gregory]" "1972-09-13[u-ca=gregory]" "RangeError"
"1972-01-03[u-ca=gregory]" "1972-04-19[u-ca=gregory]" "RangeError"
"1972-12-03[u-ca=gregory]" "1972-09-13[u-ca=gregory]" "1972-04-18[u-ca=japanese]"
spidermonkey:
"RangeError" "1972-09-13[u-ca=gregory]" "RangeError"
"RangeError" "1972-04-19[u-ca=gregory]" "RangeError"
"RangeError" "1972-09-13[u-ca=gregory]" "RangeError"
*/
