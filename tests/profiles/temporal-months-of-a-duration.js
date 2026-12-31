// not yet: javascriptcore
// How many months or years a duration is from a day on: the whole ones of the calendar, and the part of the next one that is left
// (sec-temporal-nudgetocalendarunit of the proposal). JavaScriptCore gives another number where the months have other lengths than those of ISO 8601: some
// days more or less, the more the longer the duration is, and in the calendars whose last month has five or six days whole months. Of the years it guesses the whole ones by the length of ISO 8601's, and counts what is
// left in the year where that ends. So the number is another one for many years in an Islamic calendar, and in those with leap months where a year is nearly over.
const from = (calendar, day = "2019-08-31") => Temporal.PlainDate.from(day).withCalendar(calendar);
const total = (calendar, duration, unit, day) => Temporal.Duration.from(duration).total({ unit, relativeTo: from(calendar, day) });
const calendars = ["gregory", "hebrew", "coptic", "islamic-civil", "chinese"];
log(calendars.map((calendar) => total(calendar, { months: 84 }, "months")).join(" "));
log(calendars.map((calendar) => total(calendar, { months: 97 }, "months")).join(" "));
log(calendars.map((calendar) => total(calendar, { days: 1100 }, "months")).join(" "));
log(calendars.map((calendar) => total(calendar, { years: 7 }, "years")).join(" "));
log([10000, 13500, 28350].map((days) => total("islamic-civil", { days }, "years", "2016-07-01")).join(" "));
log(total("hebrew", { days: 371 }, "years", "1977-03-19"), total("hebrew", { days: -732 }, "years", "1982-01-05"), total("chinese", { days: -732 }, "years", "1980-02-17"));
log(from("hebrew", "1977-03-19").until(from("hebrew", "1977-03-19").add({ days: 371 }), { largestUnit: "years" }).toString());
/* v8, spidermonkey, test262:
"84 84 84 84 84"
"97 97 97 97 97"
"36.13333333333333 37.275862068965516 39.4 37.266666666666666 37.233333333333334"
"7 7 7 7 7"
"28.220338983050848 38.098591549295776 80.00282485875707"
0.9661458333333334 -1.9858356940509916 -1.980281690140845
"P12M17D"
javascriptcore:
"84 84.03448275862068 93.5 84.03448275862068 83.96666666666667"
"97 97.03448275862068 96.16666666666667 96.96666666666667 96.96666666666667"
"36.13333333333333 37.275862068965516 39.13333333333333 37.266666666666666 37.233333333333334"
"7 7 7 7 7"
"28.220338983050848 38.09887005649718 80.00564971751412"
0.9633802816901409 -2.064935064935065 -2.0598958333333335
"P12M17D"
*/
