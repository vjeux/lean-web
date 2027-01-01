// What the lines of `zones.txt` use beside `temporal.js`, and those that go through all time zones. `names` has the names of the time zone database.

// The first change of the clocks in a time zone behind a point in time, or that point where there is none.
var change = (zone, at) => {
  const from = Temporal.Instant.from(at).toZonedDateTimeISO(zone);
  return from.getTimeZoneTransition('next') ?? from;
};
// A time that is so many nanoseconds away from it.
var near = (zone, at, away) => new Temporal.ZonedDateTime(change(zone, at).epochNanoseconds + away, zone);
// What a clock shows then that nobody has changed: there are such times twice, or never.
var clock = (zone, at, away) => {
  const before = new Temporal.ZonedDateTime(change(zone, at).epochNanoseconds - 1n, zone);
  return before.toPlainDateTime().add({ nanoseconds: Number(away) + 1 });
};

// All changes between two points in time, and whether the way back finds the same ones.
var changes = (zone, from, until) => {
  const [first, last] = [from, until].map((at) => Temporal.Instant.from(at));
  const start = first.toZonedDateTimeISO(zone);
  const found = [];
  for (let at = start.getTimeZoneTransition('next'); at !== null && at.epochNanoseconds < last.epochNanoseconds; at = at.getTimeZoneTransition('next')) {
    found.push(at.toString({ timeZoneName: 'never' }));
  }
  const back = [];
  for (let at = last.toZonedDateTimeISO(zone).getTimeZoneTransition('previous'); at !== null && at.epochNanoseconds > first.epochNanoseconds;
    at = at.getTimeZoneTransition('previous')) {
    back.unshift(at.toString({ timeZoneName: 'never' }));
  }
  return [start.offset, ...found, String(found) === String(back) ? 'and back' : `but back ${back}`].join(' ');
};

// Those of the names in one part of them that are the same time zone as this one.
var same = (zone, part) => {
  const one = new Temporal.ZonedDateTime(0n, zone);
  const others = names.slice(part * 50, part * 50 + 50);
  return [one.timeZoneId, ...others.filter((name) => one.equals(new Temporal.ZonedDateTime(0n, name)))].join(' ');
};

// What a formatter makes of a time zone: the name that it gives for it, and the words that it has for it in two languages, at the first changes of its clocks since 1965, one from each five years, and at the ends of what ICU's data speak of. In small
// letters the name is the same.
var words = (zone) => {
  const text = (run) => {
    try {
      return run();
    } catch (error) {
      return error.name;
    }
  };
  const named = [zone, zone.toLowerCase()].map((timeZone) => text(() => new Intl.DateTimeFormat('en', { timeZone }).resolvedOptions().timeZone));
  const times = [-1, 0, 253402300740000, 253402300740001, 8.64e15];
  for (let year = 1965; year < 2045; year += 5) times.push(Date.UTC(year, 0, 15), Date.UTC(year + 2, 6, 15));
  for (let year = 2018; year < 2030; year++) times.push(Date.UTC(year, 3, 20), Date.UTC(year, 10, 20));
  times.sort((a, b) => a - b);
  const all = [];
  for (const [locale, timeZoneName] of [['en', 'long'], ['en', 'longGeneric'], ['en', 'short'], ['de', 'shortGeneric']]) {
    const format = text(() => new Intl.DateTimeFormat(locale, { timeZone: zone, timeZoneName, hour: 'numeric', hour12: false }));
    if (typeof format === 'string') return [...named, format].join(' ');
    let last = '';
    for (const time of times) {
      const own = format.formatToParts(time).find((part) => part.type === 'timeZoneName').value;
      if (own !== last) all.push(`${time} ${own}`);
      last = own;
    }
  }
  return [...named, ...all].join('; ');
};

// The time zones that `Intl.supportedValuesOf` gives, a part of them, and those of some regions.
var listed = (part) => Intl.supportedValuesOf('timeZone').slice(part * 50, part * 50 + 50).join(' ');
var ofRegions = (first) => [...'ABCDEFGHIJKLMNOPQRSTUVWXYZ'].map((second) => `${first}${second} ${new Intl.Locale('en', { region: first + second }).getTimeZones().join(' ')}`).join('; ');
