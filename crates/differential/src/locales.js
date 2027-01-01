// What the lines about locales use (`locales.rs`). Each of them asks one locale for many texts, and says each behind a label that tells what was asked, so that a text that differs says where to look.

// What cannot be seen in a text by itself.
var plain = (text) => String(text).replace(/[\u00A0\u061C\u200E\u200F\u2009\u202F]/g, (c) => `<${c.charCodeAt(0).toString(16).toUpperCase()}>`);
var once = (texts) => [...new Set(texts)].join(' / ');
var part = (format, type, value) => format.formatToParts(value).filter((part) => part.type === type).map((part) => part.value).join(' ');

// The texts of a line. `ask` makes one object of a service and has it say some; one without the locale writes those of another locale, which say nothing about this one, so that it says that it is without it.
var line = (asks) => {
  const said = [];
  asks((service, locale, options, all) => {
    let own, why;
    try {
      own = new Intl[service](locale, options);
      if (own.resolvedOptions().locale !== locale) why = 'without this locale';
    } catch (error) {
      why = error.name;
    }
    for (const [label, say] of all) {
      let text = why;
      if (why === undefined) {
        try {
          text = plain(say(own));
        } catch (error) {
          text = error.name;
        }
      }
      said.push(`${label}: ${text}`);
    }
  }, (label, text) => said.push(`${label}: ${plain(text)}`));
  return said.join(' ¦ ');
};

// Which of some locales each service has.
var available = (tags) => line((_, add) => {
  const services = ['Segmenter', 'DateTimeFormat', 'RelativeTimeFormat', 'DisplayNames', 'NumberFormat', 'DurationFormat', 'ListFormat', 'PluralRules', 'Collator'];
  for (const service of services) {
    add(service, tags.split(' ').filter((tag) => new Intl[service](tag, service === 'DisplayNames' ? { type: 'region' } : {}).resolvedOptions().locale === tag).join(' '));
  }
});

// Numbers that have every category of every language together, with a fraction and without one.
var numbers = [0, 1, 2, 3, 5, 6, 8, 11, 20, 21, 42, 80, 100, 1000000, 1.5, 0.1];
var few = [0, 1, 2, 3, 5, 11, 1.5];

// The names of some currencies beside a number, one for each category, and their symbols.
var currencies = (locale, codes) => line((ask) => {
  for (const currency of codes.split(' ')) {
    for (const [currencyDisplay, all] of [['name', numbers], ['symbol', [1]], ['narrowSymbol', [1]]]) {
      ask('NumberFormat', locale, { style: 'currency', currency, currencyDisplay, minimumFractionDigits: 0 }, [[`${currency} ${currencyDisplay}`, (format) => once(all.map((number) => part(format, 'currency', number)))]]);
    }
  }
});

// The names of some codes in the three styles.
var names = (locale, type, codes) => line((ask) => {
  for (const style of ['long', 'short', 'narrow']) ask('DisplayNames', locale, { type, style, fallback: 'none' }, codes.split(' ').map((code) => [`${code} ${style}`, (names) => names.of(code)]));
});

// Some units, each with one text for each category of a number.
var units = (locale, all) => line((ask) => {
  for (const unit of all.split(' ')) for (const unitDisplay of ['long', 'short', 'narrow']) ask('NumberFormat', locale, { style: 'unit', unit, unitDisplay }, [[`${unit} ${unitDisplay}`, (format) => once(few.map((number) => format.formatToParts(number).map((part) => (part.type === 'unit' || part.type === 'literal' ? part.value : '#')).join('').replace(/#+/g, '#')))]]);
});

var styles = { full: { dateStyle: 'full', timeStyle: 'full' }, long: { dateStyle: 'long' }, medium: { dateStyle: 'medium', timeStyle: 'short' }, short: { dateStyle: 'short' }, eraLong: { era: 'long', year: 'numeric', month: 'long', day: 'numeric' }, eraNarrow: { era: 'narrow', year: '2-digit', month: 'narrow' },
  weekday: { year: 'numeric', month: 'short', weekday: 'short', day: 'numeric' } };

// Some days in a calendar, by the styles and by single fields.
var days = (locale, calendar, ...times) => line((ask) => {
  for (const [name, options] of Object.entries(styles)) ask('DateTimeFormat', locale, { ...options, calendar, timeZone: 'UTC' }, times.map((time) => [`${time} ${name}`, (format) => format.format(time)]));
});

// Two days as a range.
var range = (locale, calendar, first, last) => line((ask) => {
  for (const [name, options] of Object.entries({ full: { dateStyle: 'full' }, long: { dateStyle: 'long' }, medium: { dateStyle: 'medium' }, short: { dateStyle: 'short' }, day: { month: 'short', day: 'numeric' }, month: { year: 'numeric', month: 'long' } })) {
    ask('DateTimeFormat', locale, { ...options, calendar, timeZone: 'UTC' }, [[name, (format) => format.formatRange(first, last)]]);
  }
});

// Single fields of a day in a calendar.
var fields = (locale, calendar, time) => line((ask) => {
  for (const name of ['era y', 'y', 'y M', 'y MMM', 'y MMMM', 'y M d', 'y MMM d', 'M', 'MMM', 'MMMM', 'MMMMM', 'M d', 'MMM d', 'MMMM d', 'd', 'E', 'EEEE', 'EEEEE', 'E d', 'E MMM d', 'EEEE MMMM d', 'E h', 'y M d h', 'MMM d h m']) {
    const options = { calendar, timeZone: 'UTC' };
    for (const field of name.split(' ')) options[{ e: 'era', y: 'year', M: 'month', d: 'day', E: 'weekday', h: 'hour', m: 'minute' }[field[0]]] = field === 'era' ? 'short' : { 3: 'short', 4: 'long', 5: 'narrow' }[field.length] ?? (field[0] === 'E' ? 'short' : 'numeric');
    ask('DateTimeFormat', locale, options, [[name, (format) => format.format(time)]]);
  }
});

// Times with each hour cycle, by the styles and by single fields, and the periods of a day.
var hours = (locale, ...times) => line((ask) => {
  const all = { full: { dateStyle: 'full', timeStyle: 'full' }, medium: { dateStyle: 'medium', timeStyle: 'medium' }, short: { timeStyle: 'short' }, hour: { hour: 'numeric' }, digits: { hour: '2-digit', minute: '2-digit' }, minute: { hour: 'numeric', minute: 'numeric' }, zone: { hour: 'numeric', timeZoneName: 'short' } };
  for (const hourCycle of [undefined, 'h11', 'h12', 'h23', 'h24']) {
    for (const [name, options] of Object.entries(all)) ask('DateTimeFormat', locale, { ...options, hourCycle, timeZone: 'UTC' }, times.map((time) => [`${time} ${hourCycle ?? 'own'} ${name}`, (format) => format.format(time)]));
  }
  for (const dayPeriod of ['long', 'short', 'narrow']) ask('DateTimeFormat', locale, { hour: 'numeric', dayPeriod, hourCycle: 'h12', timeZone: 'UTC' }, [[`dayPeriod ${dayPeriod}`, (format) => once([0, 1, 5, 8, 12, 13, 17, 20, 23].map((hour) => format.format(hour * 3600000)))]]);
  ask('DateTimeFormat', locale, { minute: '2-digit', second: '2-digit', fractionalSecondDigits: 2, timeZone: 'UTC' }, [['fraction', (format) => format.format(754_321)]]);
});

// Lists, times from now, and durations.
var texts = (locale) => line((ask) => {
  for (const type of ['conjunction', 'disjunction', 'unit']) for (const style of ['long', 'short', 'narrow']) ask('ListFormat', locale, { type, style }, [['a', 'b'], ['a', 'i'], ['a', 'b', '8', '11']].map((list) => [`${list.join('')} ${type} ${style}`, (format) => format.format(list)]));
  for (const style of ['long', 'short', 'narrow']) {
    ask('RelativeTimeFormat', locale, { style, numeric: 'auto' }, ['year', 'quarter', 'month', 'week', 'day', 'hour', 'minute', 'second'].map((unit) => [`${unit} ago ${style}`, (format) => once([-3, -1, 0, 1, 2, 5].map((number) => format.format(number, unit)))]));
  }
  for (const style of ['long', 'short', 'narrow', 'digital']) ask('DurationFormat', locale, { style }, [[`duration ${style}`, (format) => format.format({ years: 1, months: 2, weeks: 3, days: 4, hours: 5, minutes: 6, seconds: 7, milliseconds: 8 })]]);
});

// Numbers in the notations and styles, ranges, and the categories of numbers.
var amounts = (locale) => line((ask) => {
  const all = { decimal: {}, percent: { style: 'percent' }, scientific: { notation: 'scientific' }, engineering: { notation: 'engineering' }, compact: { notation: 'compact' }, compactLong: { notation: 'compact', compactDisplay: 'long' }, euro: { style: 'currency', currency: 'EUR' },
    accounting: { style: 'currency', currency: 'EUR', currencySign: 'accounting' }, compactDollar: { style: 'currency', currency: 'USD', notation: 'compact' } };
  for (const [name, options] of Object.entries(all)) ask('NumberFormat', locale, options, [1234.5, -98765432, 0.05].map((number) => [`${number} ${name}`, (format) => format.format(number)]).concat([[`range ${name}`, (format) => format.formatRange(3, 1500)]]));
  for (const type of ['cardinal', 'ordinal']) ask('PluralRules', locale, { type }, [[type, (rules) => `${numbers.map((number) => rules.select(number)).join(' ')} ${rules.selectRange(1, 2)} ${rules.selectRange(0, 5)}`]]);
});

// What is known of a locale's region and script. Any tag is a Locale, also one that no service has.
var region = (locale) => line((ask, add) => {
  const own = new Intl.Locale(locale);
  const { firstDay, weekend } = own.getWeekInfo();
  for (const [label, value] of Object.entries({ firstDay, weekend, direction: own.getTextInfo().direction, hourCycles: own.getHourCycles(), calendars: own.getCalendars(), numberingSystems: own.getNumberingSystems(), collations: own.getCollations(), maximal: own.maximize(), minimal: own.minimize() })) add(label, value);
});
