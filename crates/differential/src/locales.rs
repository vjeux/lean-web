//! Lines about what a locale writes (`lines.rs`; spec 017 FR4, spec 004 FR6): the names of currencies in every category of its numbers, and of languages, regions, scripts, calendars and fields of
//! dates, units, days in every calendar before and behind each of its eras, ranges, lists, times from now, durations, numbers, and what is known of its region. A locale is asked for the names that its
//! own document in Unicode's locale data has, so each name of the data is looked at where it stands, and some that it inherits.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use numbers::Random;

use crate::lines::CALENDARS;

/// The locales of the data, each with the codes that it has names for.
pub struct Locales {
    all: Vec<Locale>,
    /// The lines that come before all others, in this order: which locales there are.
    first: Vec<String>,
    /// The lines that come next: every one of them once.
    kept: Vec<String>,
}

struct Locale {
    tag: String,
    own: BTreeMap<Named, Vec<String>>,
}

/// What a document has names for, by a code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Named {
    Currency,
    Language,
    Region,
    Script,
    Calendar,
    Unit,
}

/// Where a document has them: the elements around the one whose `type` is the code.
const PLACES: [(Named, &[&str]); 6] = [
    (Named::Currency, &["ldml", "numbers", "currencies", "currency"]),
    (Named::Language, &["ldml", "localeDisplayNames", "languages", "language"]),
    (Named::Region, &["ldml", "localeDisplayNames", "territories", "territory"]),
    (Named::Script, &["ldml", "localeDisplayNames", "scripts", "script"]),
    (Named::Calendar, &["ldml", "dates", "calendars", "calendar"]),
    (Named::Unit, &["ldml", "units", "unitLength", "unit"]),
];

/// The calendars of ECMA-402 that have their texts from one of the data: those of `generic` where the data have none for them. ISO 8601 has the dates of `root` in every locale.
const CALENDARS_OF: [(&str, &[&str]); 12] = [
    ("gregorian", &["gregory", "roc", "japanese", "iso8601"]),
    ("generic", &["buddhist", "coptic", "indian", "persian"]),
    ("japanese", &["japanese"]),
    ("roc", &["roc"]),
    ("buddhist", &["buddhist"]),
    ("chinese", &["chinese", "dangi"]),
    ("hebrew", &["hebrew"]),
    ("islamic", &["islamic-civil", "islamic-tbla", "islamic-umalqura", "islamic"]),
    ("ethiopic", &["ethiopic", "ethioaa"]),
    ("coptic", &["coptic"]),
    ("indian", &["indian"]),
    ("persian", &["persian"]),
];

/// What `Intl.DisplayNames` calls them; the names of currencies are looked at beside numbers, too.
const TYPES: [(Named, &str); 4] = [
    (Named::Currency, "currency"),
    (Named::Language, "language"),
    (Named::Region, "region"),
    (Named::Script, "script"),
];

/// The documents that are no locale of a List (ECMA-402 §9.1).
const NO_LOCALES: [&str; 2] = ["root", "en_US_POSIX"];

/// How many codes one line asks for: beside numbers each takes a hundred thousand steps, and by itself a few thousand.
const CURRENCIES: usize = 8;
const CODES: usize = 25;

/// How many locales one line asks each service for.
const TAGS: usize = 10;

/// Tags that the library of the engines has other locales for, by lists of its own, and no document of the data.
const OTHERS: &str = "ars no-NO no-SJ no-NY en-NH en-RH in-ID iw-IL ks-IN ku-SY mni-IN pa-PK sat-IN sd-PK sh-BA sr-CS sr-XK sr-YU tl-PH uz-AF yue-CN yue-HK zh-TW";

/// See `Locales::step`.
const STEP: usize = 7919;

/// The units of ECMA-402 §6.6.2 that a line asks for, and some quotients of two.
const UNITS: [&str; 6] = [
    "acre bit byte celsius centimeter day degree fahrenheit",
    "fluid-ounce foot gallon gigabit gigabyte gram hectare hour",
    "inch kilobit kilobyte kilogram kilometer liter megabit megabyte",
    "meter microsecond mile mile-scandinavian milliliter millimeter millisecond minute",
    "month nanosecond ounce percent petabyte pound second stone",
    "terabit terabyte week yard year kilometer-per-hour liter-per-kilometer meter-per-second",
];

/// Days in milliseconds, by calendar: one before its first year or era, some behind it, and one of today. Those of Japan are on both sides of the first eras that the locale data have, too.
const DAYS: [(&str, &str); 2] = [
    (
        "japanese",
        "-62_198_755_200_000, -41_790_000_000_000, -40_000_000_000_000, -3_193_257_600_000, 1_767_225_600_000",
    ),
    (
        "",
        "-125_000_000_000_000, -62_198_755_200_000, -42_500_000_000_000, -1_830_000_000_000, 1_767_225_600_000",
    ),
];

impl Locales {
    /// From the file that `cldr data` writes, which the semantics' runner reads, too.
    pub fn load(file: &Path) -> Result<Locales> {
        let text = std::fs::read_to_string(file).with_context(|| format!("reading {}", file.display()))?;
        Locales::of(&text).with_context(|| format!("reading {}", file.display()))
    }

    fn of(text: &str) -> Result<Locales> {
        let mut rest = text.split_inclusive('\n');
        let head: Vec<&str> = rest.next().unwrap_or_default().trim_end().split('\t').collect();
        let [_, _, count] = head[..] else { anyhow::bail!("this is no locale data") };
        let index: Vec<&str> = rest.by_ref().take(count.parse()?).collect();
        let start = text.len() - rest.map(str::len).sum::<usize>();
        let mut all = Vec::new();
        for line in index {
            let fields: Vec<&str> = line.trim_end().split('\t').collect();
            let [name, at, length] = fields[..] else { anyhow::bail!("`{line}` is no line of the index") };
            let Some(name) = name.strip_prefix("main/").filter(|name| !NO_LOCALES.contains(name)) else {
                continue;
            };
            let from = start + at.parse::<usize>()?;
            let document =
                text.get(from..from + length.parse::<usize>()?).context("a document is cut off")?;
            all.push(Locale { tag: name.replace('_', "-"), own: named(document) });
        }
        ensure!(!all.is_empty(), "there are no locales");
        let kept = all.iter().flat_map(Locale::lines).collect();
        let first = available(&all);
        Ok(Locales { all, first, kept })
    }

    /// How many lines come before those that nobody has written down, each of them once.
    pub fn kept(&self) -> usize {
        self.first.len() + self.kept.len()
    }

    /// How far the next line is from the last one among those that come first: a prime, with which every line has its turn unless it divides their number.
    fn step(&self) -> usize {
        if self.kept.len().is_multiple_of(STEP) { 1 } else { STEP }
    }

    /// The line at this place among those that come first, or else a new one: codes of any locale, asked of any other one. The first ones go through all locales again and again, so that a run that ends early has seen something of each.
    pub fn line(&self, at: usize, random: &mut Random) -> String {
        if let Some(line) = self.first.get(at) {
            return line.clone();
        }
        let at = at - self.first.len();
        if at < self.kept.len() {
            return self.kept[at * self.step() % self.kept.len()].clone();
        }
        let mut below = |n: usize| usize::try_from(random.below(n as u64)).unwrap_or(0);
        let locale = &self.all[below(self.all.len())];
        let calendar = CALENDARS[below(CALENDARS.len())];
        // Days from the year -4000 to the year 6000, and ranges up to a thousand years.
        let from = -188_000_000_000_000 + i64::try_from(below(315_000_000)).unwrap_or(0) * 1_000_000;
        let length = [1, 40, 400, 400_000][below(4)] * 86_400_000 * i64::try_from(1 + below(3)).unwrap_or(1);
        match below(3) {
            0 => format!("days('{}', '{calendar}', {from}, {})", locale.tag, from + length),
            1 => format!("range('{}', '{calendar}', {from}, {})", locale.tag, from + length),
            _ => {
                let (named, kind) = TYPES[below(TYPES.len())];
                let codes: Vec<&String> =
                    self.all.iter().filter_map(|other| other.own.get(&named)).flatten().collect();
                let some: Vec<&str> = (0..CURRENCIES).map(|_| codes[below(codes.len())].as_str()).collect();
                match (named, below(2)) {
                    (Named::Currency, 0) => format!("currencies('{}', '{}')", locale.tag, some.join(" ")),
                    _ => format!("names('{}', '{kind}', '{}')", locale.tag, some.join(" ")),
                }
            }
        }
    }
}

/// Which locales each service has (ECMA-402 §9.1), for each document of the data, for what is left of its tag without the script and with the language alone, for every language that some document has a name for, and for some other tags.
/// An engine can lack a locale that is here, or have one that is not: a text of a locale says nothing of that.
fn available(all: &[Locale]) -> Vec<String> {
    let mut tags: BTreeSet<String> = OTHERS.split(' ').map(str::to_string).collect();
    for locale in all {
        let subtags: Vec<&str> = locale.tag.split('-').collect();
        tags.insert(subtags[0].to_string());
        if let [language, script, more @ ..] = &subtags[..]
            && script.len() == 4
            && !more.is_empty()
        {
            tags.insert(format!("{language}-{}", more.join("-")));
        }
        tags.insert(locale.tag.clone());
        tags.extend(locale.own.get(&Named::Language).into_iter().flatten().cloned());
    }
    let tags: Vec<&str> = tags.iter().map(String::as_str).collect();
    tags.chunks(TAGS).map(|some| format!("available('{}')", some.join(" "))).collect()
}

impl Locale {
    /// What is asked of a locale once: whatever its document has, and what every locale has beside that.
    fn lines(&self) -> Vec<String> {
        let tag = &self.tag;
        let codes = |named: Named| self.own.get(&named).map_or(&[][..], Vec::as_slice);
        let mut found: Vec<String> =
            ["texts", "amounts", "region"].map(|what| format!("{what}('{tag}')")).to_vec();
        found.push(format!("hours('{tag}', 1_767_229_261_000, 1_767_279_600_000)"));
        if !codes(Named::Unit).is_empty() {
            found.extend(UNITS.iter().map(|units| format!("units('{tag}', '{units}')")));
        }
        let has = |name: &str| codes(Named::Calendar).iter().any(|own| own == name);
        let own = CALENDARS_OF.iter().filter(|(name, _)| has(name)).flat_map(|(_, calendars)| *calendars);
        for calendar in own.copied().chain(["gregory"]).collect::<BTreeSet<_>>() {
            let (_, days) = DAYS.iter().find(|(own, _)| *own == calendar).unwrap_or(&DAYS[1]);
            found.push(format!("days('{tag}', '{calendar}', {days})"));
            found.push(format!("range('{tag}', '{calendar}', 1_546_300_800_000, 1_767_225_600_000)"));
            found.push(format!("fields('{tag}', '{calendar}', 1_767_225_600_000)"));
        }
        let some = codes(Named::Currency).chunks(CURRENCIES);
        found.extend(some.map(|codes| format!("currencies('{tag}', '{}')", codes.join(" "))));
        for (named, kind) in TYPES {
            let some = codes(named).chunks(CODES);
            found.extend(some.map(|codes| format!("names('{tag}', '{kind}', '{}')", codes.join(" "))));
        }
        found
    }
}

/// The codes that a document has names for, in its order.
fn named(document: &str) -> BTreeMap<Named, Vec<String>> {
    let mut found: BTreeMap<Named, Vec<String>> = BTreeMap::new();
    let mut around: Vec<&str> = Vec::new();
    for line in document.lines() {
        let mut fields = line.split('\t');
        let (depth, element) = (fields.next().and_then(|depth| depth.parse::<usize>().ok()), fields.next());
        let (Some(depth), Some(element)) = (depth, element) else { continue };
        around.truncate(depth);
        around.push(element);
        let Some((named, _)) = PLACES.iter().find(|(_, place)| around == *place) else { continue };
        let code = fields.find_map(|field| field.strip_prefix("@type="));
        let codes = found.entry(*named).or_default();
        // Another form of a name has the same code: `alt="short"`.
        if let Some(code) = code.map(|code| code.replace('_', "-")).filter(|code| !codes.contains(code)) {
            codes.push(code);
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two locales and what every one inherits from, as `cldr data` writes them.
    fn data() -> String {
        let documents = [
            (
                "main/de",
                "0\tldml\n1\tlocaleDisplayNames\n2\tlanguages\n3\tlanguage\t@type=en_GB\t\"Englisch\n2\tterritories\n3\tterritory\t@type=DE\t\"Deutschland\n3\tterritory\t@alt=short\t@type=DE\t\"D\n1\tdates\n2\tcalendars\n3\tcalendar\t@type=islamic\n1\tnumbers\n2\tcurrencies\n3\tcurrency\t@type=EUR\n4\tdisplayName\t\"Euro\n3\tcurrency\t@type=USD\n1\tunits\n2\tunitLength\t@type=long\n3\tunit\t@type=length-foot\n",
            ),
            ("main/root", "0\tldml\n"),
            ("main/zh_Hant_HK", "0\tldml\n"),
            ("supplemental/a", "0\ta\n"),
        ];
        let mut index = format!("cldr\t1\t{}\n", documents.len());
        let mut at = 0;
        for (name, text) in documents {
            index += &format!("{name}\t{at}\t{}\n", text.len());
            at += text.len();
        }
        index + &documents.map(|(_, text)| text).concat()
    }

    /// spec 004 FR6, spec 017 FR4: each locale of the data is asked once for each name that its own document has, for its calendars and its units, before new lines come.
    #[test]
    fn every_name_of_the_data_is_asked_for() {
        let locales = Locales::of(&data()).unwrap();
        let tags: Vec<&str> = locales.all.iter().map(|locale| locale.tag.as_str()).collect();
        assert_eq!(tags, ["de", "zh-Hant-HK"]);
        let begin_with = |begin: &str| locales.kept.iter().filter(|line| line.starts_with(begin)).count();
        for line in [
            "currencies('de', 'EUR USD')",
            "names('de', 'currency', 'EUR USD')",
            "names('de', 'region', 'DE')",
            "names('de', 'language', 'en-GB')",
            "texts('zh-Hant-HK')",
        ] {
            assert_eq!(locales.kept.iter().filter(|own| *own == line).count(), 1, "{line}");
        }
        for (calendar, count) in [("islamic-civil", 1), ("islamic", 1), ("gregory", 1), ("hebrew", 0)] {
            assert_eq!(begin_with(&format!("days('de', '{calendar}'")), count, "{calendar}");
        }
        assert_eq!(
            [begin_with("units('de'"), begin_with("units('zh"), begin_with("days('zh")],
            [UNITS.len(), 0, 1]
        );
        let behind = locales.kept();
        assert_eq!(locales.line(behind, &mut Random(7)), locales.line(behind, &mut Random(7)));
        // Each of them has its turn, whatever their order is.
        let all: BTreeSet<String> = (0..behind).map(|at| locales.line(at, &mut Random(7))).collect();
        assert_eq!(all, locales.first.iter().chain(&locales.kept).cloned().collect());
        assert_eq!(all.len(), locales.kept());
        let many = Locales {
            all: Vec::new(),
            first: Vec::new(),
            kept: (0..STEP).map(|line| line.to_string()).collect(),
        };
        assert_eq!((0..STEP).map(|at| many.line(at, &mut Random(7))).collect::<BTreeSet<_>>().len(), STEP);
    }

    /// spec 004 FR6, spec 017 FR4: the texts of every calendar that ECMA-402 has are asked for where a document of the data has some.
    #[test]
    fn every_calendar_has_its_texts_from_the_data() {
        for calendar in CALENDARS.into_iter().chain(["iso8601"]) {
            assert!(CALENDARS_OF.iter().any(|(_, calendars)| calendars.contains(&calendar)), "{calendar}");
        }
    }
}
