//! Which lines of `lines.rs` the rows of `docs/disagreements.md` about Temporal explain. Each looks at what the line is and at what comes
//! of it on both sides, so that anything else that differs in a line of the same kind is a new difference.

use crate::lines::{About, CALENDARS};

/// The row that says why an engine does something else with a line.
pub fn known(about: About, engine: &str, line: &str, ours: &str, theirs: &str) -> Option<&'static str> {
    if about == About::Years {
        return if engine == "javascriptcore" { year(line) } else { None };
    }
    let texts = texts(line);
    match engine {
        "v8" => v8(line, &texts, ours, theirs),
        "spidermonkey" => spidermonkey(line, ours, theirs),
        "javascriptcore" => javascriptcore(line, &texts, ours, theirs),
        _ => None,
    }
}

/// What `rows::known` has instead for a text of a locale is in `locale_rows.rs`.
const REFUSED: &str = "RangeError";

fn v8(line: &str, texts: &[Text], ours: &str, theirs: &str) -> Option<&'static str> {
    let is_any = |is: fn(&str) -> bool| texts.iter().any(|text| is(&text.text));
    if ours == "TypeError" && theirs == REFUSED && line.contains("PlainMonthDay.from(") {
        return Some("temporal-missing-before-contradicting");
    }
    if theirs == REFUSED {
        if texts.iter().any(|text| text.is_a_time() && begins_like_a_day(&text.text)) {
            return Some("temporal-times-that-look-like-a-day");
        }
        return is_any(has_a_short_part).then_some("temporal-short-annotations");
    }
    if ours != REFUSED {
        return None;
    }
    let is_alone = line.contains("PlainYearMonth.from(") || line.contains("PlainMonthDay.from(");
    if is_alone && is_any(has_more_behind_brackets) {
        return Some("temporal-after-the-annotations");
    }
    if is_any(has_a_unit_twice) {
        return Some("temporal-duration-with-a-unit-twice");
    }
    if is_any(has_an_empty_part) {
        return Some("temporal-empty-parts-of-annotations");
    }
    // A time and a point in time have no calendar, and a date that of the first annotation that names one.
    let has_one_more = |text: &Text| {
        let is_without = text.is_a_time() || text.before.ends_with("Instant.from(");
        has_one_character_more(&text.text, is_without)
    };
    texts.iter().any(has_one_more).then_some("temporal-names-in-annotations")
}

fn spidermonkey(line: &str, ours: &str, theirs: &str) -> Option<&'static str> {
    if ours == REFUSED
        && [line, theirs].iter().any(|text| text.contains("-271821-04-19T") || text.contains("-8.64e15"))
    {
        let is_behind = line.contains("[-") || line.contains("'-") || theirs.contains("[-");
        return is_behind.then_some("temporal-first-day-behind-utc");
    }
    let has_a_year = line.contains("PlainMonthDay.from(")
        || (line.contains("toPlainMonthDay().with(") && line.contains("year:"));
    if has_a_year && theirs == REFUSED && (line.contains("275760") || line.contains("-271821")) {
        return Some("temporal-month-and-day-of-the-last-year");
    }
    (has_a_year && theirs.contains('L') && !ours.contains('L')).then_some("temporal-leap-month-of-a-year")
}

fn javascriptcore(line: &str, texts: &[Text], ours: &str, theirs: &str) -> Option<&'static str> {
    let has_nine_digits =
        line.contains("fractionalSecondDigits: 9") || line.contains("smallestUnit: 'nanosecond");
    if has_nine_digits && is_balanced(ours, theirs) {
        return Some("temporal-duration-with-nine-digits");
    }
    if theirs == REFUSED && texts.iter().any(|text| has_no_name_of_a_calendar(&text.text)) {
        return Some("temporal-calendars-that-nobody-asks-for");
    }
    if ours == REFUSED && texts.iter().any(|text| has_an_empty_part(&text.text)) {
        return Some("temporal-empty-parts-of-annotations");
    }
    if theirs == REFUSED && is_at_an_end_of_time(line) {
        if matches!(ours, "1" | "-1") && line.contains("Duration.compare(") {
            return Some("temporal-days-of-a-comparison");
        }
        if ours != REFUSED
            && [".until(", ".since(", ".round(", ".total("].iter().any(|own| line.contains(own))
        {
            return Some("temporal-rounding-at-the-ends-of-time");
        }
    }
    if has_a_hebrew_month_too_many(line, ours, theirs) {
        return Some("temporal-hebrew-months-of-nineteen-years");
    }
    if is_another_number_of_months(line, ours, theirs) || is_another_number_of_years(line, ours, theirs) {
        return Some("temporal-months-of-a-duration");
    }
    let is_json = line.contains("JSON.stringify(") || line.ends_with(".toJSON()");
    // What is another day in both is about the calendar.
    if is_json && ours.contains("[u-ca=") && without_calendars(ours) == without_calendars(theirs) {
        return Some("temporal-calendar-in-json");
    }
    calendar(line, ours, theirs)
}

/// The row for a year of a calendar that JavaScriptCore has otherwise.
fn year(line: &str) -> Option<&'static str> {
    let (calendar, year) = line.strip_prefix("year('")?.strip_suffix(')')?.split_once("', ")?;
    let year: i64 = year.parse().ok()?;
    match calendar {
        "chinese" | "dangi" => {
            let (_, published, others) = PUBLISHED.iter().find(|(name, ..)| *name == calendar)?;
            match (published.contains(&year), others.contains(&year)) {
                (true, true) => Some("temporal-published-years"),
                (true, false) => None,
                (false, _) => Some("temporal-years-that-nobody-published"),
            }
        }
        "persian" | "islamic-civil" | "islamic-tbla" | "islamic-umalqura" if year < 0 => {
            Some("temporal-years-before-one")
        }
        "hebrew" if year <= 0 => Some("temporal-years-before-one"),
        "hebrew" if [88_369, 88_370, 193_150, 193_151].contains(&year) => Some("temporal-far-hebrew-years"),
        _ => None,
    }
}

/// The calendars whose years were published, from the first to the last of those, and the ones among them that JavaScriptCore has otherwise.
const PUBLISHED: [(&str, std::ops::RangeInclusive<i64>, &[i64]); 2] = [
    (
        "chinese",
        1900..=2100,
        &[1917, 1922, 1953, 1954, 1955, 1987, 1998, 2012, 2018, 2026, 2027, 2029, 2030, 2057, 2070],
    ),
    ("dangi", 1900..=2050, &[2017]),
];

/// The row for a call about a day in one of these calendars.
fn calendar(line: &str, ours: &str, theirs: &str) -> Option<&'static str> {
    let is_in = |name: &str| line.contains(&format!("'{name}")) || line.contains(&format!("u-ca={name}"));
    let named = years(&[line, ours, theirs]).into_iter().map(|(year, _)| year);
    let years: Vec<i64> = named.chain(years_on_the_way(line)).collect();
    for (_, published, others) in PUBLISHED.iter().filter(|(name, ..)| is_in(name)) {
        // A year of these calendars begins in one of ISO 8601, and ends in the next.
        if years.iter().any(|year| others.iter().any(|other| other.abs_diff(*year) <= 1)) {
            return Some("temporal-published-years");
        }
        if years.iter().any(|year| !(published.start() + 1..=*published.end()).contains(year)) {
            return Some("temporal-years-that-nobody-published");
        }
    }
    if is_in("hebrew") && years.iter().any(|year| matches!(year, 84_608..=84_611 | 189_390..=189_393)) {
        return Some("temporal-far-hebrew-years");
    }
    // Year 0 of these ends in the year 622, and that of the Hebrew calendar in -3760. A year of the calendar itself is no year of ISO 8601.
    let least = years_of(&[line, ours, theirs]).into_iter().min();
    let own = own_years_of(&[line, ours, theirs]);
    let is_old = |last: i64, own_last: i64| {
        least.is_some_and(|least| least <= last) || own.iter().any(|year| *year <= own_last)
    };
    let is_old =
        ((is_in("persian") || is_in("islamic-")) && is_old(622, -1)) || (is_in("hebrew") && is_old(-3760, 0));
    is_old.then_some("temporal-years-before-one")
}

/// Whether a line has a date or a point in time so close to the first or the last one that the longest duration of `temporal.txt`,
/// 27 years, leads over the end.
fn is_at_an_end_of_time(line: &str) -> bool {
    line.contains("8.64e15") || years_of(&[line]).iter().any(|year| matches!(year, 275_732.. | ..=-271_793))
}

/// The calendar with other months than ISO 8601 that a line names. The months of the Indian and the Persian one are as in the others: JavaScriptCore
/// counts them as all do.
fn with_other_months(line: &str) -> Option<&'static str> {
    const LIKE_ISO: [&str; 6] = ["gregory", "japanese", "buddhist", "roc", "indian", "persian"];
    let is_named =
        |name: &str| line.contains(&format!("'{name}'")) || line.contains(&format!("u-ca={name}]"));
    CALENDARS.into_iter().filter(|name| !LIKE_ISO.contains(name)).find(|name| is_named(name))
}

/// Whether both are a number of months in such a calendar, and as far from each other as JavaScriptCore gets for a duration up to 27 years: in 45,000 of
/// them 0.2 months and one in ten thousand, a hundredth in the Hebrew calendar, and a third where the last month of a year has five or six days.
fn is_another_number_of_months(line: &str, ours: &str, theirs: &str) -> bool {
    let (Some(calendar), Ok(ours), Ok(theirs)) =
        (with_other_months(line), ours.parse::<f64>(), theirs.parse::<f64>())
    else {
        return false;
    };
    if !line.contains(".total({ unit: 'month") {
        return false;
    }
    let most = match calendar {
        "coptic" | "ethiopic" | "ethioaa" => 1.0 + ours.abs() / 2.8,
        "hebrew" => 0.2 + ours.abs() / 100.0,
        _ => 0.2 + ours.abs() / 1000.0,
    };
    (ours - theirs).abs() <= most
}

/// Whether both are a number of years in a calendar, and as far from each other as JavaScriptCore gets. It takes a year for as long as one of ISO 8601, 365.2425 days, to say how many are whole, and counts all that is left
/// in years as long as the one where those end. So one year in 34 is left in an Islamic calendar, with 354 or 355 days, which makes one in 18,800 years. In the others the years are as long on average but for
/// one in 85,000 of the Hebrew calendar and one in 49,000 of the Coptic ones, so mostly one is left at most, near its end: of 353 to 385 days where there are leap months, and of 365 or 366 in the others.
fn is_another_number_of_years(line: &str, ours: &str, theirs: &str) -> bool {
    let is_named =
        |name: &&str| line.contains(&format!("'{name}'")) || line.contains(&format!("u-ca={name}]"));
    let (Some(calendar), Ok(ours), Ok(theirs)) =
        (CALENDARS.into_iter().find(is_named), ours.parse::<f64>(), theirs.parse::<f64>())
    else {
        return false;
    };
    let most = match calendar {
        "islamic-civil" | "islamic-tbla" | "islamic-umalqura" => 0.003 + ours.abs() / 18_500.0,
        "chinese" | "dangi" | "hebrew" => 0.1 + ours.abs() / 900_000.0,
        "coptic" | "ethiopic" | "ethioaa" | "persian" | "indian" => 0.003 + ours.abs() / 1.0e7,
        _ => return false,
    };
    line.contains(".total({ unit: 'year") && (ours - theirs).abs() <= most
}

/// Whether both are the months between two days of the Hebrew calendar where JavaScriptCore counts one too many at times: 222 to 234 months, up to
/// nineteen years, after which the years of this calendar are as before, or 235 more for each nineteen years more. It refuses what is left then, and
/// gives the month too many where no days are asked for.
fn has_a_hebrew_month_too_many(line: &str, ours: &str, theirs: &str) -> bool {
    // A line can have the second day in front of what is between the two.
    let months = |text: &str| -> Option<f64> {
        let text = text.rsplit(' ').next()?.trim_start_matches('-');
        let months = text.strip_prefix('P').and_then(|rest| rest.split_once('M')).map(|(months, _)| months);
        months.unwrap_or(text).parse().ok()
    };
    let Some(own) = months(ours).filter(|own| (222.0..235.0).contains(&(own % 235.0))) else { return false };
    let is_one_more = ours.ends_with('M') && theirs.ends_with('M') && months(theirs) == Some(own + 1.0);
    with_other_months(line) == Some("hebrew") && (theirs == REFUSED || is_one_more)
}

/// The years that a line with a length leads to: the one after its years and months, where the days are added, and the one after those. `1989-11-01` and `{ years: 29, days: 999 }` lead to 2018
/// and then to 2021, and only the last is in what comes of it; where a duration is counted from a day on, none is.
fn years_on_the_way(line: &str) -> Vec<i64> {
    let Some(parts) = length(line) else { return Vec::new() };
    // In years, each of the units: only which year it is matters.
    let units = [1.0, 1.0 / 12.0, 7.0 / 365.0, 1.0 / 365.0]
        .into_iter()
        .chain([1.0, 60.0, 3600.0, 3.6e6, 3.6e9, 3.6e12].map(|n| 1.0 / 8760.0 / n));
    let sign = if line.contains(".subtract(") { -1.0 } else { 1.0 };
    let parts: Vec<f64> = parts.into_iter().zip(units).map(|(part, unit)| sign * part * unit).collect();
    let (way, end) = (parts[..2].iter().sum::<f64>(), parts.iter().sum::<f64>());
    let year = |year: i64, more: f64| year.saturating_add(more as i64);
    years_of(&[line]).into_iter().flat_map(|from| [year(from, way), year(from, end)]).collect()
}

/// The units of a length from years to nanoseconds, as fields, as `Temporal.Duration` takes them, and by their letters in a text, before the `T` and behind it.
const UNITS: [&str; 10] = [
    "years",
    "months",
    "weeks",
    "days",
    "hours",
    "minutes",
    "seconds",
    "milliseconds",
    "microseconds",
    "nanoseconds",
];
const LETTERS: [[&str; 4]; 2] = [["Y", "M", "W", "D"], ["H", "M", "S", ""]];

/// How many of each unit the length has that a line has: as fields, as a text, or in the order in which `Temporal.Duration` takes them.
fn length(line: &str) -> Option<[f64; 10]> {
    let number = |text: &str| -> f64 {
        let end = text.char_indices().find(|(i, c)| !(c.is_ascii_digit() || *i == 0 && *c == '-'));
        text[..end.map_or(text.len(), |(end, _)| end)].parse().unwrap_or(0.0)
    };
    if let Some((_, values)) = line.split_once("Temporal.Duration(") {
        let values = values.split(')').next().unwrap_or_default();
        let mut values = values.split(',').map(|value| number(value.trim()));
        return Some(UNITS.map(|_| values.next().unwrap_or(0.0)));
    }
    let fields = UNITS.map(|name| line.split_once(&format!("{name}: ")).map(|(_, rest)| number(rest)));
    if fields.iter().any(Option::is_some) {
        return Some(fields.map(|field| field.unwrap_or(0.0)));
    }
    let (before, text) = line.split('\'').find_map(|text| text.split_once(['P', 'p']))?;
    if !matches!(before, "" | "+" | "-" | "\\u2212") {
        return None;
    }
    let sign = if before.is_empty() || before == "+" { 1.0 } else { -1.0 };
    let text = text.to_ascii_uppercase();
    let (days, time) = text.split_once('T').unwrap_or((&text, ""));
    let part = |text: &str, letter: &str| {
        let digits = text.split_once(letter).map_or("", |(before, _)| before);
        // What is behind the point of a number is less than one.
        let digits = digits.split(['.', ',']).next().unwrap_or_default();
        let start = digits.rfind(|c: char| !c.is_ascii_digit()).map_or(0, |at| at + 1);
        sign * number(&digits[start..])
    };
    let [days, time] = [(days, LETTERS[0]), (time, LETTERS[1])]
        .map(|(text, letters)| letters.map(|letter| part(text, letter)));
    let all: Vec<f64> = days.into_iter().chain(time).chain([0.0; 2]).collect();
    all.try_into().ok()
}

/// The years of ISO 8601 that some texts name: those of the dates in them.
fn years_of(texts: &[&str]) -> Vec<i64> {
    years(texts).into_iter().filter(|(_, is_own)| !is_own).map(|(year, _)| year).collect()
}

/// The years of their own calendar that some texts name: those of a day in it, `//2018/10/M10`, and those of a field.
fn own_years_of(texts: &[&str]) -> Vec<i64> {
    years(texts).into_iter().filter(|(_, is_own)| *is_own).map(|(year, _)| year).collect()
}

/// The years that some texts name, and whether each is one of another calendar.
fn years(texts: &[&str]) -> Vec<(i64, bool)> {
    let mut found = Vec::new();
    for text in texts {
        let mut from = 0;
        while let Some(at) = text[from..].find(|c: char| c.is_ascii_digit()) {
            let start = from + at;
            let end = text[start..].find(|c: char| !c.is_ascii_digit()).map_or(text.len(), |end| start + end);
            let (before, after) = (&text[..start], &text[end..]);
            let is_date = matches!(end - start, 4 | 6) && after.starts_with('-');
            // `//2018/10/M10`: the first of the three.
            let is_field = before.trim_end_matches('-').ends_with("//") && after.starts_with('/');
            let is_named = before.trim_end_matches('-').ends_with("ear: ");
            // `'20180204'` and `'-0020180204'` are dates, too.
            let is_text = before.trim_end_matches(['+', '-']).ends_with('\'');
            let digits = match end - start {
                8 | 10 if is_text => end - start - 4,
                own => own,
            };
            if (is_date || is_field || is_named || digits < end - start)
                && let Ok(year) = text[start..start + digits].parse::<i64>()
            {
                found.push((if before.ends_with('-') { -year } else { year }, is_field || is_named));
            }
            from = end;
        }
    }
    found
}

/// A string of a line.
struct Text {
    /// The code in front of it.
    before: String,
    text: String,
}

impl Text {
    /// Whether it is read as a time. Behind a date there is a `T` in front of it.
    fn is_a_time(&self) -> bool {
        let before = &self.before;
        ["PlainTime.from(", "toPlainDateTime(", "withPlainTime(", "plainTime: "]
            .iter()
            .any(|own| before.ends_with(own))
    }
}

/// The strings of a line. One that `broken` changes is what comes of that.
fn texts(line: &str) -> Vec<Text> {
    let mut found = Vec::new();
    let mut parts = line.split('\'');
    while let (Some(before), Some(text)) = (parts.next(), parts.next()) {
        let Some(before) = before.strip_suffix("broken(") else {
            found.push(Text { before: before.to_string(), text: text.to_string() });
            continue;
        };
        let place = parts.next().and_then(|between| between.trim_matches([',', ' ']).parse::<usize>().ok());
        let (Some(place), Some(change)) = (place, parts.next()) else { break };
        let place = place % (text.chars().count() + 1);
        let gone = usize::from(change.is_empty());
        let first: String = text.chars().take(place).collect();
        let rest: String = text.chars().skip(place + gone).collect();
        found.push(Text {
            before: before.to_string(),
            text: first + &change.replace("\\u2212", "\u{2212}") + &rest,
        });
    }
    found
}

/// Whether a time begins with a month and a day in four digits, or with a year and a month in six, a `-` in front of the month or not. V8
/// takes 0 for a day.
fn begins_like_a_day(text: &str) -> bool {
    let first = text.find(|c: char| !c.is_ascii_digit() && c != '-').map_or(text, |end| &text[..end]);
    let digits: String = first.chars().filter(char::is_ascii_digit).collect();
    let number = |from: usize, to: usize| digits.get(from..to).and_then(|own| own.parse::<usize>().ok());
    let is_a_month = |month: usize| (1..=12).contains(&month);
    let days = [0, 31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
    let is_a_day =
        number(0, 2).zip(number(2, 4)).is_some_and(|(month, day)| is_a_month(month) && day <= days[month]);
    is_a_day || number(4, 6).is_some_and(is_a_month)
}

/// What stands in the brackets of a text, without the `!`: up to the next `]`, whatever is before that. One beside the `=` is a character of the key
/// or of the value.
fn annotations(text: &str) -> Vec<&str> {
    let mut found = Vec::new();
    let mut rest = text;
    while let Some((_, own)) = rest.split_once('[') {
        let Some(mut end) = own.find(']') else { break };
        if (own[..end].ends_with('=') || own[end + 1..].starts_with('='))
            && let Some(next) = own[end + 1..].find(']')
        {
            end += 1 + next;
        }
        found.push(own[..end].trim_start_matches('!'));
        rest = &own[end + 1..];
    }
    found
}

/// The values of the annotations that have a key, each with its key.
fn values(text: &str) -> impl Iterator<Item = (&str, &str)> {
    annotations(text).into_iter().filter_map(|own| own.split_once('='))
}

/// Whether a text is a duration that has a unit of its date twice, or one of its time.
fn has_a_unit_twice(text: &str) -> bool {
    let Some(text) = text.trim_start_matches(['+', '-', '\u{2212}']).strip_prefix('P') else { return false };
    text.split('T').any(|part| {
        let units: Vec<char> = part.chars().filter(char::is_ascii_uppercase).collect();
        units.windows(2).any(|two| two[0] == two[1])
    })
}

/// Whether the key of an annotation, its value or a part of that has one character.
fn has_a_short_part(text: &str) -> bool {
    values(text).any(|(key, value)| {
        key.chars().count() == 1 || value.split('-').any(|part| part.chars().count() == 1)
    })
}

/// Whether a value has a part with nothing in it.
fn has_an_empty_part(text: &str) -> bool {
    values(text).any(|(_, value)| value.split('-').any(str::is_empty))
}

/// Whether something stands behind the brackets, or something in brackets that nothing closes.
fn has_more_behind_brackets(text: &str) -> bool {
    let Some(at) = text.find('[') else { return false };
    let mut rest = &text[at..];
    while let Some((_, after)) = rest.strip_prefix('[').and_then(|own| own.split_once(']')) {
        rest = after;
    }
    !rest.is_empty()
}

/// Whether a key, a value or the name of a time zone ends with a character that it cannot have, or a value begins with one. The calendar
/// that is asked for, the first one unless `is_without`, has none.
fn has_one_character_more(text: &str, is_without: bool) -> bool {
    let mut is_asked_for = !is_without;
    annotations(text).into_iter().any(|own| {
        let is_none = |c: char| !c.is_ascii_alphanumeric();
        match own.split_once('=') {
            Some(("u-ca", _)) if std::mem::take(&mut is_asked_for) => false,
            Some((key, value)) => {
                key.ends_with(|c: char| is_none(c) || c.is_ascii_uppercase())
                    || value.split('-').any(|part| part.starts_with(is_none))
                    || value.ends_with(is_none)
            }
            None => own.ends_with(is_none),
        }
    })
}

/// Whether the annotation `u-ca` has a value that JavaScriptCore takes for the name of no calendar: with a part of fewer than three characters or of
/// more than eight.
fn has_no_name_of_a_calendar(text: &str) -> bool {
    let parts = values(text).filter(|(key, _)| *key == "u-ca").flat_map(|(_, value)| value.split('-'));
    parts.into_iter().any(|part| !(3..=8).contains(&part.len()))
}

/// A text without its annotations that name a calendar.
fn without_calendars(text: &str) -> String {
    let mut parts = text.split("[u-ca=");
    let first = parts.next().unwrap_or_default().to_string();
    parts.filter_map(|part| part.split_once(']')).fold(first, |text, (_, rest)| text + rest)
}

/// Whether two texts are the same duration, with another number of days, hours, minutes and seconds.
fn is_balanced(ours: &str, theirs: &str) -> bool {
    // The years, months and weeks as they stand, and the rest in nanoseconds.
    let read = |text: &str| -> Option<(String, i128)> {
        let (days, time) = text.split_once('T').unwrap_or((text, ""));
        let (long, days) = days.split_at(days.rfind(['P', 'Y', 'M', 'W'])? + 1);
        let mut sum = 0;
        for piece in days
            .split_inclusive('D')
            .chain(time.split_inclusive(['H', 'M', 'S']))
            .filter(|own| !own.is_empty())
        {
            let seconds = match piece.chars().last()? {
                'D' => 86_400,
                'H' => 3600,
                'M' => 60,
                'S' => 1,
                _ => return None,
            };
            let number = piece[..piece.len() - 1].split_once('.').unwrap_or((&piece[..piece.len() - 1], ""));
            let nanoseconds = number.0.parse::<i128>().ok()? * 1_000_000_000
                + format!("{:0<9}", number.1).parse::<i128>().ok()?;
            sum += nanoseconds * seconds;
        }
        Some((long.to_string(), sum))
    };
    ours != theirs && read(ours).is_some_and(|ours| read(theirs) == Some(ours))
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    /// A line, what we say, what an engine says, and the row for it.
    type Example = (&'static str, &'static str, &'static str, Option<&'static str>);

    const V8: &[Example] = &[
        (
            "Temporal.PlainMonthDay.from(fields(day('gregory', '2005-07-28'), { era: own }))",
            "TypeError",
            REFUSED,
            Some("temporal-missing-before-contradicting"),
        ),
        (
            "Temporal.PlainDate.from(fields(day('gregory', '2005-07-28'), { era: own }))",
            "TypeError",
            REFUSED,
            None,
        ),
        (
            "Temporal.PlainTime.from('020059')",
            "02:00:59",
            REFUSED,
            Some("temporal-times-that-look-like-a-day"),
        ),
        (
            "Temporal.PlainTime.from(broken('2023-06-01[+01:00]', 7, ''))",
            "20:23:00",
            REFUSED,
            Some("temporal-times-that-look-like-a-day"),
        ),
        (
            "$date.toPlainDateTime('030059.587')",
            "2020-01-01T03:00:59.587",
            REFUSED,
            Some("temporal-times-that-look-like-a-day"),
        ),
        // 32 is no day, and 56 no month.
        ("Temporal.PlainTime.from('123256')", "12:32:56", REFUSED, None),
        ("Temporal.PlainTime.from('T020059')", "02:00:59", REFUSED, None),
        ("Temporal.PlainDate.from('2020-01-01')", "2020-01-01", REFUSED, None),
        ("Temporal.PlainTime.from('020059')", "02:00:59", "02:00:58", None),
        (
            "Temporal.PlainDate.from('2020-01-01[f=bar]')",
            "2020-01-01",
            REFUSED,
            Some("temporal-short-annotations"),
        ),
        (
            "Temporal.PlainDate.from('2020-01-01[foo=b-ar]')",
            "2020-01-01",
            REFUSED,
            Some("temporal-short-annotations"),
        ),
        ("Temporal.PlainDate.from('2020-01-01[foo=bar]')", "2020-01-01", REFUSED, None),
        (
            "Temporal.PlainMonthDay.from(broken('02-29[+01:00]', 27, ']'))",
            REFUSED,
            "02-29",
            Some("temporal-after-the-annotations"),
        ),
        (
            "Temporal.PlainYearMonth.from('2020-02[+01:00]x')",
            REFUSED,
            "2020-02",
            Some("temporal-after-the-annotations"),
        ),
        ("Temporal.PlainYearMonth.from('2020-02x')", REFUSED, "2020-02", None),
        ("Temporal.PlainDate.from('2020-01-01[+01:00]x')", REFUSED, "2020-01-01", None),
        (
            "Temporal.PlainDate.from('2020-01-01[foo+=bar]')",
            REFUSED,
            "2020-01-01",
            Some("temporal-names-in-annotations"),
        ),
        (
            "Temporal.PlainDate.from('2020-01-01[UTC/]')",
            REFUSED,
            "2020-01-01",
            Some("temporal-names-in-annotations"),
        ),
        (
            "Temporal.PlainDate.from('2020-01-01[foo=bar--baz]')",
            REFUSED,
            "2020-01-01",
            Some("temporal-empty-parts-of-annotations"),
        ),
        ("Temporal.PlainDate.from('2020-01-32')", REFUSED, "2020-01-01", None),
        // A `]` is one character more behind another annotation, and one behind `u-ca` where no calendar is asked for.
        (
            "Temporal.PlainTime.from(broken('2023-12-01T19[utc][!u-ca=iso8601][u-ca=iso8601]', 38, ']'))",
            REFUSED,
            "19:00:00",
            Some("temporal-names-in-annotations"),
        ),
        (
            "Temporal.PlainTime.from('23:59[u-ca=gregory[]')",
            REFUSED,
            "23:59:00",
            Some("temporal-names-in-annotations"),
        ),
        (
            "Temporal.PlainDate.from('2020-01-01[u-ca=roc][u-ca=]roc]')",
            REFUSED,
            "0109-01-01",
            Some("temporal-names-in-annotations"),
        ),
        (
            "Temporal.PlainTime.from(broken('1500[u-ca=islamic-umalqura]', 18, ':'))",
            REFUSED,
            "15:00:00",
            Some("temporal-names-in-annotations"),
        ),
        ("Temporal.PlainTime.from('1500[u-ca=islamic:umalqura]')", REFUSED, "15:00:00", None),
        ("Temporal.PlainDate.from('2020-01-01[u-ca=gregory[]')", REFUSED, "2020-01-01", None),
        ("Temporal.PlainDate.from('2020-01-01[foo=b]ar]')", REFUSED, "2020-01-01", None),
        ("Temporal.Duration.from('P1Y2M2M')", REFUSED, "P1Y2M", Some("temporal-duration-with-a-unit-twice")),
        // The program shows that V8 refuses a larger unit behind a smaller one.
        ("Temporal.Duration.from('P1Y2M3Y')", REFUSED, "P1Y2M", None),
    ];
    const SPIDERMONKEY: &[Example] = &[
        (
            "Temporal.PlainMonthDay.from({ month: 12, day: 3, year: 275760 })",
            "12-03",
            REFUSED,
            Some("temporal-month-and-day-of-the-last-year"),
        ),
        (
            "day('chinese', '1900-01-14').toPlainMonthDay().with({ year: 275760 }, { overflow: 'constrain' })",
            "1972-01-29[u-ca=chinese] M12/14",
            REFUSED,
            Some("temporal-month-and-day-of-the-last-year"),
        ),
        (
            "day('chinese', '1900-01-14').toPlainMonthDay().with({ year: 2760 }, { overflow: 'constrain' })",
            "1972-01-29[u-ca=chinese] M12/14",
            REFUSED,
            None,
        ),
        ("Temporal.PlainMonthDay.from({ month: 12, day: 3, year: 2020 })", "12-03", REFUSED, None),
        (
            "Temporal.PlainMonthDay.from(fields(day('chinese', '2004-04-01'), { monthCode: ['M02L'] }))",
            "x M02/14",
            "x M02L/14",
            Some("temporal-leap-month-of-a-year"),
        ),
        ("Temporal.PlainDate.from({ month: 12, day: 3, year: 275760 })", "12-03", REFUSED, None),
        (
            "Temporal.PlainDate.from('2024-02-29[UTC][u-ca=hebrew]').toPlainMonthDay().with({ year: 2023 })",
            "x M06/20",
            "x M05L/20",
            Some("temporal-leap-month-of-a-year"),
        ),
        (
            "Temporal.PlainDate.from('2024-02-29[UTC][u-ca=hebrew]').toPlainMonthDay().with({ day: 2 })",
            "x M06/20",
            "x M05L/20",
            None,
        ),
        (
            "Temporal.ZonedDateTime.from('-271821-04-19T19:00-05:00[-05:00]')",
            REFUSED,
            "-271821-04-19T19:00:00-05:00[-05:00]",
            Some("temporal-first-day-behind-utc"),
        ),
        (
            "Temporal.ZonedDateTime.from('-271821-04-20T19:00-05:00[-05:00]')",
            REFUSED,
            "-271821-04-20T19:00:00-05:00[-05:00]",
            None,
        ),
    ];
    const JAVASCRIPTCORE: &[Example] = &[
        (
            "$duration.toString({ fractionalSecondDigits: 9 })",
            "P1Y1W56DT30H0.000000000S",
            "P1Y1W57DT6H0.000000000S",
            Some("temporal-duration-with-nine-digits"),
        ),
        (
            "$duration.toString({ fractionalSecondDigits: 9 })",
            "P60DT24H1M60.403000000S",
            "P61DT2M0.403000000S",
            Some("temporal-duration-with-nine-digits"),
        ),
        (
            "$duration.toString({ fractionalSecondDigits: 9 })",
            "P60DT24H1M60.403000000S",
            "P61DT2M0.403000001S",
            None,
        ),
        (
            "$duration.toString({ fractionalSecondDigits: 9 })",
            "P1Y56DT30H0.000000000S",
            "P2Y57DT6H0.000000000S",
            None,
        ),
        ("$duration.toString({ fractionalSecondDigits: 3 })", "P1DT24H0.000S", "P2DT0.000S", None),
        (
            "Temporal.PlainTime.from(broken('23:59[u-ca=iso8601]', 12, '-'))",
            "23:59:00",
            REFUSED,
            Some("temporal-calendars-that-nobody-asks-for"),
        ),
        ("Temporal.PlainTime.from('23:59[u-ca=hebrew]')", "23:59:00", REFUSED, None),
        (
            "JSON.stringify([$datetime, $datetime])",
            r#"["x[u-ca=roc]","y"]"#,
            r#"["x","y"]"#,
            Some("temporal-calendar-in-json"),
        ),
        ("JSON.stringify([$datetime, $datetime])", r#"["x[u-ca=roc]","y"]"#, r#"["x","z"]"#, None),
        (
            "day('chinese', '1967-04-09').toPlainDateTime().toJSON()",
            "1967-04-09T00:00:00[u-ca=chinese]",
            "1967-04-09T00:00:00",
            Some("temporal-calendar-in-json"),
        ),
        ("day('coptic', '1967-04-09').toPlainDateTime().toString()", "x[u-ca=coptic]", "x", None),
        (
            "Temporal.PlainDate.from('+275760-08-29[u-ca=chinese]').toPlainMonthDay().toJSON()",
            "1972-08-23[u-ca=chinese]",
            "1972-10-06[u-ca=chinese]",
            Some("temporal-years-that-nobody-published"),
        ),
        (
            "JSON.stringify([Temporal.PlainDate.from('-271821-12-16[u-ca=hebrew]').toPlainMonthDay(), 1])",
            r#"["1972-02-24[u-ca=hebrew]",1]"#,
            r#"["1972-02-23[u-ca=hebrew]",1]"#,
            Some("temporal-years-before-one"),
        ),
        (
            "JSON.stringify([Temporal.PlainDate.from('1980-12-16[u-ca=hebrew]').toPlainMonthDay(), 1])",
            r#"["1972-02-24[u-ca=hebrew]",1]"#,
            r#"["1972-02-23[u-ca=hebrew]",1]"#,
            None,
        ),
        (
            "day('chinese', '2014-07-01').toPlainYearMonth().add({ months: 54 })",
            "2018-11-08 //2018/10/M10",
            "2018-11-07 //2018/10/M10",
            Some("temporal-published-years"),
        ),
        (
            "day('dangi', '8242-01-18').toPlainMonthDay()",
            "1972-01-21 M12/6",
            "1972-01-22 M12/7",
            Some("temporal-years-that-nobody-published"),
        ),
        ("day('chinese', '1980-01-18').toPlainDateTime()", "x", "y", None),
        (
            "new Temporal.Duration(0, 0, 0, 30, 60, 51, 232755524712, 2497248, 8306093, 0).total({ unit: 'year', relativeTo: day('islamic-tbla', '2066-07-01') })",
            "7602.189967748028",
            "7602.424431024864",
            Some("temporal-months-of-a-duration"),
        ),
        (
            "Temporal.Duration.from({ days: 100000 }).total({ unit: 'years', relativeTo: day('islamic-civil', '2016-07-01') })",
            "282.1949152542373",
            "282.25",
            None,
        ),
        (
            "Temporal.Duration.from({ days: -732 }).total({ unit: 'year', relativeTo: day('hebrew', '1982-01-05') })",
            "-1.9858356940509916",
            "-2.064935064935065",
            Some("temporal-months-of-a-duration"),
        ),
        (
            "Temporal.Duration.from({ days: 23741 }).total({ unit: 'year', relativeTo: day('ethioaa', '1914-09-11') })",
            "64.99726775956285",
            "64.9972602739726",
            Some("temporal-months-of-a-duration"),
        ),
        (
            "Temporal.Duration.from({ days: 23741 }).total({ unit: 'year', relativeTo: day('gregory', '1914-09-11') })",
            "64.99",
            "64.98",
            None,
        ),
        (
            "Temporal.Duration.from({ days: -1391938 }).total({ unit: 'year', relativeTo: day('indian', '-137653-03-10') })",
            "-3810.99727",
            "-3810.99726",
            Some("temporal-months-of-a-duration"),
        ),
        (
            "Temporal.Duration.from({ days: 23741 }).total({ unit: 'week', relativeTo: day('hebrew', '1914-09-11') })",
            "64.99",
            "64.98",
            None,
        ),
        (
            "day('chinese', '1989-11-01').add({ years: 29, days: 999 })",
            "2021-08-06[u-ca=chinese] //2021/6/M06/28",
            "2021-08-05[u-ca=chinese] //2021/6/M06/27",
            Some("temporal-published-years"),
        ),
        (
            "day('chinese', '1989-11-01').add({ years: 3, days: 999 })",
            "1995-07-24[u-ca=chinese] //1995/6/M06/27",
            "1995-07-23[u-ca=chinese] //1995/6/M06/26",
            None,
        ),
        ("day('chinese', '2047-11-01').subtract('P28Y12MT5H')", "x", "y", Some("temporal-published-years")),
        ("day('chinese', '2047-11-01').add('P28Y12MT5H')", "x", "y", None),
        (
            "new Temporal.Duration(29, 0, 0, 999).round({ largestUnit: 'years', relativeTo: day('chinese', '1989-11-01') })",
            "P31Y8M24D",
            "P31Y8M23D",
            Some("temporal-published-years"),
        ),
        (
            "new Temporal.Duration(29, 0, 0, 999).total({ unit: 'days', relativeTo: day('chinese', '1989-11-01') })",
            "11601",
            "11600",
            Some("temporal-published-years"),
        ),
        (
            "day('dangi', '2049-01-18').add({ months: 40, days: 999 })",
            "x",
            "y",
            Some("temporal-years-that-nobody-published"),
        ),
        ("day('dangi', '1955-01-18').toPlainDateTime()", "x", "y", None),
        (
            "day('dangi', '2060-01-18').toPlainDateTime()",
            "x",
            "y",
            Some("temporal-years-that-nobody-published"),
        ),
        (
            "several(day('persian', '-001146-12-01'), 'daysInYear')",
            "365",
            "366",
            Some("temporal-years-before-one"),
        ),
        ("several(day('persian', '1946-12-01'), 'daysInYear')", "365", "366", None),
        ("several(day('coptic', '-001146-12-01'), 'daysInYear')", "365", "366", None),
        (
            "Temporal.PlainDateTime.from('-2718211130[Pacific/Honolulu][u-ca=hebrew]')",
            "x",
            "y",
            Some("temporal-years-before-one"),
        ),
        ("Temporal.PlainDateTime.from('20181130[u-ca=hebrew]')", "x", "y", None),
        (
            "day('hebrew', '-003755-09-07').add({ years: 1 })",
            "-003754-09-25 //7/1/M01",
            "-003754-09-24 //7/1/M01",
            None,
        ),
        (
            "day('hebrew', '-003755-09-07').with({ year: -20 })",
            "-003780-09-25 //-20/1/M01",
            "-003780-09-24 //-20/1/M01",
            Some("temporal-years-before-one"),
        ),
        (
            "day('islamic-civil', '0650-09-07').add({ years: 1 })",
            "0651-08-27 //31/1/M01",
            "0651-08-28 //31/1/M01",
            None,
        ),
        (
            "day('persian', '0623-09-07').add({ years: 1 })",
            "0624-09-06 //3/1/M01",
            "0624-09-07 //3/1/M01",
            None,
        ),
        (
            "day('hebrew', '1903-03-14').until(day('hebrew', '1922-03-14'), { largestUnit: 'month' })",
            "P234M29D",
            REFUSED,
            Some("temporal-hebrew-months-of-nineteen-years"),
        ),
        (
            "beside('hebrew', '2032-07-01', 6766, (one, two) => one.until(two, { largestUnit: 'months' }))",
            "2051-01-09[u-ca=hebrew] am/5811/5811/4/M04/25 P229M3D",
            REFUSED,
            Some("temporal-hebrew-months-of-nineteen-years"),
        ),
        (
            "day('hebrew', '1903-03-14').until(day('hebrew', '1922-03-14'), { smallestUnit: 'month' })",
            "P234M",
            "P235M",
            Some("temporal-hebrew-months-of-nineteen-years"),
        ),
        (
            "Temporal.PlainDate.from('2023-07-30[UTC][u-ca=hebrew]').until(Temporal.PlainDate.from('2080-02-29[UTC][u-ca=hebrew]'), { largestUnit: 'months' })",
            "P699M27D",
            REFUSED,
            Some("temporal-hebrew-months-of-nineteen-years"),
        ),
        (
            "day('hebrew', '1903-03-14').until(day('hebrew', '1932-03-14'), { largestUnit: 'month' })",
            "P358M29D",
            REFUSED,
            None,
        ),
        (
            "day('chinese', '1930-03-14').until(day('chinese', '1949-03-14'), { largestUnit: 'month' })",
            "P234M29D",
            REFUSED,
            None,
        ),
        (
            "new Temporal.Duration(20, 38, 0, 849).total({ unit: 'months', relativeTo: Temporal.PlainDate.from('1979-05-13[u-ca=coptic]') })",
            "327.9",
            "442.8",
            Some("temporal-months-of-a-duration"),
        ),
        (
            "new Temporal.Duration(20, 38, 0, 849).total({ unit: 'months', relativeTo: Temporal.PlainDate.from('1979-05-13[u-ca=indian]') })",
            "305.9",
            "306.1",
            None,
        ),
        (
            "day('hebrew', '+084609-09-07').add({ years: 1 })",
            "+084610-09-25 //88370/1/M01",
            "+084610-09-24 //88370/1/M01",
            Some("temporal-far-hebrew-years"),
        ),
        (
            "new Temporal.Duration(3, 60).total({ unit: 'months', relativeTo: Temporal.PlainDate.from('2019-08-31[UTC][u-ca=hebrew]') })",
            "97",
            "97.03448275862068",
            Some("temporal-months-of-a-duration"),
        ),
        (
            "new Temporal.Duration(3, 60).total({ unit: 'months', relativeTo: Temporal.PlainDate.from('2019-08-31[UTC][u-ca=hebrew]') })",
            "97",
            "99.03448275862068",
            None,
        ),
        (
            "new Temporal.Duration(3, 60).total({ unit: 'months', relativeTo: Temporal.PlainDate.from('2019-08-31[u-ca=roc]') })",
            "96",
            "96.03448275862068",
            None,
        ),
        (
            "Temporal.Duration.compare({ days: 60 }, { weeks: 1 }, { relativeTo: '+275760-08-01' })",
            "1",
            REFUSED,
            Some("temporal-days-of-a-comparison"),
        ),
        (
            "Temporal.Duration.compare({ days: 60 }, { weeks: 1 }, { relativeTo: '2020-08-01' })",
            "1",
            REFUSED,
            None,
        ),
        (
            "Temporal.Instant.fromEpochMilliseconds(8.64e15).toZonedDateTimeISO('UTC').until(own)",
            "PT0S",
            REFUSED,
            Some("temporal-rounding-at-the-ends-of-time"),
        ),
    ];

    /// spec 004 FR6, FR26, spec 006 FR16: a row explains what its program shows, and nothing else that comes of a line of the same kind, also where the
    /// line gives a string of JSON or has something in front of what the row is about.
    #[test]
    fn rows_explain_what_their_programs_show() {
        for (engine, examples) in
            [("v8", V8), ("spidermonkey", SPIDERMONKEY), ("javascriptcore", JAVASCRIPTCORE)]
        {
            for (line, ours, theirs, row) in examples {
                assert_eq!(known(About::Calls, engine, line, ours, theirs), *row, "{engine}: {line}");
                // Each has a program in which this engine does something else.
                let Some(row) = row else { continue };
                let file =
                    Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../tests/profiles/{row}.js"));
                let program = std::fs::read_to_string(&file).unwrap_or_else(|_| panic!("no program {row}"));
                let engines =
                    program.lines().next().and_then(|line| line.strip_prefix("// not yet: ")).unwrap();
                assert!(engines.split(", ").any(|own| own == engine), "{row}: {engines}");
            }
        }
        for (line, row) in [
            ("year('chinese', 1917)", Some("temporal-published-years")),
            ("year('chinese', 2100)", None),
            ("year('chinese', 2101)", Some("temporal-years-that-nobody-published")),
            ("year('dangi', 1917)", None),
            ("year('dangi', 2017)", Some("temporal-published-years")),
            ("year('dangi', 2100)", Some("temporal-years-that-nobody-published")),
            ("year('hebrew', 0)", Some("temporal-years-before-one")),
            ("year('persian', 0)", None),
            ("year('hebrew', 1)", None),
            ("year('hebrew', 88368)", None),
            ("year('hebrew', 88369)", Some("temporal-far-hebrew-years")),
            ("year('hebrew', 193151)", Some("temporal-far-hebrew-years")),
            ("year('coptic', 193151)", None),
            ("year('coptic', -5)", None),
        ] {
            assert_eq!(known(About::Years, "javascriptcore", line, "a", "b"), row, "{line}");
            assert_eq!(known(About::Years, "v8", line, "a", "b"), None);
        }
    }
}
