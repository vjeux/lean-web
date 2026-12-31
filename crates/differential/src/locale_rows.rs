//! Which texts of a locale (`locales.js`) the rows of `docs/disagreements.md` explain. Each looks at what was asked and at both texts, so that anything else that differs in the same place is a new difference:
//! what is the same but for the numerals, the width of a number, the hours of a day or the name of an era is explained by its row, and not whatever stands there.

/// A text about a locale that an engine writes otherwise: the call and the label that say what was asked, and both texts.
pub struct Text<'a> {
    pub engine: &'a str,
    pub line: &'a str,
    pub label: &'a str,
    pub ours: &'a str,
    pub theirs: &'a str,
}

/// The row that says why.
pub fn known(text: &Text<'_>) -> Option<&'static str> {
    let Text { engine, line, label, .. } = *text;
    let (ours, theirs) = (&as_written(text.ours)[..], &as_written(text.theirs)[..]);
    let is = |engines: &[&str]| engines.contains(&engine);
    let call = line.split('(').next().unwrap_or_default();
    let (of, last) =
        (label.split(' ').next().unwrap_or_default(), label.rsplit(' ').next().unwrap_or_default());
    let calendar = line.split('\'').nth(3).unwrap_or_default();
    let is_style = ["full", "long", "medium", "short"].contains(&last);
    match call {
        "names" if calendar == "language" => {
            (is(&["javascriptcore"]) && is_old(of)).then_some("names-of-old-languages")
        }
        "region" => (is(&["javascriptcore"]) && label == "direction" && (ours, theirs) == ("rtl", "ltr"))
            .then_some("preferences-of-a-region"),
        "currencies" if last == "name" => {
            if has_a_symbol_in_front(ours, theirs) {
                return Some("euros-in-european-english");
            }
            (is(&["spidermonkey", "javascriptcore"]) && has_more_forms(ours, theirs))
                .then_some("digits-of-a-currency")
        }
        "hours" => {
            if same_but_for_zeros(ours, theirs)
                && (label == "fraction" || is(&["v8"]) && label.contains(" h24 "))
            {
                return Some("widths-of-minutes");
            }
            let is_other = [" h11 ", " h24 "].iter().any(|cycle| label.contains(cycle));
            (is(&["v8"]) && is_other && is_style && same_numbers(ours, theirs))
                .then_some("long-dates-with-another-hour-cycle")
        }
        "days" | "range" | "fields" if calendar == "iso8601" => {
            // V8 has no eras there, SpiderMonkey the hours of `root`, and JavaScriptCore neither eras nor months, nor the locale's hours.
            let era = usize::from(label.contains("era"));
            let months = if call == "range" { 2 } else { 1 };
            let has_hours = has_hours(call, label);
            let is_known = match engine {
                "v8" => era == 1 && has_names_more(ours, theirs, 1, false),
                "spidermonkey" => has_hours && same_but_for_hours(ours, theirs),
                "javascriptcore" => has_names_more(ours, theirs, era + months, has_hours),
                _ => false,
            };
            is_known.then_some("dates-of-iso-8601")
        }
        "days" | "range" | "fields" => {
            if is(&["javascriptcore"]) && same_but_for_an_era(ours, theirs) {
                return Some("years-before-an-era");
            }
            let of_patterns: &[&str] = if is(&["v8", "spidermonkey"]) && call == "days" && is_style {
                &NUMERALS
            } else {
                &NUMERALS[..1]
            };
            if same_but_for_numerals(ours, theirs, of_patterns) {
                return Some("numerals-of-patterns");
            }
            let is_of_the_moon = calendar == "chinese" || calendar == "dangi";
            if is(&["v8", "javascriptcore"]) && is_of_the_moon && is_a_day_away(ours, theirs) {
                return Some("new-moons-of-a-formatter");
            }
            // The sign of a leap month is no other form of its name.
            if call == "range" && !is_of_the_moon && is_another_form(ours, theirs) {
                return Some("two-forms-in-a-range");
            }
            let is_other = calendar != "gregory" && has_hours(call, label);
            (is(&["spidermonkey", "javascriptcore"]) && is_other && same_but_for_hours(ours, theirs))
                .then_some("hours-of-other-calendars")
        }
        _ => None,
    }
}

/// The characters that `locales.js` writes as their numbers, since nobody sees them in a text.
const UNSEEN: [char; 7] = ['\u{A0}', '\u{61C}', '\u{200E}', '\u{200F}', '\u{2009}', '\u{202F}', '\u{2007}'];

/// A text with these characters themselves, so that no number of one is taken for a number of the text.
fn as_written(text: &str) -> String {
    UNSEEN
        .iter()
        .fold(text.to_string(), |text, c| text.replace(&format!("<{:X}>", u32::from(*c)), &c.to_string()))
}

/// The languages for whose old codes JavaScriptCore has a name: those that the locale data have an alias for, and a name.
fn is_old(code: &str) -> bool {
    ["fat", "prs", "saz", "sh", "tl", "tw"].contains(&code.split('-').next().unwrap_or_default())
}

/// The value of a decimal digit of any script. Unicode has the ten of each one after the other, with nothing numeric in front of the zero.
fn digit(c: char) -> Option<u64> {
    if !c.is_numeric() || c.is_ascii() && !c.is_ascii_digit() {
        return None;
    }
    let before = (0..10)
        .take_while(|n| char::from_u32(u32::from(c).saturating_sub(n + 1)).is_some_and(char::is_numeric));
    let value = before.count() as u64;
    let zero = u32::from(c) - value as u32;
    // Numbers that are no digits, such as fractions, do not come in tens.
    let is_whole = (0..10).all(|n| char::from_u32(zero + n).is_some_and(char::is_numeric));
    (value < 10 && is_whole).then_some(value)
}

/// A text as its numbers and what stands between them.
#[derive(Debug, PartialEq, Eq)]
enum Part {
    Number(u64),
    Words(String),
}

fn parts(text: &str) -> Vec<Part> {
    let mut found: Vec<Part> = Vec::new();
    for c in text.chars() {
        match (digit(c), found.last_mut()) {
            (Some(value), Some(Part::Number(number))) => {
                *number = number.saturating_mul(10).saturating_add(value)
            }
            (Some(value), _) => found.push(Part::Number(value)),
            (None, Some(Part::Words(words))) => words.push(c),
            (None, _) => found.push(Part::Words(c.to_string())),
        }
    }
    found
}

fn numbers(text: &str) -> Vec<u64> {
    let number = |part: Part| match part {
        Part::Number(number) => Some(number),
        Part::Words(_) => None,
    };
    parts(text).into_iter().filter_map(number).collect()
}

/// `1:01` and `01:01`: only zeros in front of numbers are others.
fn same_but_for_zeros(ours: &str, theirs: &str) -> bool {
    ours != theirs && parts(ours) == parts(theirs)
}

/// The same numbers in any order, as a date has them that is written by another pattern.
fn same_numbers(ours: &str, theirs: &str) -> bool {
    let sorted = |text: &str| {
        let mut all = numbers(text);
        all.sort_unstable();
        all
    };
    !numbers(ours).is_empty() && sorted(ours) == sorted(theirs)
}

/// The names that JavaScriptCore has for the years before two eras.
const ENGLISH: [&str; 2] = ["Before Hijra", "Anno Martyrum"];

/// Whether both say the same day, with an English name of an era in at least one of them: it can stand elsewhere or be left out, the digits of the year can be those of ASCII, and a year without the name goes on below 1.
fn same_but_for_an_era(ours: &str, theirs: &str) -> bool {
    if !ENGLISH.iter().any(|name| ours.contains(name)) {
        // A year alone has no name in either: `643` here, `-642` there.
        let (ours, theirs) = (parts(ours), parts(theirs));
        let number = |parts: &[Part]| {
            parts
                .iter()
                .filter_map(|part| if let Part::Number(n) = part { Some(*n) } else { None })
                .collect::<Vec<_>>()
        };
        let words = |parts: &[Part]| {
            parts
                .iter()
                .filter_map(|part| if let Part::Words(w) = part { Some(w.clone()) } else { None })
                .collect::<String>()
        };
        let minus = |text: String| text.replace(['-', '\u{2212}'], "").replace("<200E>", "");
        let (a, b) = (number(&ours), number(&theirs));
        let others: Vec<(u64, u64)> =
            a.iter().copied().zip(b.iter().copied()).filter(|(a, b)| a != b).collect();
        return a.len() == b.len()
            && matches!(others[..], [(a, b)] if a == b + 1)
            && words(&theirs).contains(['-', '\u{2212}'])
            && minus(words(&ours)) == minus(words(&theirs));
    }
    let plain = |text: &str| -> String {
        let text = ENGLISH.iter().fold(text.to_string(), |text, name| text.replace(name, ""));
        parts(&text)
            .into_iter()
            .map(|part| match part {
                Part::Number(_) => String::new(),
                Part::Words(words) => words.replace(['-', '\u{2212}', ' '], "").replace("<200E>", ""),
            })
            .collect()
    };
    let (a, b) = (numbers(ours), numbers(theirs));
    let others: Vec<(u64, u64)> = a.iter().copied().zip(b.iter().copied()).filter(|(a, b)| a != b).collect();
    a.len() == b.len()
        && others.iter().all(|(a, b)| *a == b + 1)
        && others.len() <= 1
        && plain(ours) == plain(theirs)
}

/// The signs of numerals that patterns ask for: the word for the first year of an era, the Han ones, the Hebrew ones and small Roman ones.
const NUMERALS: [&str; 4] =
    ["元", "〇一二三四五六七八九十廿卅百千初", "אבגדהוזחטיכלמנסעפצקרשתךםןףץ׳״", "ivx"];

/// The same but for numbers that are written with these signs.
fn same_but_for_numerals(ours: &str, theirs: &str, signs: &[&str]) -> bool {
    let is_sign = |c: char, set: &str| set.contains(c);
    let mut rest = theirs;
    let mut others = 0;
    let all = parts(ours);
    for (at, part) in all.iter().enumerate() {
        match part {
            Part::Words(words) => match rest.strip_prefix(words.as_str()) {
                Some(behind) => rest = behind,
                None => return false,
            },
            Part::Number(number) => {
                let own = rest.find(|c| digit(c).is_none()).unwrap_or(rest.len());
                if own > 0 {
                    if numbers(&rest[..own]) != [*number] {
                        return false;
                    }
                    rest = &rest[own..];
                    continue;
                }
                // What stands behind the number can begin with one of these signs, too: the numeral ends where that begins.
                let behind = match all.get(at + 1) {
                    Some(Part::Words(words)) => words.as_str(),
                    _ => "",
                };
                let ends = |end: &usize| {
                    rest.is_char_boundary(*end)
                        && rest[*end..].starts_with(behind)
                        && signs.iter().any(|set| rest[..*end].chars().all(|c| is_sign(c, set)))
                        && (!behind.is_empty() || *end == rest.len())
                };
                let Some(end) = (1..=rest.len()).find(ends) else { return false };
                rest = &rest[end..];
                others += 1;
            }
        }
    }
    others > 0 && rest.is_empty()
}

/// Two dates one day apart: the same words, and one number, or two where a month begins, that are others.
fn is_a_day_away(ours: &str, theirs: &str) -> bool {
    let words = |text: &str| -> String {
        parts(text)
            .into_iter()
            .filter_map(|part| if let Part::Words(words) = part { Some(words) } else { None })
            .collect()
    };
    let (a, b) = (numbers(ours), numbers(theirs));
    let others: Vec<(u64, u64)> = a.iter().copied().zip(b.iter().copied()).filter(|(a, b)| a != b).collect();
    let is_next = |(a, b): &(u64, u64)| a.abs_diff(*b) == 1;
    let is_at_a_month =
        |(a, b): &(u64, u64)| (*a.min(b), *a.max(b)) == (1, 29) || (*a.min(b), *a.max(b)) == (1, 30);
    a.len() == b.len()
        && words(ours) == words(theirs)
        && !others.is_empty()
        && others.len() <= 3
        && (others.iter().all(is_next) || others.iter().any(is_at_a_month))
}

/// What both texts have in the middle, between what is the same in front and what is the same behind.
fn middle<'a>(ours: &'a str, theirs: &'a str) -> (&'a str, &'a str) {
    let front: usize =
        ours.chars().zip(theirs.chars()).take_while(|(a, b)| a == b).map(|(a, _)| a.len_utf8()).sum();
    let (ours, theirs) = (&ours[front..], &theirs[front..]);
    let back: usize = ours
        .chars()
        .rev()
        .zip(theirs.chars().rev())
        .take_while(|(a, b)| a == b)
        .map(|(a, _)| a.len_utf8())
        .sum();
    (&ours[..ours.len() - back], &theirs[..theirs.len() - back])
}

/// One word in another form: `touko` and `toukokuu`.
fn is_another_form(ours: &str, theirs: &str) -> bool {
    let (a, b) = middle(ours, theirs);
    ours != theirs
        && a.is_empty() != b.is_empty()
        && [a, b]
            .concat()
            .chars()
            .all(|c| !c.is_whitespace() && digit(c).is_none() && !c.is_ascii_punctuation())
}

/// The same time with hours up to 12 and up to 24: one number at most is another, and it is the same hour, and the words are the same but for the period of the day, which is in one of the texts.
fn same_but_for_hours(ours: &str, theirs: &str) -> bool {
    let words = |text: &str| -> String {
        let of = |part| if let Part::Words(words) = part { Some(words) } else { None };
        parts(text).into_iter().filter_map(of).collect::<String>().split_whitespace().collect()
    };
    let (a, b) = (words(ours), words(theirs));
    let (period, nothing) = middle(&a, &b);
    let (c, d) = (numbers(ours), numbers(theirs));
    let others: Vec<(u64, u64)> = c.iter().copied().zip(d.iter().copied()).filter(|(a, b)| a != b).collect();
    c.len() == d.len()
        && others.len() <= 1
        && others.iter().all(|(a, b)| a % 12 == b % 12)
        && (period.is_empty() || nothing.is_empty())
}

/// Whether a text of these lines has the hour of a day, by the label.
fn has_hours(call: &str, label: &str) -> bool {
    match call {
        "days" => label.ends_with(" full") || label.ends_with(" medium"),
        "fields" => label.split(' ').any(|field| field == "h"),
        _ => false,
    }
}

/// The first text is the second one with some names more in it, as many as this at most: those of an era, at the beginning, and of months, there or behind a year: `AD 2026 Sep 9` and ` 2026  9`. The hours can be others besides that, where there are some.
fn has_names_more(ours: &str, theirs: &str, most: usize, has_hours: bool) -> bool {
    if ours == theirs || has_hours && same_but_for_hours(ours, theirs) {
        return true;
    }
    // Several words are a name when no number is among them, but for the months of Vietnamese and of Toki Pona, `tháng 1` and `tenpo mun #1`; one word can be a number, as the months are in Dzongkha.
    let is_name = |text: &str| {
        let words: Vec<&str> = text.split_whitespace().collect();
        let is_word = |word: &str| word.chars().any(char::is_alphabetic) || word.starts_with('#');
        text.trim() == text
            && match words[..] {
                [] => false,
                [_] | ["tháng" | "thg", _] => true,
                _ => words.iter().all(|word| is_word(word)),
            }
    };
    let is_place = |front: &str| {
        front.is_empty()
            || front.ends_with('年')
            || front.ends_with(char::is_whitespace)
                && front.trim_end().chars().next_back().is_none_or(|c| digit(c).is_some())
    };
    let front: usize =
        ours.chars().zip(theirs.chars()).take_while(|(a, b)| a == b).map(|(a, _)| a.len_utf8()).sum();
    // A name can begin as what follows it there does, and other hours can stand in front of it.
    let is_near = |at: &usize| has_hours || *at <= front;
    let starts = ours.char_indices().map(|(at, _)| at).filter(|at| is_near(at) && is_place(&ours[..*at]));
    let ends = |from: usize| ours[from..].char_indices().map(move |(at, c)| from + at + c.len_utf8());
    most > 0
        && starts.into_iter().any(|from| {
            ends(from).any(|end| {
                let rest = || format!("{}{}", &ours[..from], &ours[end..]);
                is_name(&ours[from..end]) && has_names_more(&rest(), theirs, most - 1, has_hours)
            })
        })
}

/// The forms of a name beside numbers are the same, and there is one more of them there: that beside a number with a fraction.
fn has_more_forms(ours: &str, theirs: &str) -> bool {
    let (a, b): (Vec<&str>, Vec<&str>) = (ours.split(" / ").collect(), theirs.split(" / ").collect());
    b.len() > a.len() && a.iter().all(|form| b.contains(form))
}

/// Each form has the symbol of the currency in front of it.
fn has_a_symbol_in_front(ours: &str, theirs: &str) -> bool {
    let (a, b): (Vec<&str>, Vec<&str>) = (ours.split(" / ").collect(), theirs.split(" / ").collect());
    let has = |(own, other): (&&str, &&str)| {
        other.strip_suffix(own).is_some_and(|front| front.ends_with(' ') && front.trim().chars().count() == 1)
    };
    a.len() == b.len() && a.iter().zip(&b).all(has)
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    /// What was asked and written in runs of `cargo xtask differential locales`, and which row says so.
    type Example =
        (&'static str, &'static str, &'static str, &'static str, &'static str, Option<&'static str>);

    const EXAMPLES: &[Example] = &[
        (
            "javascriptcore",
            "names('af', 'language', 'sh')",
            "sh long",
            "Serwies (Latyn)",
            "Serwo-Kroaties",
            Some("names-of-old-languages"),
        ),
        ("javascriptcore", "names('af', 'language', 'sr')", "sr long", "Serwies", "Serbies", None),
        ("v8", "names('af', 'language', 'sh')", "sh long", "Serwies (Latyn)", "Serwo-Kroaties", None),
        ("javascriptcore", "region('ps')", "direction", "rtl", "ltr", Some("preferences-of-a-region")),
        ("javascriptcore", "region('ps')", "direction", "ltr", "rtl", None),
        (
            "spidermonkey",
            "currencies('be', 'AFN')",
            "AFN name",
            "афганскіх афгані / афганскія афгані",
            "афганскіх афгані / афганскія афгані / афганскага афгані",
            Some("digits-of-a-currency"),
        ),
        (
            "spidermonkey",
            "currencies('be', 'AFN')",
            "AFN name",
            "афганскіх афгані / афганскія афгані",
            "афганскіх афгані",
            None,
        ),
        (
            "v8",
            "currencies('ca', 'ESP')",
            "ESP name",
            "pessetes espanyoles / pesseta espanyola",
            "₧ pessetes espanyoles / ₧ pesseta espanyola",
            Some("euros-in-european-english"),
        ),
        ("v8", "hours('af-ZA', 1, 2)", "1 h24 minute", "01:01", "1:01", Some("widths-of-minutes")),
        ("spidermonkey", "hours('af-ZA', 1, 2)", "1 h24 minute", "01:01", "1:01", None),
        ("spidermonkey", "hours('bg', 1, 2)", "fraction", "2:34,32", "02:34,32", Some("widths-of-minutes")),
        ("spidermonkey", "hours('bg', 1, 2)", "fraction", "2:34,32", "02:34,33", None),
        (
            "v8",
            "hours('ak', 1, 2)",
            "1 h11 medium",
            "1, Ɔpɛpɔn, 2026, 1:01:01 AN",
            "Ɔpɛpɔn 1, 2026, 1:01:01 AN",
            Some("long-dates-with-another-hour-cycle"),
        ),
        (
            "v8",
            "hours('ak', 1, 2)",
            "1 h23 medium",
            "1, Ɔpɛpɔn, 2026, 1:01:01 AN",
            "Ɔpɛpɔn 1, 2026, 1:01:01 AN",
            None,
        ),
        (
            "javascriptcore",
            "days('af', 'coptic', -1)",
            "-1 full",
            "Vrydag 08 Toba 286 Anno Martyrum om 00:00:00 UTC",
            "Vrydag 08 Toba 286  om 00:00:00 UTC Anno Martyrum",
            Some("years-before-an-era"),
        ),
        (
            "javascriptcore",
            "days('bn', 'islamic-civil', -1)",
            "-1 short",
            "২৩/২/২৬৯৪ Before Hijra",
            "২৩/২/2694 Before Hijra",
            Some("years-before-an-era"),
        ),
        (
            "javascriptcore",
            "days('am', 'islamic-tbla', -1)",
            "-1 weekday",
            "ሐሙስ፣ Saf. 24 2694",
            "ሐሙስ፣ Saf. 24 -2693",
            Some("years-before-an-era"),
        ),
        (
            "javascriptcore",
            "days('am', 'islamic-tbla', -1)",
            "-1 weekday",
            "ሐሙስ፣ Saf. 24 2694",
            "ሐሙስ፣ Saf. 24 2693",
            None,
        ),
        (
            "javascriptcore",
            "days('en', 'islamic-tbla', -1)",
            "-1 short",
            "2/24/2694 Before Hijra",
            "2/25/2694 Before Hijra",
            None,
        ),
        (
            "v8",
            "days('ast', 'dangi', -1)",
            "-1 long",
            "-1992(wu-shen) mes 10 26",
            "-1992(wu-shen) mes 10 27",
            Some("new-moons-of-a-formatter"),
        ),
        (
            "v8",
            "days('ast', 'dangi', -1)",
            "-1 long",
            "-1992(wu-shen) mes 10 26",
            "-1992(wu-shen) mes 10 28",
            None,
        ),
        (
            "spidermonkey",
            "days('ast', 'dangi', -1)",
            "-1 long",
            "-1992(wu-shen) mes 10 26",
            "-1992(wu-shen) mes 10 27",
            None,
        ),
        (
            "v8",
            "days('he', 'hebrew', 1)",
            "1 long",
            "12 בטבת 5786",
            "י״ב בטבת תשפ״ו",
            Some("numerals-of-patterns"),
        ),
        ("javascriptcore", "days('he', 'hebrew', 1)", "1 long", "12 בטבת 5786", "י״ב בטבת תשפ״ו", None),
        (
            "spidermonkey",
            "days('zh', 'chinese', 1)",
            "1 long",
            "2025乙巳年十一月13",
            "2025乙巳年十一月十三",
            Some("numerals-of-patterns"),
        ),
        (
            "javascriptcore",
            "days('ja', 'japanese', 1)",
            "1 long",
            "令和1年6月1日",
            "令和元年6月1日",
            Some("numerals-of-patterns"),
        ),
        (
            "spidermonkey",
            "days('en', 'iso8601', 1)",
            "1 full",
            "2026 January 1, Thursday 12:00:00 AM UTC",
            "2026 January 1, Thursday 00:00:00 UTC",
            Some("dates-of-iso-8601"),
        ),
        (
            "javascriptcore",
            "days('en', 'iso8601', 1)",
            "1 long",
            "2026 January 1",
            "2026  1",
            Some("dates-of-iso-8601"),
        ),
        ("javascriptcore", "days('en', 'iso8601', 1)", "1 long", "2026 January 1", "2026  2", None),
        ("v8", "days('en', 'iso8601', 1)", "1 long", "2026 January 1", "2026  1", None),
        (
            "v8",
            "days('en', 'iso8601', 1)",
            "1 eraLong",
            "Anno Domini 2026 January 1",
            " 2026 January 1",
            Some("dates-of-iso-8601"),
        ),
        (
            "javascriptcore",
            "days('en', 'iso8601', 1)",
            "1 eraLong",
            "Anno Domini 2026 January 1",
            " 2026  1",
            Some("dates-of-iso-8601"),
        ),
        (
            "spidermonkey",
            "days('en', 'iso8601', 1)",
            "1 eraLong",
            "Anno Domini 2026 January 1",
            " 2026 January 1",
            None,
        ),
        (
            "javascriptcore",
            "days('dz', 'iso8601', 1)",
            "1 weekday",
            "༡༩༩༣ ༡༡ ༢༧, སངས་",
            "༡༩༩༣  ༢༧, སངས་",
            Some("dates-of-iso-8601"),
        ),
        // The day and its name are no names of months.
        (
            "javascriptcore",
            "days('en', 'iso8601', 1)",
            "1 full",
            "2026 January 1, Thursday",
            "2026 , Thursday",
            None,
        ),
        (
            "javascriptcore",
            "days('en', 'iso8601', 1)",
            "1 weekday",
            "2026 January 1, Thursday",
            "2026 January 1, ",
            None,
        ),
        (
            "spidermonkey",
            "days('sr-Cyrl-ME', 'japanese', 1)",
            "1 full",
            "четвртак, 1. јануар 2 п. н. е. 17:00:00 Координисано универзално време",
            "четвртак, 1. јануар 2 п. н. е. 17:00:00 Koordinisano univerzalno vreme",
            None,
        ),
        (
            "javascriptcore",
            "range('en', 'iso8601', 0, 1)",
            "month",
            "2019 January – 2026 January",
            "2019  – 2026 ",
            Some("dates-of-iso-8601"),
        ),
        ("javascriptcore", "fields('en', 'iso8601', 1)", "MMMM", "January", "", Some("dates-of-iso-8601")),
        (
            "spidermonkey",
            "days('haw', 'gregory', 1)",
            "1 short",
            "1/1/26",
            "1/i/26",
            Some("numerals-of-patterns"),
        ),
        ("spidermonkey", "days('haw', 'gregory', 1)", "1 short", "1/1/26", "1/i/27", None),
        (
            "spidermonkey",
            "range('fi', 'gregory', 0, 1)",
            "month",
            "tammi–touko 2019",
            "tammi–toukokuu 2019",
            Some("two-forms-in-a-range"),
        ),
        (
            "v8",
            "range('gu', 'dangi', 0, 1)",
            "month",
            "jia-zi M01 – jia-zi M04",
            "jia-zi M01 – jia-zi M04bis",
            None,
        ),
        (
            "spidermonkey",
            "range('fi', 'gregory', 0, 1)",
            "month",
            "tammi–touko 2019",
            "tammi–kesä 2019",
            None,
        ),
        (
            "spidermonkey",
            "days('af-NA', 'persian', 1)",
            "1 medium",
            "26 Baramhat 339 AM 08:26 nm.",
            "26 Baramhat 339 AM 20:26",
            Some("hours-of-other-calendars"),
        ),
        (
            "spidermonkey",
            "days('af-NA', 'gregory', 1)",
            "1 medium",
            "26 Baramhat 339 AM 08:26 nm.",
            "26 Baramhat 339 AM 20:26",
            None,
        ),
        (
            "spidermonkey",
            "days('af-NA', 'persian', 1)",
            "1 medium",
            "26 Baramhat 339 AM 08:26 nm.",
            "26 Baramhat 339 AM 21:26",
            None,
        ),
    ];

    /// spec 004 FR6, FR26, spec 006 FR16, spec 017 FR5: a row explains the texts that it is about and nothing else in their place, and has a program in which the profile does something else yet.
    #[test]
    fn rows_about_locales_look_at_both_texts() {
        for (engine, line, label, ours, theirs, row) in EXAMPLES {
            assert_eq!(
                known(&Text { engine, line, label, ours, theirs }),
                *row,
                "{engine}: {line} {label}: {theirs}"
            );
            let Some(row) = row else { continue };
            let file = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../tests/profiles/{row}.js"));
            let program = std::fs::read_to_string(&file).unwrap_or_else(|_| panic!("no program {row}"));
            let engines =
                program.lines().next().and_then(|line| line.strip_prefix("// not yet: ")).unwrap_or_default();
            assert!(engines.split(", ").any(|own| own == *engine), "{row}: {engine} is not in `{engines}`");
        }
    }

    /// spec 004 FR6: digits of every script have their value, and a fraction has none.
    #[test]
    fn digits_of_every_script_are_read() {
        for text in ["286", "২৮৬", "٢٨٦", "۲۸۶", "२८६", "၂၈၆", "໒໘໖", "２８６"]
        {
            assert_eq!(numbers(text), [286], "{text}");
        }
        assert_eq!(numbers("½ a 7:05"), [7, 5]);
    }
}
