//! What stands inside of words in the Reference's pages: code, links, emphasis, signs by their names (spec 073 FR2). It prints as it was, too.

use anyhow::{Result, bail, ensure};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Inline {
    Text(String),
    /// What stands between backticks, and how many they are.
    Code(usize, String),
    /// `*words*`, `_words_`, `**words**`: the signs in front, which stand behind as well.
    Emphasis(String, Vec<Inline>),
    Link(Vec<Inline>, To),
    /// `[^extern-safe]`: a footnote.
    Note(String),
    /// `<sup>`, `</sup>`, `<abbr title="…">`
    Tag(String),
    /// `<https://…>`
    Address(String),
    /// A sign that a backslash takes its meaning from.
    Escaped(char),
    /// `&mdash;`, by its name.
    Sign(String),
    Comment(String),
}

/// Where a link leads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum To {
    /// `[shown](address)`
    Address(String),
    /// `[shown][name]`
    Name(String),
    /// `[shown]`, which is its own name. It is a link only where something has that name.
    Same,
}

/// The tags that stand in words. All others are of programs.
const TAGS: [&str; 8] = ["sup", "sub", "abbr", "br", "code", "span", "a", "kbd"];

/// The signs that are written by their names, with what they show.
const SIGNS: [(&str, &str); 7] = [
    ("mdash", "—"),
    ("le", "≤"),
    ("lt", "<"),
    ("nbsp", "\u{a0}"),
    ("sect", "§"),
    ("#124", "|"),
    ("#32", " "),
];

/// What words are made of.
pub fn read(text: &str) -> Result<Vec<Inline>> {
    let found = inlines(text)?;
    let again = print(&found);
    ensure!(again == text, "`{text}` is printed as `{again}`");
    Ok(found)
}

pub fn print(all: &[Inline]) -> String {
    all.iter()
        .map(|own| match own {
            Inline::Text(text) => text.clone(),
            Inline::Code(ticks, code) => format!("{0}{code}{0}", "`".repeat(*ticks)),
            Inline::Emphasis(mark, inside) => format!("{mark}{}{mark}", print(inside)),
            Inline::Link(shown, To::Address(to)) => format!("[{}]({to})", print(shown)),
            Inline::Link(shown, To::Name(name)) => format!("[{}][{name}]", print(shown)),
            Inline::Link(shown, To::Same) => format!("[{}]", print(shown)),
            Inline::Note(name) => format!("[^{name}]"),
            Inline::Tag(tag) => tag.clone(),
            Inline::Address(address) => format!("<{address}>"),
            Inline::Escaped(sign) => format!("\\{sign}"),
            Inline::Sign(name) => format!("&{name};"),
            Inline::Comment(text) => text.clone(),
        })
        .collect()
}

/// What somebody reads: code with its marks, and everything else without. `is_link` says whether a name between brackets leads somewhere; the
/// brackets of any other are of the text.
pub fn plain(all: &[Inline], is_link: &impl Fn(&str) -> bool) -> String {
    all.iter()
        .map(|own| match own {
            Inline::Text(text) => text.replace("---", "—"),
            Inline::Code(ticks, code) => format!("{0}{code}{0}", "`".repeat(*ticks)),
            Inline::Emphasis(_, inside) => plain(inside, is_link),
            Inline::Link(shown, To::Same) if !is_link(&print(shown)) => {
                format!("[{}]", plain(shown, is_link))
            }
            Inline::Link(shown, _) => plain(shown, is_link),
            Inline::Tag(tag) if tag == "<br>" => " ".to_string(),
            // A power: 2<sup>29</sup>.
            Inline::Tag(tag) if tag == "<sup>" => "^".to_string(),
            Inline::Note(_) | Inline::Tag(_) | Inline::Comment(_) => String::new(),
            Inline::Address(address) => address.clone(),
            Inline::Escaped('\n') => " ".to_string(),
            Inline::Escaped(sign) => sign.to_string(),
            Inline::Sign(name) => shown(name).unwrap_or_default().to_string(),
        })
        .collect()
}

fn shown(sign: &str) -> Option<&'static str> {
    SIGNS.iter().find(|(name, _)| *name == sign).map(|(_, shown)| *shown)
}

/// A part that is read, or signs that can begin or end an emphasis.
enum Part {
    Read(Inline),
    Signs { sign: char, count: usize, opens: bool, closes: bool },
}

fn inlines(text: &str) -> Result<Vec<Inline>> {
    let mut parts: Vec<Part> = Vec::new();
    let mut words = String::new();
    let mut at = 0;
    while let Some(c) = text[at..].chars().next() {
        let rest = &text[at..];
        let found = match c {
            '`' => code(rest),
            '[' => bracket(rest)?,
            '<' => tag(rest),
            '\\' => rest[1..]
                .chars()
                .next()
                .filter(|c| c.is_ascii_punctuation() || *c == '\n')
                .map(|sign| (Inline::Escaped(sign), 2)),
            '&' => rest
                .find(';')
                .filter(|end| shown(&rest[1..*end]).is_some())
                .map(|end| (Inline::Sign(rest[1..end].to_string()), end + 1)),
            _ => None,
        };
        if let Some((inline, length)) = found {
            if !words.is_empty() {
                parts.push(Part::Read(Inline::Text(std::mem::take(&mut words))));
            }
            parts.push(Part::Read(inline));
            at += length;
            continue;
        }
        if c == '*' || c == '_' {
            let count = rest.chars().take_while(|own| *own == c).count();
            let before = text[..at].chars().next_back().unwrap_or(' ');
            let after = rest[count..].chars().next().unwrap_or(' ');
            let is_white = char::is_whitespace;
            let is_sign = |c: char| c.is_ascii_punctuation() || !c.is_alphanumeric() && !c.is_whitespace();
            // As CommonMark has it: signs that stand at the beginning of a word open, and those at its end close.
            let left = !is_white(after) && (!is_sign(after) || is_white(before) || is_sign(before));
            let right = !is_white(before) && (!is_sign(before) || is_white(after) || is_sign(after));
            let (opens, closes) = match c {
                '*' => (left, right),
                _ => (left && (!right || is_sign(before)), right && (!left || is_sign(after))),
            };
            if opens || closes {
                if !words.is_empty() {
                    parts.push(Part::Read(Inline::Text(std::mem::take(&mut words))));
                }
                parts.push(Part::Signs { sign: c, count, opens, closes });
                at += count;
                continue;
            }
        }
        words.push(c);
        at += c.len_utf8();
    }
    if !words.is_empty() {
        parts.push(Part::Read(Inline::Text(words)));
    }
    Ok(emphasis(parts))
}

/// Put what stands between signs that belong together into one part, from the inside out.
fn emphasis(mut parts: Vec<Part>) -> Vec<Inline> {
    let mut close = 0;
    while close < parts.len() {
        let Part::Signs { sign, count, opens, closes: true } = parts[close] else {
            close += 1;
            continue;
        };
        let is_open = |part: &Part| match part {
            // Signs that can do both belong together only where their numbers do.
            Part::Signs { sign: own, count: many, opens: true, closes } => {
                *own == sign
                    && (!(*closes || opens) || (many + count) % 3 != 0 || many % 3 == 0 && count % 3 == 0)
            }
            _ => false,
        };
        let Some(open) = parts[..close].iter().rposition(is_open) else {
            close += 1;
            continue;
        };
        let Part::Signs { count: many, closes, .. } = parts[open] else { unreachable!("it opens") };
        let used = if many >= 2 && count >= 2 { 2 } else { 1 };
        let inside = emphasis(parts.drain(open + 1..close).collect());
        let mark = sign.to_string().repeat(used);
        // What is left of the signs stands around it.
        let mut around = Vec::new();
        if many > used {
            around.push(Part::Signs { sign, count: many - used, opens: true, closes });
        }
        around.push(Part::Read(Inline::Emphasis(mark, inside)));
        let next = open + around.len();
        if count > used {
            around.push(Part::Signs { sign, count: count - used, opens, closes: true });
        }
        parts.splice(open..=open + 1, around);
        close = next;
    }
    let mut out: Vec<Inline> = Vec::new();
    for part in parts {
        let own = match part {
            Part::Read(own) => own,
            Part::Signs { sign, count, .. } => Inline::Text(sign.to_string().repeat(count)),
        };
        match (out.last_mut(), own) {
            (Some(Inline::Text(last)), Inline::Text(own)) => last.push_str(&own),
            (_, own) => out.push(own),
        }
    }
    out
}

/// Code between as many backticks on both sides.
fn code(text: &str) -> Option<(Inline, usize)> {
    let ticks = text.len() - text.trim_start_matches('`').len();
    let mut at = ticks;
    while let Some(next) = text[at..].find('`') {
        let end = at + next;
        let count = text[end..].len() - text[end..].trim_start_matches('`').len();
        if count == ticks {
            return Some((Inline::Code(ticks, text[ticks..end].to_string()), end + ticks));
        }
        at = end + count;
    }
    None
}

/// Where the bracket ends that a text begins with: code and a backslash hide one, and others can stand inside.
fn end_of_bracket(text: &str, open: char, close: char) -> Option<usize> {
    let mut depth = 0_usize;
    let mut at = 0;
    while let Some(c) = text[at..].chars().next() {
        match c {
            '`' => {
                if let Some((_, length)) = code(&text[at..]) {
                    at += length;
                    continue;
                }
            }
            '\\' => at += 1,
            c if c == open => depth += 1,
            c if c == close => {
                depth -= 1;
                if depth == 0 {
                    return Some(at);
                }
            }
            _ => {}
        }
        at += text[at..].chars().next().map_or(1, char::len_utf8);
    }
    None
}

fn bracket(text: &str) -> Result<Option<(Inline, usize)>> {
    let Some(end) = end_of_bracket(text, '[', ']') else { return Ok(None) };
    let inside = &text[1..end];
    if let Some(name) = inside.strip_prefix('^') {
        return Ok(Some((Inline::Note(name.to_string()), end + 1)));
    }
    let shown = inlines(inside)?;
    let behind = &text[end + 1..];
    let (to, length) = match behind.chars().next() {
        Some('(') => match end_of_bracket(behind, '(', ')') {
            Some(close) => (To::Address(behind[1..close].to_string()), close + 1),
            None => bail!("a link without an end: `{text}`"),
        },
        Some('[') if !behind.starts_with("[^") => match end_of_bracket(behind, '[', ']') {
            Some(close) => (To::Name(behind[1..close].to_string()), close + 1),
            None => (To::Same, 0),
        },
        _ => (To::Same, 0),
    };
    Ok(Some((Inline::Link(shown, to), end + 1 + length)))
}

fn tag(text: &str) -> Option<(Inline, usize)> {
    if text.starts_with("<!--") {
        let end = text.find("-->")? + 3;
        return Some((Inline::Comment(text[..end].to_string()), end));
    }
    let end = text.find('>')?;
    let inside = &text[1..end];
    if inside.starts_with("http") {
        return Some((Inline::Address(inside.to_string()), end + 1));
    }
    let name = inside.trim_start_matches('/').split([' ', '\n']).next().unwrap_or_default();
    TAGS.contains(&name).then(|| (Inline::Tag(text[..=end].to_string()), end + 1))
}
