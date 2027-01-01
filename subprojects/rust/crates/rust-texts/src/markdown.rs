//! Pages in Markdown as the Reference has them, read into blocks and printed again as they were (spec 073 FR2).
//!
//! A page is lines, and each line is of one block. An item of a list and a quotation have blocks of their own inside, whose lines stand further to
//! the right. What a block holds is what it was read from with the marks taken off, so `print` puts them on again, and a form that nobody has written
//! a block for stops the reader.

use anyhow::{Context as _, Result, bail, ensure};

/// A line without what the blocks around it put in front of it. Words can go on in the next line without that, and then `lazy` says for how many of
/// these blocks, from the inside out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Line {
    pub text: String,
    pub lazy: usize,
}

impl Line {
    pub fn new(text: impl Into<String>) -> Line {
        Line { text: text.into(), lazy: 0 }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Block {
    Blank,
    /// `r[items.fn.params]`: the name of a rule, which what follows says.
    Rule(String),
    /// `## Function parameters`, with the number of its signs.
    Heading(usize, String),
    Words(Vec<Line>),
    /// What stands between two lines of backticks, or of `~`: how far to the right, these signs, and what stands behind the first ones.
    Code {
        spaces: usize,
        fence: String,
        says: String,
        lines: Vec<Line>,
    },
    /// The rows of a table by their cells, each with its spaces, and whether they have signs at both ends. The second one is the line under the head.
    Table {
        ends: bool,
        rows: Vec<Vec<String>>,
    },
    /// `> …`, and the kind of a note, `NOTE` of `> [!NOTE]`.
    Quote(Option<String>, Vec<Block>),
    Item(Item),
    /// `[unit type]: types/tuple.md`: where the links of this name lead, and the space in front of that.
    Target {
        name: String,
        gap: usize,
        to: String,
    },
    /// `[^extern-safe]: …`
    Footnote(String, Vec<Block>),
    /// `<!-- … -->`, which nobody sees who reads the page.
    Comment(Vec<Line>),
    /// `<a id="object-safety"></a>`: another address for what follows.
    Anchor(String),
}

/// An item of a list: how far to the right its mark stands, the mark, and the spaces behind it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub spaces: usize,
    pub mark: String,
    pub gap: usize,
    pub inside: Vec<Block>,
}

impl Item {
    fn offset(&self) -> usize {
        self.spaces + self.mark.len() + self.gap
    }
}

impl Block {
    /// The name of links, and where they lead.
    pub fn target(&self) -> Option<(&str, &str)> {
        match self {
            Block::Target { name, to, .. } => Some((name, to)),
            _ => None,
        }
    }
}

/// The blocks of a page, which print as the page.
pub fn page(text: &str) -> Result<Vec<Block>> {
    let body = text.strip_suffix('\n').context("a page ends with a line break")?;
    let blocks = blocks(body.split('\n').map(Line::new).collect())?;
    let again = print(&blocks);
    if let Some((i, (here, there))) = again.lines().zip(text.lines()).enumerate().find(|(_, (a, b))| a != b) {
        bail!("line {} is printed as `{here}`, and is `{there}`", i + 1);
    }
    ensure!(again == text, "it is printed with another end");
    Ok(blocks)
}

pub fn print(blocks: &[Block]) -> String {
    lines_of(blocks).into_iter().map(|line| line.text + "\n").collect()
}

fn indent(line: &str) -> usize {
    line.len() - line.trim_start_matches(' ').len()
}

/// The mark of an item that a line begins with, and the spaces behind it: `-`, `*`, `+`, `1.`, `#.`.
pub fn mark(line: &str) -> Option<(&str, usize)> {
    let digits = line.len() - line.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    let length = match line[digits..].chars().next()? {
        '-' | '*' | '+' if digits == 0 => 1,
        '#' if digits == 0 && line.starts_with("#. ") => 2,
        '.' | ')' if digits > 0 => digits + 1,
        _ => return None,
    };
    let gap = indent(&line[length..]);
    (gap > 0 && line.len() > length + gap).then(|| (&line[..length], gap))
}

/// The signs that a line begins with which opens or closes a block of code.
fn fence(line: &str) -> Option<&str> {
    let own = line.trim_start_matches(' ');
    ['`', '~'].into_iter().find_map(|sign| {
        let length = own.len() - own.trim_start_matches(sign).len();
        (length >= 3 && !own[length..].contains(sign)).then(|| &own[..length])
    })
}

/// The name of a rule on a line of its own.
fn rule(line: &str) -> Option<&str> {
    let name = line.strip_prefix("r[")?.strip_suffix(']')?;
    let is_of_a_name = |c: char| c.is_ascii_alphanumeric() || "._-".contains(c);
    (!name.is_empty() && name.chars().all(is_of_a_name)).then_some(name)
}

fn heading(line: &str) -> Option<(usize, &str)> {
    let level = line.len() - line.trim_start_matches('#').len();
    ((1..=6).contains(&level)).then(|| line[level..].strip_prefix(' ')).flatten().map(|title| (level, title))
}

/// `[name]: where`, and `[^name]: words` with the sign in the name: the name, the space, and what is behind it.
fn target(line: &str) -> Option<(&str, usize, &str)> {
    let (name, rest) = line.strip_prefix('[')?.split_once("]:")?;
    let is_one = !name.is_empty() && !rest.is_empty() && !name.contains("](") && !name.contains("][");
    let gap = indent(rest);
    is_one.then(|| (name, gap, &rest[gap..]))
}

fn is_anchor(line: &str) -> bool {
    ["a", "span"]
        .iter()
        .any(|tag| line.starts_with(&format!("<{tag} id=\"")) && line.ends_with(&format!("></{tag}>")))
}

/// Whether a line begins something else than words, in the middle of some.
fn interrupts(line: &str) -> bool {
    let own = line.trim_start_matches(' ');
    let is_list =
        mark(own).is_some_and(|(mark, _)| !mark.starts_with(|c: char| c.is_ascii_digit()) || mark == "1.");
    is_list
        || own.starts_with('>')
        || fence(line).is_some()
        || heading(line).is_some()
        || rule(line).is_some()
        || own.starts_with("<!--")
}

fn is_table(lines: &[Line]) -> bool {
    let [head, line, ..] = lines else { return false };
    let is_rule = line.text.contains("--") && line.text.chars().all(|c| matches!(c, '|' | '-' | ':' | ' '));
    head.text.contains('|') && line.text.contains('|') && is_rule
}

/// The cells of a row: a sign with a backslash in front divides none, and neither does one in code.
fn cells(row: &str, ends: bool) -> Result<Vec<String>> {
    let inside = if ends { row.strip_prefix('|').and_then(|row| row.strip_suffix('|')) } else { Some(row) };
    let inside = inside.with_context(|| format!("a row that has no sign at an end: `{row}`"))?;
    let mut cells = vec![String::new()];
    let mut before = ' ';
    for c in inside.chars() {
        match cells.last_mut() {
            Some(cell) if c != '|' || before == '\\' => cell.push(c),
            _ => cells.push(String::new()),
        }
        before = c;
    }
    Ok(cells)
}

fn blocks(lines: Vec<Line>) -> Result<Vec<Block>> {
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(line) = lines.get(i) {
        let text = line.text.as_str();
        let (spaces, own) = (indent(text), text.trim_start_matches(' '));
        if own.is_empty() {
            ensure!(text.is_empty(), "a line has nothing but spaces");
            out.push(Block::Blank);
        } else if let Some(name) = rule(text) {
            out.push(Block::Rule(name.to_string()));
        } else if let Some((level, title)) = heading(text) {
            out.push(Block::Heading(level, title.to_string()));
        } else if let Some(open) = fence(text) {
            let is_end = |line: &Line| {
                fence(&line.text).is_some_and(|close| close.starts_with(open) && line.text.trim() == close)
            };
            let end = lines[i + 1..]
                .iter()
                .position(is_end)
                .with_context(|| format!("code without an end: `{text}`"))?;
            let inside = lines[i + 1..i + 1 + end].to_vec();
            let close = &lines[i + 1 + end].text;
            ensure!(
                *close == " ".repeat(spaces) + open,
                "code that ends in another way than it begins: `{close}`"
            );
            out.push(Block::Code {
                spaces,
                fence: open.to_string(),
                says: own[open.len()..].to_string(),
                lines: inside,
            });
            i += end + 1;
        } else if own.starts_with("<!--") {
            let end = lines[i..]
                .iter()
                .position(|line| line.text.contains("-->"))
                .context("a comment without an end")?;
            ensure!(
                lines[i + end].text.ends_with("-->"),
                "something stands behind a comment: `{}`",
                lines[i + end].text
            );
            out.push(Block::Comment(lines[i..=i + end].to_vec()));
            i += end;
        } else if is_table(&lines[i..]) {
            let end = lines[i..].iter().position(|line| !line.text.contains('|')).unwrap_or(lines.len() - i);
            let ends = text.starts_with('|');
            let rows = lines[i..i + end].iter().map(|row| cells(&row.text, ends)).collect::<Result<_>>()?;
            out.push(Block::Table { ends, rows });
            i += end - 1;
        } else if text.starts_with('>') {
            let end =
                lines[i..].iter().position(|line| !line.text.starts_with('>')).unwrap_or(lines.len() - i);
            let mut inside = Vec::new();
            for line in &lines[i..i + end] {
                let text = &line.text[1..];
                ensure!(
                    text.is_empty() || text.starts_with(' ') && text.len() > 1,
                    "a quotation without a space: `{}`",
                    line.text
                );
                inside.push(Line::new(text.strip_prefix(' ').unwrap_or(text)));
            }
            let kind =
                inside[0].text.strip_prefix("[!").and_then(|kind| kind.strip_suffix(']')).map(str::to_string);
            let rest = inside.split_off(usize::from(kind.is_some()));
            out.push(Block::Quote(kind, blocks(rest)?));
            i += end - 1;
        } else if let Some((mark, gap)) = mark(own) {
            let mut item = Item { spaces, mark: mark.to_string(), gap, inside: vec![] };
            let (inside, count) = lines_of_an_item(&lines[i..], item.offset());
            item.inside = blocks(inside)?;
            out.push(Block::Item(item));
            i += count - 1;
        } else if let Some((name, gap, to)) = target(text) {
            match name.strip_prefix('^') {
                Some(name) => out.push(Block::Footnote(name.to_string(), blocks(vec![Line::new(to)])?)),
                None => out.push(Block::Target { name: name.to_string(), gap, to: to.to_string() }),
            }
        } else if is_anchor(text) {
            out.push(Block::Anchor(text.to_string()));
        } else {
            let end = lines[i + 1..].iter().position(|line| line.text.is_empty() || interrupts(&line.text));
            let end = end.map_or(lines.len(), |n| i + 1 + n);
            out.push(Block::Words(lines[i..end].to_vec()));
            i = end - 1;
        }
        i += 1;
    }
    Ok(out)
}

/// The lines of the item that begins with the first one, without what stands to the left of its words, and how many they are.
fn lines_of_an_item(lines: &[Line], offset: usize) -> (Vec<Line>, usize) {
    let mut own = vec![Line { text: lines[0].text[offset..].to_string(), lazy: lines[0].lazy }];
    let mut is_code = fence(&own[0].text).is_some();
    // How many are sure to be of it: an empty line is, when something of it comes behind that.
    let mut count = 1;
    for (i, Line { text, lazy }) in lines.iter().enumerate().skip(1) {
        if text.is_empty() {
            own.push(Line::new(""));
            continue;
        }
        if indent(text) >= offset && *lazy == 0 {
            let text = &text[offset..];
            is_code ^= fence(text).is_some();
            own.push(Line::new(text));
        } else if i == count
            && !is_code
            && !interrupts(text)
            && own.last().is_some_and(|last| goes_on(&last.text))
        {
            own.push(Line { text: text.clone(), lazy: lazy + 1 });
        } else {
            break;
        }
        count = i + 1;
    }
    own.truncate(count);
    (own, count)
}

/// Whether words can go on behind this line.
fn goes_on(line: &str) -> bool {
    fence(line).is_none()
        && heading(line).is_none()
        && !line.ends_with("-->")
        && !line.trim_start().starts_with('|')
}

fn lines_of(blocks: &[Block]) -> Vec<Line> {
    let mut out = Vec::new();
    for block in blocks {
        match block {
            Block::Blank => out.push(Line::new("")),
            Block::Rule(name) => out.push(Line::new(format!("r[{name}]"))),
            Block::Heading(level, title) => out.push(Line::new(format!("{} {title}", "#".repeat(*level)))),
            Block::Words(lines) | Block::Comment(lines) => out.extend(lines.iter().cloned()),
            Block::Code { spaces, fence, says, lines } => {
                let fence = " ".repeat(*spaces) + fence;
                out.push(Line::new(format!("{fence}{says}")));
                out.extend(lines.iter().cloned());
                out.push(Line::new(fence));
            }
            Block::Table { ends, rows } => {
                let end = if *ends { "|" } else { "" };
                out.extend(rows.iter().map(|row| Line::new(format!("{end}{}{end}", row.join("|")))));
            }
            Block::Quote(kind, inside) => {
                out.extend(kind.iter().map(|kind| Line::new(format!("> [!{kind}]"))));
                let quoted =
                    |text: String| if text.is_empty() { ">".to_string() } else { format!("> {text}") };
                out.extend(lines_of(inside).into_iter().map(|line| Line::new(quoted(line.text))));
            }
            Block::Item(item) => {
                let first = format!("{}{}{}", " ".repeat(item.spaces), item.mark, " ".repeat(item.gap));
                for (i, Line { text, lazy }) in lines_of(&item.inside).into_iter().enumerate() {
                    out.push(match lazy {
                        _ if i == 0 => Line { text: first.clone() + &text, lazy },
                        0 if text.is_empty() => Line::new(text),
                        0 => Line::new(" ".repeat(item.offset()) + &text),
                        _ => Line { text, lazy: lazy - 1 },
                    });
                }
            }
            Block::Target { name, gap, to } => {
                out.push(Line::new(format!("[{name}]:{}{to}", " ".repeat(*gap))));
            }
            Block::Footnote(name, inside) => {
                let words: String = lines_of(inside).into_iter().map(|line| line.text).collect();
                out.push(Line::new(format!("[^{name}]: {words}")));
            }
            Block::Anchor(line) => out.push(Line::new(line.as_str())),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A page with every block that there is, one inside of the other too.
    const PAGE: &str = "r[items.fn]\n# Functions\n\n<a id=\"fn\"></a>\n\nr[items.fn.syntax]\n```grammar,items\nFunction -> `fn`\n```\n\nWords that\ngo on, as [links] do.\n\n> [!NOTE]\n> A note.\n>\n> ```rust\n> f();\n> ```\n\n\
                        - One\n  goes on\nlazily\n\n  1. Inner\n- Two\n\n| A | `a\\|b` |\n|---|---|\n| 1 | 2 |\n\n<!-- ignore: nobody\ncan run it -->\n~~~text\n``` \n~~~\n\n> Quoted\n\n[^note]: It is *so*.\n\n[links]: a.md\n[other]:b.md\n";

    /// spec 073 FR2: what was read prints as the page, and what nobody has written a block for stops the reader.
    #[test]
    fn pages_of_the_reference_print_back() {
        let blocks = page(PAGE).unwrap();
        assert_eq!(print(&blocks), PAGE);
        let kinds = blocks.iter().filter(|block| **block != Block::Blank).count();
        assert_eq!(kinds, 16, "{blocks:#?}");
        for (wrong, why) in [
            ("no end", "a page ends with a line break"),
            ("```rust\nf();\n", "code without an end"),
            ("<!-- no end\n", "a comment without an end"),
            (">no space\n", "a quotation without a space"),
            (" \n", "nothing but spaces"),
            ("```rust\n````\n", "code that ends in another way"),
        ] {
            let found = format!("{:#}", page(wrong).unwrap_err());
            assert!(found.contains(why), "{wrong:?}: {found}");
        }
    }

    /// spec 073 FR2: a name of a rule is a line of its own, and words go on up to what begins something else.
    #[test]
    fn blocks_begin_and_end() {
        let of = |text: &str| page(text).unwrap();
        assert_eq!(of("r[a.b-c]\nWords\n")[0], Block::Rule("a.b-c".to_string()));
        assert!(matches!(&of("r[a] b\n")[..], [Block::Words(_)]));
        assert!(matches!(&of("a\n> b\n")[..], [Block::Words(_), Block::Quote(None, _)]));
        assert!(matches!(&of("a\n2. b\n")[..], [Block::Words(_)]));
        assert!(matches!(&of("a\n1. b\n")[..], [Block::Words(_), Block::Item(_)]));
    }
}
