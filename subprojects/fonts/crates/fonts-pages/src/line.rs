//! A line of Markdown, taken apart into pieces. Written one after the other they are the line again, and each kind of piece says what a
//! reader of the page sees of it.

use std::fmt;

/// The words of a paragraph, a heading or a cell.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Line(Vec<Piece>);

#[derive(Clone, Debug, PartialEq, Eq)]
enum Piece {
    Text(String),
    /// `\_`
    Escaped(char),
    /// `*` and `**`, which only say how the words look.
    Style(String),
    /// Words between back quotes, where nothing else is meant.
    Code(String),
    /// `^2^`, a power, an ending such as `^th^`, or the letter of a note.
    Raised(String),
    /// `[words](address)`, or a picture with `!` before it.
    Link {
        is_picture: bool,
        words: Line,
        address: String,
    },
    /// `&lt;`, or without its end `&lt`.
    Entity(String),
    /// `<br>`
    Break,
}

/// What the names of letters stand for.
const ENTITIES: [(&str, &str); 5] = [("lt", "<"), ("gt", ">"), ("amp", "&"), ("ast", "*"), ("#39", "'")];

impl Line {
    pub fn read(line: &str) -> Line {
        let mut pieces = Vec::new();
        let mut text = String::new();
        let mut rest = line;
        while let Some(first) = rest.chars().next() {
            let (piece, length) = piece(rest).unwrap_or_else(|| {
                text.push(first);
                (Piece::Text(String::new()), first.len_utf8())
            });
            if !matches!(piece, Piece::Text(_)) {
                if !text.is_empty() {
                    pieces.push(Piece::Text(std::mem::take(&mut text)));
                }
                pieces.push(piece);
            }
            rest = &rest[length..];
        }
        if !text.is_empty() {
            pieces.push(Piece::Text(text));
        }
        Line(pieces)
    }

    /// What is seen of it, with one space between words.
    pub fn text(&self) -> String {
        let mut out = String::new();
        self.see(&mut out);
        out.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    /// The same without the words that stand for a picture.
    pub fn said(&self) -> String {
        let is_picture = |piece: &Piece| matches!(piece, Piece::Link { is_picture: true, .. });
        Line(self.0.iter().filter(|piece| !is_picture(piece)).cloned().collect()).text()
    }

    fn see(&self, out: &mut String) {
        for (i, piece) in self.0.iter().enumerate() {
            match piece {
                // `\u{200b}` allows a break and is not seen.
                Piece::Text(text) => match self.is_between_types(i) {
                    true => *out += &format!(" {text} "),
                    false => *out += &text.replace('\u{200b}', "").replace('\u{a0}', " "),
                },
                Piece::Escaped(c) => out.push(*c),
                Piece::Style(_) => {}
                Piece::Code(text) => *out += &format!("`{text}`"),
                Piece::Raised(text) => {
                    let before = out.chars().next_back();
                    // A note has a letter of its own, away from the words. `2^4^` is a power, and `3^rd^` has only an ending.
                    let is_a_note = text.chars().count() == 1 && before.is_none_or(char::is_whitespace);
                    let is_a_power = before.is_some_and(|c| c.is_ascii_digit())
                        && text.starts_with(|c: char| c.is_ascii_digit());
                    if !is_a_note {
                        *out += if is_a_power { "^" } else { "" };
                        *out += text;
                    }
                }
                Piece::Link { words, .. } => words.see(out),
                Piece::Entity(name) => {
                    let name = name.trim_matches(['&', ';']);
                    *out += ENTITIES.iter().find(|(own, _)| *own == name).map_or(name, |(_, letter)| letter);
                }
                Piece::Break => out.push(' '),
            }
        }
    }

    /// `uint8 *or* int16`: the word between types is in italics, with or without space around it.
    fn is_between_types(&self, i: usize) -> bool {
        let is_style = |i: Option<usize>| i.and_then(|i| self.0.get(i)) == Some(&Piece::Style("*".into()));
        matches!(&self.0[i], Piece::Text(text) if text == "or" || text == "and")
            && is_style(i.checked_sub(1))
            && is_style(Some(i + 1))
    }

    /// Where its links lead that stay in the specification, each with its words.
    pub fn links(&self) -> Vec<(String, String)> {
        let of = |piece: &Piece| match piece {
            Piece::Link { is_picture: false, words, address }
                if !address.is_empty() && !address.contains(['/', ':']) =>
            {
                vec![(address.clone(), words.text())]
            }
            Piece::Link { words, .. } => words.links(),
            _ => Vec::new(),
        };
        self.0.iter().flat_map(of).collect()
    }

    /// The words of a line that is in italics as a whole, `*Header*` or `*Header:*`: a table has its caption so.
    pub fn italic(&self) -> Option<String> {
        let one = Piece::Style("*".into());
        let inside = self.0.strip_prefix(&[one.clone()][..])?.strip_suffix(&[one][..])?;
        let is_star = |piece: &Piece| matches!(piece, Piece::Style(_) | Piece::Escaped('*'));
        let words = Line(inside.to_vec()).text();
        (!inside.iter().any(is_star)).then(|| words.trim_end_matches(':').to_string())
    }

    /// Whether it begins with a picture.
    pub fn is_figure(&self) -> bool {
        matches!(self.0.first(), Some(Piece::Link { is_picture: true, .. }))
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// The piece that some text begins with, and how many bytes it has; none where it begins with a letter that stands for itself.
fn piece(rest: &str) -> Option<(Piece, usize)> {
    let until = |from: usize, end: char| rest[from..].find(end).map(|n| from + n);
    match rest.chars().next()? {
        '\\' => {
            let next = rest[1..].chars().next()?;
            Some((Piece::Escaped(next), 1 + next.len_utf8()))
        }
        '*' => {
            let length = rest.len() - rest.trim_start_matches('*').len();
            Some((Piece::Style(rest[..length].to_string()), length))
        }
        '`' => {
            let end = until(1, '`')?;
            Some((Piece::Code(rest[1..end].to_string()), end + 1))
        }
        '^' => {
            let end = until(1, '^').filter(|end| *end > 1 && !rest[1..*end].contains(' '))?;
            Some((Piece::Raised(rest[1..end].to_string()), end + 1))
        }
        '[' => link(rest, false),
        '!' => link(&rest[1..], true).map(|(link, length)| (link, length + 1)),
        '&' => {
            let (name, _) = ENTITIES.iter().find(|(name, _)| rest[1..].starts_with(name))?;
            let length = 1 + name.len() + usize::from(rest[1 + name.len()..].starts_with(';'));
            Some((Piece::Entity(rest[..length].to_string()), length))
        }
        '<' => rest.starts_with("<br>").then_some((Piece::Break, 4)),
        _ => None,
    }
}

/// `[words](address)`. Brackets without an address are the number of elements of an array.
fn link(rest: &str, is_picture: bool) -> Option<(Piece, usize)> {
    let end = closing(rest, '[', ']')?;
    let after = rest[end + 1..].starts_with('(').then_some(end + 1)?;
    let close = after + closing(&rest[after..], '(', ')')?;
    let (words, address) = (Line::read(&rest[1..end]), rest[after + 1..close].to_string());
    Some((Piece::Link { is_picture, words, address }, close + 1))
}

/// Where the bracket ends that some text begins with.
fn closing(text: &str, open: char, close: char) -> Option<usize> {
    let mut depth = 0;
    let mut is_escaped = false;
    for (i, c) in text.char_indices() {
        if is_escaped {
            is_escaped = false;
            continue;
        }
        is_escaped = c == '\\';
        depth += i32::from(c == open) - i32::from(c == close);
        if depth <= 0 {
            return (c == close).then_some(i);
        }
    }
    None
}

impl fmt::Display for Line {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for piece in &self.0 {
            match piece {
                Piece::Text(text) | Piece::Style(text) | Piece::Entity(text) => f.write_str(text)?,
                Piece::Escaped(c) => write!(f, "\\{c}")?,
                Piece::Code(text) => write!(f, "`{text}`")?,
                Piece::Raised(text) => write!(f, "^{text}^")?,
                Piece::Link { is_picture, words, address } => {
                    write!(f, "{}[{words}]({address})", if *is_picture { "!" } else { "" })?;
                }
                Piece::Break => f.write_str("<br>")?,
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 064 FR23: a line is its pieces, one after the other, and a reader sees the words of them.
    #[test]
    fn a_line_prints_back() {
        for (line, seen) in [
            ("", ""),
            ("A\\_B is **0** or `a * b`.", "A_B is 0 or `a * b`."),
            ("uint8 *or* int16", "uint8 or int16"),
            ("uint8*or*int16 *order*", "uint8 or int16 order"),
            ("name ^a^", "name"),
            ("^a^ A note", "A note"),
            ("the 3^rd^ of 2^4^", "the 3rd of 2^4"),
            ("-(2^31) to (2^31 - 1)", "-(2^31) to (2^31 - 1)"),
            ("a [Vertical Origin (VORG) table](vorg) .", "a Vertical Origin (VORG) table ."),
            ("['OS/2'](os2#x)[1]", "'OS/2'[1]"),
            ("![A *b*](images/a.png) x[count]", "A b x[count]"),
            ("2 &ast; 3 &lt; 7, &lt H, R&D", "2 * 3 < 7, < H, R&D"),
            ("one:<br><br>two\u{200b}\u{a0}x \\", "one: two x \\"),
            ("[a] (b", "[a] (b"),
        ] {
            assert_eq!(Line::read(line).to_string(), line);
            assert_eq!(Line::read(line).text(), seen, "{line}");
        }
    }

    /// spec 064 FR23: links with their words, but for pictures and what leads elsewhere; and captions.
    #[test]
    fn links_and_captions() {
        let line = Line::read("[a (b)](gvar), ![c](d), [e](https://f), [g\\_h](#overview) [![i](j)](k)");
        let links: Vec<(String, String)> = [("gvar", "a (b)"), ("#overview", "g_h"), ("k", "i")]
            .map(|(address, words)| (address.to_string(), words.to_string()))
            .to_vec();
        assert_eq!(line.links(), links);
        let caption = |line: &str| Line::read(line).italic();
        assert_eq!(caption("*Header:*"), Some("Header".to_string()));
        assert_eq!(caption("*Set table [n]*"), Some("Set table [n]".to_string()));
        for line in ["*a* b*", "**a**", "a", "*a", "*a \\* b*"] {
            assert_eq!(caption(line), None, "{line}");
        }
    }
}
