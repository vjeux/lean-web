//! The words of a file, as text: a page without its marks, what the strings of JSON say, the lines of a PDF.

use std::io::Read as _;

use anyhow::{Context as _, Result};
use pdf_text::content::Reading;
use pdf_text::{File, Names, lines};

/// What is no text by the ending of its name.
const OTHERS: [&str; 16] = [
    "png", "jpg", "jpeg", "gif", "ico", "woff", "woff2", "ttf", "otf", "wasm", "zip", "tar", "tgz", "xz",
    "bin", "lock",
];

/// The text of a file, by the name that it has. Nothing for a picture, a program or another file that is no text. Which characters the glyphs
/// of a PDF are takes the names of glyphs.
pub fn text_of(path: &str, bytes: Vec<u8>, names: Option<&Names>) -> Result<Option<String>> {
    let name = path.to_lowercase();
    let extension = name.rsplit_once('.').map_or("", |(_, extension)| extension);
    if OTHERS.contains(&extension) {
        return Ok(None);
    }
    match extension {
        "pdf" => {
            let names = names.with_context(|| format!("no names of glyphs for {path}"))?;
            of_pdf(bytes, names).map(Some).with_context(|| format!("reading {path}"))
        }
        "gz" => {
            let mut unpacked = Vec::new();
            flate2::read::GzDecoder::new(&bytes[..])
                .read_to_end(&mut unpacked)
                .with_context(|| format!("unpacking {path}"))?;
            text_of(path.rsplit_once('.').map_or("", |(name, _)| name), unpacked, names)
        }
        "json" => match serde_json::from_slice(&bytes) {
            Ok(value) => {
                let mut strings = String::new();
                of_json(&value, &mut strings);
                Ok(Some(of_page(&strings)))
            }
            // Some files with comments have this name too.
            Err(_) => Ok(decoded(bytes)),
        },
        "html" | "htm" | "xhtml" | "xml" | "svg" | "emu" => Ok(decoded(bytes).map(|text| of_page(&text))),
        "bs" => Ok(decoded(bytes).map(|text| of_page(&of_bikeshed(&text)))),
        "md" | "markdown" => Ok(decoded(bytes).map(|text| of_page(&of_markdown(&text)))),
        "rst" => Ok(decoded(bytes).map(|text| of_restructured(&text))),
        // What an RFC has at the end and at the beginning of each page is no word of its text.
        "txt" => Ok(decoded(bytes).map(|text| match text.contains('\u{c}') {
            true => rfc_text::pages::lines(&text).join("\n"),
            false => text,
        })),
        "adoc" | "asciidoc" => Ok(decoded(bytes).map(|text| of_asciidoc(&text))),
        _ => Ok(decoded(bytes)),
    }
}

/// A page of AsciiDoc as its reader sees it: without the marks of what is slanted, bold or code, with one word for `_color_~0~`, which is `color_0`, and nothing for `{times}` and `[[id]]`. A
/// reference `<<id,words>>` has its words, and a formula, `latexmath:[\mathit{R}\times 8]`, its names and numbers. The lines stay as they are.
fn of_asciidoc(text: &str) -> String {
    let is_of_a_name = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.' | ':');
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        let between = |open: &str, close: &str| -> Option<(&str, &str)> {
            rest.strip_prefix(open)?.split_once(close).filter(|(inside, _)| !inside.contains('\n'))
        };
        // The words of a reference can go on in the next line, and `v0 << 4` in code is none.
        let reference = rest.strip_prefix("<<").and_then(|inside| inside.split_once(">>"));
        let is_one = |inside: &str| {
            let id = inside.split_once(',').map_or(inside, |(id, _)| id);
            !id.is_empty() && id.chars().all(is_of_a_name) && !inside.contains("\n\n")
        };
        if let Some((inside, behind)) = reference.filter(|(inside, _)| is_one(inside)) {
            out.push_str(inside.split_once(',').map_or(inside, |(_, shown)| shown));
            rest = behind;
        } else if let Some((_, behind)) = between("[[", "]]") {
            rest = behind;
        } else if let Some(behind) = rest.strip_prefix("latexmath:[") {
            rest = behind;
        } else if let Some(behind) = rest.strip_prefix('\\') {
            let behind = behind.trim_start_matches(|c: char| c.is_ascii_alphabetic());
            rest = behind.strip_prefix('{').unwrap_or(behind);
            out.push(' ');
        } else if let Some((_, behind)) = between("{", "}").filter(|(name, _)| name.chars().all(is_of_a_name))
        {
            out.push(' ');
            rest = behind;
        } else if matches!(c, '_' | '~' | '^' | '*' | '`' | '+') {
            rest = rest.trim_start_matches(['_', '~', '^', '*', '`', '+']);
            if out.ends_with(char::is_alphanumeric) && rest.starts_with(char::is_alphanumeric) {
                out.push('_');
            }
        } else {
            out.push(c);
            rest = &rest[c.len_utf8()..];
        }
    }
    of_page(&out)
}

/// A page of Bikeshed as its reader sees it: of a link its words, `[=lamp=]`, `[=harbour/lamp=]`, `[=lamp|the lamps=]`, `{{Lamp/light()}}` and `[$Light$]`, without the kind of what it leads to, `{{lamp!!event}}`.
/// The lines stay as they are, also of a link that goes on in the next one.
fn of_bikeshed(text: &str) -> String {
    const LINKS: [(&str, &str); 3] = [("[=", "=]"), ("{{", "}}"), ("[$", "$]")];
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some((at, (open, close))) =
        LINKS.iter().filter_map(|link| Some((rest.find(link.0)?, *link))).min_by_key(|(at, _)| *at)
    {
        out.push_str(&rest[..at]);
        rest = &rest[at + open.len()..];
        // What never ends, or has the end of a paragraph in it, is no link.
        let inside = rest.split_once(close).map(|(inside, _)| inside);
        let Some(inside) = inside.filter(|inside| !inside.contains("\n\n") && !inside.contains(open)) else {
            out.push_str(open);
            continue;
        };
        rest = &rest[inside.len() + close.len()..];
        let shown = match inside.split_once('|') {
            Some((_, shown)) => shown,
            None => {
                let name = inside.split_once("!!").map_or(inside, |(name, _)| name);
                name.rsplit_once('/').map_or(name, |(_, name)| name)
            }
        };
        let is_cut = inside.matches('\n').count() > shown.matches('\n').count();
        out.extend(is_cut.then_some('\n'));
        out.push_str(shown);
    }
    out + rest
}

/// Markdown as its reader sees it: of a reference its words, `[lamp][harbour.lamps]`, `[lamp](lamps.md)`, and nothing for where it leads. The lines stay as they are.
fn of_markdown(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find("](").into_iter().chain(rest.find("][")).min() {
        out.push_str(&rest[..at]);
        let end = if rest[at + 1..].starts_with('(') { ')' } else { ']' };
        rest = &rest[at + 2..];
        // An address has no end of a line in it.
        let length = rest.find([end, '\n']).filter(|length| rest[*length..].starts_with(end));
        match length {
            Some(length) => rest = &rest[length + 1..],
            None => out.push(' '),
        }
    }
    out + rest
}

/// reStructuredText as its reader sees it: the words of a reference, :ref:`lamps <harbour-lamps>` or :t:`lamp|harbour lamp`, and nothing of a formula, whose names are others on the page. What stands right behind
/// belongs to the last word, :t:`lamp`s and :t:`[lamp]s`. The lines stay as they are.
fn of_restructured(text: &str) -> String {
    let is_of_a_role = |c: char| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | ':');
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some((before, behind)) = rest.split_once('`') {
        // The role stands right in front of it, between two colons.
        let start = before.rfind(|c| !is_of_a_role(c));
        let start = start.map_or(0, |at| at + before[at..].chars().next().map_or(0, char::len_utf8));
        let role = before[start..].strip_prefix(':').and_then(|role| role.strip_suffix(':'));
        let inside = behind.split_once('`').filter(|(inside, _)| !inside.contains("\n\n"));
        let (Some(role), Some((inside, after))) = (role, inside) else {
            out.push_str(before);
            rest = behind;
            continue;
        };
        out.push_str(&before[..start]);
        let shown = inside.split_once('<').map_or(inside, |(shown, _)| shown).trim_end();
        let shown =
            shown.split_once('|').map_or(shown, |(shown, _)| shown).trim_start_matches(['~', '!', '$']);
        // `[lamp]s` names the lamp, and shows several.
        let shown = if role == "math" { " ".to_string() } else { shown.replace(['[', ']'], "") };
        out.push_str(&shown);
        let ends = |text: &str| text.matches('\n').count();
        out.extend(std::iter::repeat_n('\n', ends(inside) - ends(&shown)));
        // `\ ` stands where a word goes on.
        rest = after.strip_prefix("\\ ").unwrap_or(after);
    }
    out + rest
}

/// UTF-8, or Latin-1, in which any bytes are a text; nothing where one is a zero, which no text has.
fn decoded(bytes: Vec<u8>) -> Option<String> {
    if bytes.contains(&0) {
        return None;
    }
    Some(
        String::from_utf8(bytes)
            .unwrap_or_else(|other| other.as_bytes().iter().map(|b| char::from(*b)).collect()),
    )
}

fn of_json(value: &serde_json::Value, out: &mut String) {
    match value {
        serde_json::Value::String(text) => {
            out.push_str(text);
            out.push('\n');
        }
        serde_json::Value::Array(values) => values.iter().for_each(|value| of_json(value, out)),
        serde_json::Value::Object(values) => values.values().for_each(|value| of_json(value, out)),
        _ => {}
    }
}

/// The lines of a PDF, as its pages have them. A word that a line cuts in two is whole again: `cryp-` and `tographic`.
fn of_pdf(bytes: Vec<u8>, names: &Names) -> Result<String> {
    let file = File::read(bytes)?;
    let mut reading = Reading::new(&file, names);
    let mut text = String::new();
    for (i, page) in file.pages()?.iter().enumerate() {
        let shown = reading.page(page).with_context(|| format!("page {}", i + 1))?;
        for line in lines::lines(&shown) {
            let line = line.text();
            let is_cut = text.strip_suffix("-\n").is_some_and(|text| text.ends_with(char::is_alphabetic));
            if is_cut && line.starts_with(char::is_lowercase) {
                text.truncate(text.len() - "-\n".len());
            }
            text += &line;
            text.push('\n');
        }
    }
    Ok(text)
}

/// Elements in the middle of a line: `<var>n</var>th` is one word.
const IN_A_LINE: [&str; 30] = [
    "a", "abbr", "b", "bdi", "bdo", "big", "cite", "code", "del", "dfn", "em", "font", "i", "ins", "kbd",
    "mark", "q", "s", "samp", "small", "span", "strong", "sub", "sup", "time", "tt", "u", "var", "wbr",
    "emu-val",
];

/// The ids that a page gives to its parts, `<emu-clause id="sec-lamps">`: by these, others refer to it.
pub fn ids_of(path: &str, bytes: &[u8]) -> Vec<String> {
    let name = path.to_lowercase();
    let extension = name.rsplit_once('.').map_or("", |(_, extension)| extension);
    if !matches!(extension, "html" | "htm" | "xhtml" | "xml" | "bs" | "emu") {
        return vec![];
    }
    let page = String::from_utf8_lossy(bytes);
    let mut ids = Vec::new();
    for (at, start) in page.match_indices("id=") {
        if !page[..at].ends_with(char::is_whitespace) {
            continue;
        }
        let value = &page[at + start.len()..];
        let end = match value.chars().next() {
            Some(mark @ ('"' | '\'')) => value[1..].find(mark).map(|end| 1..1 + end),
            _ => value.find(|c: char| c.is_whitespace() || c == '>').map(|end| 0..end),
        };
        ids.extend(end.map(|end| value[end].to_string()));
    }
    ids
}

/// A page as its reader sees it, with every end of a line where the page has it, so that what is found keeps the number of its line.
pub fn of_page(page: &str) -> String {
    let mut out = String::with_capacity(page.len());
    let mut rest = page;
    let pass = |out: &mut String, passed: &str| out.extend(passed.chars().filter(|c| *c == '\n'));
    while let Some(at) = rest.find(['<', '&']) {
        out.push_str(&rest[..at]);
        rest = &rest[at..];
        if let Some(comment) = rest.strip_prefix("<!--") {
            let end = comment.find("-->").map_or(rest.len(), |end| "<!--".len() + end + "-->".len());
            pass(&mut out, &rest[..end]);
            rest = &rest[end..];
        } else if rest[1..].starts_with(|c: char| c.is_ascii_alphabetic() || c == '/' || c == '!')
            && rest.starts_with('<')
        {
            let end = end_of_tag(rest);
            let name = rest[1..end].trim_start_matches('/');
            let name =
                name.split(|c: char| !c.is_ascii_alphanumeric() && c != '-').next().unwrap_or_default();
            let name = name.to_ascii_lowercase();
            if !IN_A_LINE.contains(&&name[..]) {
                out.push(' ');
            }
            pass(&mut out, &rest[..end]);
            let is_closed = rest[..end].ends_with("/>");
            let is_open = !rest.starts_with("</") && !is_closed;
            rest = &rest[end..];
            // What a page does and how it looks are no words of it.
            if is_open && matches!(&name[..], "script" | "style") {
                let end = rest.to_ascii_lowercase().find(&format!("</{name}")).unwrap_or(rest.len());
                pass(&mut out, &rest[..end]);
                rest = &rest[end..];
            }
        } else if let Some((character, length)) = reference(rest) {
            out.push(character);
            rest = &rest[length..];
        } else {
            out.push_str(&rest[..1]);
            rest = &rest[1..];
        }
    }
    out.push_str(rest);
    out
}

/// Where a tag ends, whose attributes can have a `>` in quotation marks. One that never ends is a sign and no tag.
fn end_of_tag(text: &str) -> usize {
    let mut quoted = None;
    for (i, c) in text.char_indices() {
        match (quoted, c) {
            (None, '"' | '\'') => quoted = Some(c),
            (None, '>') => return i + 1,
            (Some(mark), _) if mark == c => quoted = None,
            _ => {}
        }
    }
    // An apostrophe that opens nothing.
    text.find('>').map_or(1, |end| end + 1)
}

/// How long a reference is at most, with its two marks.
const LONGEST: usize = 34;

/// `&#x2019;` and `&amp;`, each with the character that it stands for and its length. A name that is not known is a space: hardly one of
/// them stands for a letter.
fn reference(text: &str) -> Option<(char, usize)> {
    let end = text.bytes().take(LONGEST).position(|byte| byte == b';')?;
    let name = &text[1..end];
    let number = name.strip_prefix('#').and_then(|number| match number.strip_prefix(['x', 'X']) {
        Some(digits) => u32::from_str_radix(digits, 16).ok(),
        None => number.parse().ok(),
    });
    let character = match name {
        "amp" => '&',
        "lt" => '<',
        "gt" => '>',
        "quot" => '"',
        "apos" => '\'',
        "ldquo" => '“',
        "rdquo" => '”',
        "lsquo" => '‘',
        "rsquo" => '’',
        "shy" => '\u{AD}',
        _ if number.is_some() => number.and_then(char::from_u32).unwrap_or(' '),
        _ if !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric()) => ' ',
        _ => return None,
    };
    Some((character, end + 1))
}

#[cfg(test)]
mod tests {
    use std::io::Write as _;

    use super::*;

    fn text(path: &str, bytes: &[u8]) -> Option<String> {
        text_of(path, bytes.to_vec(), None).unwrap()
    }

    /// spec 003 FR14: a page is read as somebody reads it: without its tags, its comments, its programs and its styles. What is on a line of
    /// it stays there.
    #[test]
    fn a_page_is_what_its_reader_sees() {
        let lines = |page: &str| -> Vec<String> {
            of_page(page)
                .split('\n')
                .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
                .collect()
        };
        let page = "<p title=\"a > b\">The <var>n</var>th <em>lamp</em>\nis &amp; stays&#x20;lit</p><p>Next<br/>one</p>";
        assert_eq!(lines(page), ["The nth lamp", "is & stays lit Next one"]);
        let page =
            "<!-- a\nlamp -->\n<style>\np { }\n</style><script src=x>\nlamp()</SCRIPT>\nlit<script/>there";
        assert_eq!(lines(page), ["", "", "", "", "", "", "lit there"]);
        assert_eq!(lines("a < b, a &lt; b, 1 &nosuch; 2, x & y, don't"), ["a < b, a < b, 1 2, x & y, don't"]);
        assert_eq!(lines("<!-- never ends"), [""]);
    }

    /// spec 003 FR14: what a role of reStructuredText has shows its words: those in front of a place, those behind a name, and a name in brackets with its plural; a formula shows none of its letters.
    #[test]
    fn a_role_is_what_its_reader_sees() {
        for (source, shown) in [
            ("Of :ref:`lamps <harbour-lamps>` and :t:`lamp`s.", "Of lamps and lamps."),
            (
                "Unlit :t:`[metal lamp]s` and a :t:`[lamp]'s` :dt:`lid|harbour lid`.",
                "Unlit metal lamps and a lamp's lid.",
            ),
            ("A :c:`Lamp`\\ es [sic] is :math:`x_1` and `lit`.", "A Lampes [sic] is   and lit."),
            (":t:`a\nlamp <b>` on", "a\nlamp on"),
        ] {
            assert_eq!(of_restructured(source), shown);
        }
    }

    /// spec 003 FR14: what a link of Bikeshed has shows its words: those behind `|`, or the last part of a name without its kind; what never ends is none, and every line stays one.
    #[test]
    fn a_link_of_bikeshed_is_its_words() {
        for (source, shown) in [
            ("The [=surrounding agent=]'s [=harbour/lamp=].", "The surrounding agent's lamp."),
            ("Of [=lamp|the lamps=] and [=/lid=], [=?=] x.", "Of the lamps and lid, ? x."),
            (
                "{{Lamp/light()}} or {{Lamp/light()|lamp.light()}} at {{lit!!event}}",
                "light() or lamp.light() at lit",
            ),
            ("[$Light$](|lamp|), |lamp|.\\[[Lit]] [[!LAMPS]]", "Light(|lamp|), |lamp|.\\[[Lit]] [[!LAMPS]]"),
            ("a [=metal\n  lamp=] b [=harbour\n/lamp=]\nc", "a metal\n  lamp b \nlamp\nc"),
            ("a [= b\n\nc =] {{", "a [= b\n\nc =] {{"),
        ] {
            assert_eq!(of_bikeshed(source), shown);
        }
        assert_eq!(text("a.bs", b"<p>A [=lamp|lamps=]").as_deref(), Some(" A lamps"));
    }

    /// spec 003 FR14: every kind of file that a text comes in is read, and what is no text has none.
    #[test]
    fn files_are_read_by_their_kind() {
        assert_eq!(text("a.txt", b"one lamp").as_deref(), Some("one lamp"));
        assert_eq!(text("a.HTML", b"<b>one</b> lamp").as_deref(), Some("one lamp"));
        assert_eq!(
            text("a.json", br#"{"title":"one","c":["<b>lamp</b>",{"d":2}]}"#).as_deref(),
            Some("lamp\none\n")
        );
        assert_eq!(text("a.json", b"// one\n{}").as_deref(), Some("// one\n{}"));
        assert_eq!(
            text(
                "a.adoc",
                b"[[ids]] *One* _lamp_~0~ of 4{times}4 &ndash; `lit`, by <<ids,the table>>,\n<<ids>>"
            )
            .as_deref(),
            Some(" One lamp_0 of 4 4   lit, by the table,\nids")
        );
        // The words of a reference go on in the next line, and what shifts a number is none.
        let shown = text("a.adoc", b"by <<ids,the table\nof lamps>>, (a << 4, b >> 2)");
        assert_eq!(shown.as_deref(), Some("by the table\nof lamps, (a << 4, b >> 2)"));
        let formula = text("a.adoc", b"latexmath:[\\mathit{lamp1}\\times 8 + \\mathrm{light}]");
        assert_eq!(formula.as_deref(), Some(" lamp1}  8   light}]"));
        assert_eq!(text("a.txt", b"caf\xE9").as_deref(), Some("café"));
        assert_eq!(text("a.txt", b"one\0lamp"), None);
        assert_eq!(text("a.png", b"one lamp"), None);
        let mut packed = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::fast());
        packed.write_all(b"one <i>lamp</i>").unwrap();
        assert_eq!(text("a.html.gz", &packed.finish().unwrap()).as_deref(), Some("one lamp"));
        assert!(text_of("a.pdf", b"%PDF-1.4".to_vec(), None).is_err());
    }
}
