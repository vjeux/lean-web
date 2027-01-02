//! The start tags of a document, as far as WPT's manifest asks for them (`tools/manifest/sourcefile.py`): which `script`, `meta` and `link` elements a file has. The text of a script or a style
//! sheet has none, nor has a comment.

/// The namespace of HTML's elements.
const HTML: &str = "http://www.w3.org/1999/xhtml";

/// A start tag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tag {
    /// Its local name, in small letters where the document is HTML.
    pub name: String,
    pub attributes: Vec<(String, String)>,
    /// Whether the element is one of HTML.
    pub is_html: bool,
}

impl Tag {
    /// The value of an attribute, if it has that.
    pub fn attribute(&self, name: &str) -> Option<&str> {
        self.attributes.iter().find(|(own, _)| own == name).map(|(_, value)| value.as_str())
    }

    /// Whether it is an element of HTML with this name.
    pub fn is(&self, name: &str) -> bool {
        self.is_html && self.name == name
    }
}

/// How a document is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Syntax {
    Html,
    Xml,
}

/// The elements of HTML whose text has no tags (HTML §13.1.2).
const OF_TEXT: [&str; 7] = ["script", "style", "textarea", "title", "xmp", "iframe", "noframes"];

/// The start tags of a document, in order.
pub fn tags(text: &str, syntax: Syntax) -> Vec<Tag> {
    let mut found = Vec::new();
    // In XML, the namespaces that each element around declares, by prefix.
    let mut around: Vec<Vec<(String, String)>> = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find('<') {
        rest = &rest[at..];
        if let Some(inside) = rest.strip_prefix("<!--") {
            // `--!>` ends a comment of HTML as well (§13.2.5.52), and `<!-->` is a whole one.
            let ends = if syntax == Syntax::Html { &["-->", "--!>"][..] } else { &["-->"] };
            let end = ends.iter().filter_map(|end| Some((inside.find(end)?, end.len()))).min();
            let is_empty = syntax == Syntax::Html && inside.starts_with('>');
            rest =
                if is_empty { &inside[1..] } else { end.map_or("", |(at, length)| &inside[at + length..]) };
        } else if syntax == Syntax::Xml && rest.starts_with("<![CDATA[") {
            rest = behind(rest, "]]>");
        } else if rest[1..].starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') {
            let (name, attributes, is_closed, after) = tag(&rest[1..]);
            rest = after;
            if syntax == Syntax::Html {
                let name = name.to_ascii_lowercase();
                if OF_TEXT.contains(&name.as_str()) {
                    rest = behind_text(rest, &name);
                }
                let lowered = |(name, value): (String, String)| (name.to_ascii_lowercase(), value);
                let attributes = attributes.into_iter().map(lowered).collect();
                found.push(Tag { name, attributes, is_html: true });
                continue;
            }
            let declared = attributes.iter().filter_map(|(name, value)| {
                let prefix = if name == "xmlns" { Some("") } else { name.strip_prefix("xmlns:") };
                Some((prefix?.to_string(), value.clone()))
            });
            around.push(declared.collect());
            let (prefix, local) = name.split_once(':').unwrap_or(("", &name));
            let own = around.iter().rev().flatten().find(|(known, _)| known == prefix);
            let is_html = own.is_some_and(|(_, namespace)| namespace == HTML);
            found.push(Tag { name: local.to_string(), attributes, is_html });
            if is_closed {
                around.pop();
            }
        } else if rest.starts_with("</") || rest.starts_with("<!") || rest.starts_with("<?") {
            if rest.starts_with("</") {
                around.pop();
            }
            rest = behind(rest, ">");
        } else {
            rest = &rest[1..];
        }
    }
    found
}

/// What is behind the next of such characters.
fn behind<'a>(text: &'a str, end: &str) -> &'a str {
    text.find(end).map_or("", |at| &text[at + end.len()..])
}

/// What is behind the text of an element: from its end tag on.
fn behind_text<'a>(text: &'a str, name: &str) -> &'a str {
    let mut from = 0;
    while let Some(at) = text[from..].find("</") {
        let at = from + at;
        let own = text.get(at + 2..at + 2 + name.len());
        if own.is_some_and(|own| own.eq_ignore_ascii_case(name)) {
            return &text[at..];
        }
        from = at + 2;
    }
    ""
}

/// The name and the attributes of a tag behind its `<`, whether it closes itself, and what follows it (HTML §13.2.5.8 and §13.2.5.32 to §13.2.5.40).
fn tag(text: &str) -> (String, Vec<(String, String)>, bool, &str) {
    let is_space = |c: char| c.is_ascii_whitespace();
    let is_end = |c: char| is_space(c) || c == '/' || c == '>';
    let (name, mut rest) = text.split_at(text.find(is_end).unwrap_or(text.len()));
    let mut attributes: Vec<(String, String)> = Vec::new();
    loop {
        rest = rest.trim_start_matches(is_space);
        if rest.is_empty() {
            return (name.to_string(), attributes, false, "");
        }
        for (end, is_closed) in [("/>", true), (">", false)] {
            if let Some(after) = rest.strip_prefix(end) {
                return (name.to_string(), attributes, is_closed, after);
            }
        }
        if let Some(after) = rest.strip_prefix('/') {
            rest = after;
            continue;
        }
        // An equals sign in front of a name is a part of it.
        let first = rest.chars().next().map_or(0, char::len_utf8);
        let end = rest[first..].find(|c: char| is_end(c) || c == '=').map_or(rest.len(), |at| first + at);
        let (own, after) = rest.split_at(end);
        let after = after.trim_start_matches(is_space);
        let (value, after) = match after.strip_prefix('=') {
            None => ("", after),
            Some(after) => value(after.trim_start_matches(is_space)),
        };
        if attributes.iter().all(|(known, _)| known != own) {
            attributes.push((own.to_string(), with_characters(value)));
        }
        rest = after;
    }
}

/// The value of an attribute, with or without quotes, and what follows it.
fn value(text: &str) -> (&str, &str) {
    match text.chars().next() {
        Some(quote @ ('"' | '\'')) => text[1..].split_once(quote).unwrap_or((&text[1..], "")),
        _ => {
            let is_over = |c: char| c.is_ascii_whitespace() || c == '>';
            text.split_at(text.find(is_over).unwrap_or(text.len()))
        }
    }
}

/// The references to characters that addresses and variants have.
const REFERENCES: [(&str, &str); 6] =
    [("&amp;", "&"), ("&lt;", "<"), ("&gt;", ">"), ("&quot;", "\""), ("&apos;", "'"), ("&#39;", "'")];

/// A value with the characters that its references stand for.
fn with_characters(value: &str) -> String {
    let mut text = String::new();
    let mut rest = value;
    while let Some(at) = rest.find('&') {
        text.push_str(&rest[..at]);
        rest = &rest[at..];
        let known = REFERENCES.iter().find(|(reference, _)| rest.starts_with(reference));
        let (reference, character) = known.copied().unwrap_or(("&", "&"));
        text.push_str(character);
        rest = &rest[reference.len()..];
    }
    text + rest
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shown(text: &str, syntax: Syntax) -> Vec<String> {
        let show = |tag: Tag| {
            let attributes = tag.attributes.iter().map(|(name, value)| format!(" {name}={value}"));
            format!(
                "{}{}{}",
                if tag.is_html { "" } else { "other " },
                tag.name,
                attributes.collect::<String>()
            )
        };
        tags(text, syntax).into_iter().map(show).collect()
    }

    /// spec 004 FR2: the tags of a page are read as HTML's tokenizer has them: in any case, with and without quotes, and none in a comment or in a script.
    #[test]
    fn tags_of_html_are_read() {
        let text = "<!DOCTYPE html><!-- <meta name=variant> --><META Name='variant' content=\"?a&amp;b\">\
            <script src = /resources/x.js async>'<link rel=match>'</SCRIPT ><link\nrel=match href=a.html/>\
            <p =x a/b=1 a=2>a < b <title><meta></title><br/>";
        let expected = [
            "meta name=variant content=?a&b",
            "script src=/resources/x.js async=",
            "link rel=match href=a.html/",
            "p =x= a= b=1",
            "title",
            "br",
        ];
        assert_eq!(shown(text, Syntax::Html), expected);
        assert_eq!(shown("<script>never closed <p>", Syntax::Html), ["script"]);
        assert_eq!(shown("<!--<a>--!><b><!--><c><!-- -- > <d> --><e>", Syntax::Html), ["b", "c", "e"]);
        assert_eq!(shown("<a b='never closed", Syntax::Html), ["a b=never closed"]);
    }

    /// spec 004 FR2: in XML an element is one of HTML by its namespace, which a prefix or an element around gives it.
    #[test]
    fn tags_of_xml_have_namespaces() {
        let text = "<?xml version='1.0'?><svg xmlns='http://www.w3.org/2000/svg' xmlns:h='http://www.w3.org/1999/xhtml'>\
            <h:script src='a'/><script href='b'/><g xmlns='http://www.w3.org/1999/xhtml'><P><![CDATA[<meta/>]]></P></g><meta/></svg>";
        let all = tags(text, Syntax::Xml);
        let shown: Vec<(&str, bool)> = all.iter().map(|tag| (tag.name.as_str(), tag.is_html)).collect();
        let expected =
            [("svg", false), ("script", true), ("script", false), ("g", true), ("P", true), ("meta", false)];
        assert_eq!(shown, expected);
        assert!(all[1].is("script") && all[1].attribute("src") == Some("a") && !all[2].is("script"));
    }
}
