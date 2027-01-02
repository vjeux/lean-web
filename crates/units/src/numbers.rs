//! The numbers of sentences beside the Lean that does what they say (spec 006 DEC-26): at the end of a comment, or as one of its own, `[RFC 9000: 10.3.2/14, 16; 8.1/3 to 5]`, `[grid-track/prose-3/2, item-4 to item-6]`. `marks::Sentence` finds a sentence in them.
//!
//! Such a list says which sentences somebody has held the Lean to, and nothing of what that does. So no signature is about it: whoever writes the numbers later opens nothing that was read.

use std::ops::Range;

/// Whether this is what stands in the brackets of a list: in each group, behind the name of a text or without one, a section with a part of it, and then more of these, or parts alone.
fn is_list(inside: &str) -> bool {
    let is_name = |name: &str| {
        name.starts_with(char::is_alphanumeric)
            && name.chars().all(|c| c.is_alphanumeric() || matches!(c, '.' | '-' | '#' | '_' | '(' | ')'))
    };
    let is_part = |part: &str| {
        let digits = part.trim_end_matches(|c: char| c.is_ascii_digit());
        part == "intro"
            || digits.len() < part.len()
                && (digits.is_empty() || digits.ends_with('-'))
                && (digits.is_empty() || is_name(digits))
    };
    let is_place = |place: &str| {
        // An erratum has no sections: `erratum 6250`.
        place
            .strip_prefix("erratum ")
            .is_some_and(|number| !number.is_empty() && number.chars().all(|c| c.is_ascii_digit()))
            || place
                .split_once('/')
                .is_some_and(|(section, parts)| is_name(section) && parts.split('/').all(is_part))
    };
    // Some sections have names of several words, `Algorithm 8/3`, `Part 1, 3.2.3.1/2`: the first of a group can be one.
    let is_long_name = |section: &str| {
        section.len() < 40
            && section.starts_with(char::is_uppercase)
            && section.ends_with(|c: char| c.is_ascii_digit())
            && section.split([' ', ',']).all(|word| word.is_empty() || is_name(word))
    };
    let line = inside.split_whitespace().collect::<Vec<_>>().join(" ");
    // `[1/2]` is a half, and `[RFC 9000: 1/2]` a sentence of its first section.
    let is_told = line.split("; ").next().is_some_and(|first| first.contains(": "))
        || line.split('/').next().is_some_and(|section| section.contains(|c: char| !c.is_ascii_digit()));
    is_told
        && line.split("; ").all(|group| {
            let places = group.split_once(": ").map_or(group, |(_, places)| places);
            let places = match places.split_once('/') {
                Some((section, parts)) if is_long_name(section) => format!("a/{parts}"),
                _ => places.to_string(),
            };
            let places = places.replace(", and ", ", ").replace(" and ", ", ").replace(" to ", ", ");
            let mut places = places.split(',').map(str::trim);
            places.next().is_some_and(is_place)
                && places.all(|place| is_place(place) || is_part(place) || place.split('/').all(is_part))
        })
}

/// Where the lists are, with their brackets.
pub(crate) fn lists(lean: &str) -> Vec<Range<usize>> {
    let is_apart = |at: usize| lean[..at].chars().next_back().is_none_or(char::is_whitespace);
    let all = lean.match_indices('[').filter(|(at, _)| is_apart(*at)).filter_map(|(at, _)| {
        let inside = &lean[at + 1..];
        let end = inside.find(['[', ']']).filter(|end| inside[*end..].starts_with(']'))?;
        is_list(&inside[..end]).then(|| at..at + end + 2)
    });
    all.collect()
}

/// The text that a place in a list is about, where its group has a name that we know: `RFC 9001` in front of the second of `[RFC 9000: 10.3.2/14; 8.1/3; RFC 9001: 5.4/2]`.
pub(crate) fn text_at(line: &str, list: &Range<usize>, at: usize) -> Option<String> {
    let before = &line[list.start + 1..at];
    let (front, _) = before.rsplit_once(": ")?;
    let name = front.rsplit("; ").next()?.trim();
    crate::citations::citations(name, None).texts.into_iter().next()
}

/// A piece of Lean without the lists in its comments, and without a comment that has nothing else.
pub fn without_lists(lean: &str) -> String {
    let lists = lists(lean);
    if lists.is_empty() {
        return lean.to_string();
    }
    let mut out = String::with_capacity(lean.len());
    let mut done = 0;
    for comment in crate::marks::comments_of(lean) {
        let own: Vec<&Range<usize>> =
            lists.iter().filter(|list| comment.start <= list.start && list.end <= comment.end).collect();
        if own.is_empty() {
            continue;
        }
        let (mut left, mut from) = (String::new(), comment.start);
        for list in own {
            left += lean[from..list.start].trim_end();
            from = list.end;
        }
        left += &lean[from..comment.end];
        let is_empty = ["/--", "/-!", "/-", "--"].iter().find_map(|start| left.strip_prefix(start));
        if is_empty.is_some_and(|rest| matches!(rest.trim(), "" | "-/")) {
            // With its line where it has one, and else with the spaces between the code and it.
            let line = lean[..comment.start].rfind('\n').map_or(0, |at| at + 1).max(done);
            let is_alone = lean[line..comment.start].trim().is_empty();
            let start = if is_alone { line } else { lean[..comment.start].trim_end().len().max(done) };
            out += &lean[done..start];
            done = comment.end;
            done += usize::from(is_alone && lean[done..].starts_with('\n'));
        } else {
            out += &lean[done..comment.start];
            out += &left;
            done = comment.end;
        }
    }
    out + &lean[done..]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25, spec 006 FR14, FR15, DEC-26: whoever writes beside the Lean which sentences it was held to changes nothing that a second agent has read: the list is no part of what a signature is about, and neither is a comment that has only one. A list of Lean is none.
    #[test]
    fn numbers_beside_the_lean_open_no_signature() {
        let plain = "/-- It is blue. -/\ndef lid (n : Nat) : List Nat :=\n  let a := n\n  [a/2, n/3]";
        for with in [
            "/-- It is blue. [RFC 9000: 10.3.2/14, 16; 8.1/3 to 5; RFC 9001: 5.4/2] -/\ndef lid (n : Nat) : List Nat :=\n  let a := n\n  [a/2, n/3]",
            "/-- It is blue.\n[10.3.2/14 and 16] -/\ndef lid (n : Nat) : List Nat :=\n  -- [boxes-of-a-lid/item-4, item-5 to item-9]\n  let a := n\n  [a/2, n/3]",
            "/-- It is blue. -/\ndef lid (n : Nat) : List Nat :=\n  let a := n -- [a-lid/prose-3/2 and 4, prose-7]\n  [a/2, n/3]",
        ] {
            assert_eq!(without_lists(with), plain, "{with}");
        }
        assert_eq!(without_lists("/-- [C23: 6.5.7p9/2,\n  3] -/\ndef a := 1"), "def a := 1");
        assert_eq!(
            without_lists("/-- [FIPS 205: Algorithm 8/1 to 5; Part 1, 3.2.3.1/2] -/\ndef a := 1"),
            "def a := 1"
        );
        for own in ["[RFC 5652: erratum 7863]", "[RFC 2631: 2.1.2/11; erratum 5897]"] {
            assert_eq!(without_lists(&format!("  -- {own}\n  let a := n")), "  let a := n", "{own}");
        }
        // Anything else is part of what was read.
        for same in [
            plain,
            "/-- It has one [RFC 5652: erratum of it]. -/\ndef a := 1",
            "/-- See [RFC9110] and [a/b]. -/\ndef a := 1",
            "/-- From [4.2] on. -/\ndef a := 1",
            "def a := [n/2]",
            "/-- One of [x/3 bytes]. -/\ndef a := 1",
            "/-- The pixel \"at\" p[1/2], of color [1, 2/7, 2/7], and half of it is [1/2]. -/\ndef a := 1",
            "/-- The pixel at p[4.2/3]. -/\ndef a := 1",
        ] {
            assert_eq!(without_lists(same), same);
        }
    }
}
