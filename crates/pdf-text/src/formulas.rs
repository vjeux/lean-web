//! Formulas in the lines of a page: accents, roots, fractions, brackets and sums, each written as one glyph on the base of its line.

use crate::content::{Glyph, Rule, Slant};
use crate::lines::{Scripts, is_blank, is_tall, line, middle, rows};

/// Roots whose sign is drawn, as in FIPS 186-4: a short stroke up, one down, and a long one up to the line over what is in the root. The
/// other strokes are given back.
pub fn with_roots(mut glyphs: Vec<Glyph>, rules: &[Rule], slants: &[Slant]) -> (Vec<Glyph>, Vec<Slant>) {
    // What is in the root has its line over it, which the fractions find.
    let is_near = |a: (f64, f64), b: (f64, f64)| (a.0 - b.0).abs() < 1.2 && (a.1 - b.1).abs() < 1.2;
    let mut left = slants.to_vec();
    for up in slants.iter().filter(|up| up.high.0 > up.low.0 && up.low.1 - up.high.1 > 5.0) {
        let down = slants.iter().find(|down| down.high.0 < down.low.0 && is_near(down.low, up.low));
        let Some(down) = down else { continue };
        let is_start = |start: &&Slant| start.low.0 < start.high.0 && is_near(start.high, down.high);
        let Some(start) = slants.iter().find(is_start) else { continue };
        let is_line = |rule: &&Rule| rule.is_across() && is_near((rule.left, rule.top), up.high);
        let Some(line) = rules.iter().find(is_line) else { continue };
        // The base is that of what is in the root.
        let is_inside = |glyph: &&Glyph| {
            !is_blank(glyph)
                && middle(glyph) > line.left
                && middle(glyph) < line.right + 0.1 * glyph.size
                && glyph.base > line.top
                && glyph.base < up.low.1 + 0.1 * glyph.size
        };
        let Some(letter) = glyphs.iter().filter(is_inside).max_by(|a, b| a.size.total_cmp(&b.size)) else {
            continue;
        };
        let (text, left_end) = ("√".to_string(), start.low.0.min(down.high.0));
        glyphs.push(Glyph { text, left: left_end, right: line.left, ..letter.clone() });
        left.retain(|own| ![up, down, start].contains(&own));
    }
    (glyphs, left)
}

/// The small number over the start of a root says which root it is. It goes in front of the sign: `^3√2`.
pub fn with_indexes(mut glyphs: Vec<Glyph>) -> Vec<Glyph> {
    let roots: Vec<Glyph> = glyphs.iter().filter(|glyph| glyph.text == "√").cloned().collect();
    for root in roots {
        let is_index = |glyph: &Glyph| {
            glyph.size < 0.85 * root.size
                && !is_blank(glyph)
                && middle(glyph) < middle(&root)
                && glyph.right > root.left
                && glyph.base < root.base - 0.1 * root.size
                && glyph.base > root.base - root.size
        };
        let (index, others): (Vec<Glyph>, Vec<Glyph>) =
            std::mem::take(&mut glyphs).into_iter().partition(is_index);
        glyphs = others;
        let number: String = index.iter().map(|glyph| glyph.text.as_str()).collect();
        for glyph in glyphs
            .iter_mut()
            .filter(|glyph| glyph.text == "√" && glyph.left == root.left && glyph.base == root.base)
        {
            glyph.text = if number.is_empty() { "√".to_string() } else { format!("^{number}√") };
        }
    }
    glyphs
}

/// Accents, and the stroke of `≠`, are glyphs of their own over another one. They go behind it, as Unicode has them.
pub fn with_accents(glyphs: Vec<Glyph>) -> Vec<Glyph> {
    let is_accent = |glyph: &Glyph| glyph.text.chars().count() == 1 && accent(&glyph.text).is_some();
    let (accents, mut others): (Vec<Glyph>, Vec<Glyph>) =
        with_tildes(glyphs).into_iter().partition(is_accent);
    for own in accents {
        let mark = accent(&own.text).unwrap_or_default();
        // One without a width stands to the left of its place; the stroke of TeX's fonts to the right.
        let place = match own.right - own.left < 0.05 * own.size {
            true if mark == '\u{338}' => own.left + 0.38 * own.size,
            true => own.left - 0.36 * own.size,
            false => middle(&own),
        };
        let is_under = |glyph: &&mut Glyph| {
            !is_blank(glyph)
                && glyph.left - 0.3 * own.size < place
                && glyph.right + 0.3 * own.size > place
                && (glyph.base - own.base).abs() < 0.9 * own.size
        };
        let far = |glyph: &Glyph| (middle(glyph) - place).abs() + (glyph.base - own.base).abs() / 2.0;
        match others.iter_mut().filter(is_under).min_by(|a, b| far(a).total_cmp(&far(b))) {
            Some(glyph) => {
                glyph.text.push(mark);
                glyph.text = composed(&glyph.text);
            }
            None => others.push(own),
        }
    }
    others
}

/// WTLS writes `ỹ` as a letter with `~` above it, as high as the letter is. Anywhere else `~` is one.
fn with_tildes(mut glyphs: Vec<Glyph>) -> Vec<Glyph> {
    let tildes: Vec<usize> = (0..glyphs.len()).filter(|i| glyphs[*i].text == "~").collect();
    let mut gone = Vec::new();
    for i in tildes {
        let tilde = glyphs[i].clone();
        let is_under = |other: &Glyph| {
            let below = (other.base - tilde.base) / tilde.size;
            other.text.chars().count() == 1
                && other.text.starts_with(char::is_alphabetic)
                && (middle(other) - middle(&tilde)).abs() < 0.2 * tilde.size
                && below > 0.25
                && below < 0.6
        };
        if let Some(letter) = glyphs.iter_mut().find(|other| is_under(other)) {
            letter.text.push('\u{303}');
            letter.text = composed(&letter.text);
            gone.push(i);
        }
    }
    let mut i = 0;
    glyphs.retain(|_| {
        i += 1;
        !gone.contains(&(i - 1))
    });
    glyphs
}

/// The mark that an accent is when it stands over a letter.
fn accent(text: &str) -> Option<char> {
    Some(match text.chars().next()? {
        'ˆ' | '\u{302}' => '\u{302}',
        '˜' | '\u{303}' => '\u{303}',
        '¯' | 'ˉ' | '\u{304}' | '\u{305}' => '\u{304}',
        '´' | '\u{301}' => '\u{301}',
        '\u{300}' => '\u{300}',
        '¨' | '\u{308}' => '\u{308}',
        '˚' | '\u{30A}' => '\u{30A}',
        'ˇ' | '\u{30C}' => '\u{30C}',
        '\u{337}' | '\u{338}' => '\u{338}',
        _ => return None,
    })
}

/// One character for what Unicode has one for, among those of the pinned texts.
fn composed(text: &str) -> String {
    const ALL: [(&str, &str); 21] = [
        ("=\u{338}", "≠"),
        ("∈\u{338}", "∉"),
        ("≡\u{338}", "≢"),
        ("a\u{301}", "á"),
        ("e\u{301}", "é"),
        ("e\u{300}", "è"),
        ("i\u{301}", "í"),
        ("ı\u{301}", "í"),
        ("o\u{301}", "ó"),
        ("u\u{301}", "ú"),
        ("a\u{308}", "ä"),
        ("e\u{308}", "ë"),
        ("ı\u{308}", "ï"),
        ("o\u{308}", "ö"),
        ("u\u{308}", "ü"),
        ("O\u{308}", "Ö"),
        ("U\u{308}", "Ü"),
        ("c\u{30C}", "č"),
        ("s\u{30C}", "š"),
        ("n\u{303}", "ñ"),
        ("l\u{338}", "ł"),
    ];
    ALL.iter().find(|(of, _)| *of == text).map_or(text.to_string(), |(_, one)| one.to_string())
}

/// A slanted stroke between two glyphs is a slash.
pub fn with_slashes(mut glyphs: Vec<Glyph>, slants: &[Slant]) -> (Vec<Glyph>, Vec<Slant>) {
    let mut left = Vec::new();
    for own in slants {
        if !own.is_like_slash() {
            left.push(*own);
            continue;
        }
        let slant = Rule { left: own.low.0, top: own.high.1, right: own.high.0, bottom: own.low.1 };
        let is_beside = |glyph: &&Glyph, gap: f64| {
            !is_blank(glyph)
                && gap > -0.4 * glyph.size
                && gap < 0.6 * glyph.size
                && glyph.base < slant.bottom + 0.1 * glyph.size
                && glyph.base > slant.top + 0.4 * glyph.size
        };
        let before = glyphs.iter().find(|glyph| is_beside(glyph, slant.left - glyph.right));
        let after = glyphs.iter().find(|glyph| is_beside(glyph, glyph.left - slant.right));
        let Some((before, after)) = before.zip(after) else {
            left.push(*own);
            continue;
        };
        let letter = if is_tall(before) { after } else { before };
        let (from, to) = (slant.left.max(before.right), slant.right.max(before.right));
        let slash = Glyph { text: "/".to_string(), left: from, right: to, ..letter.clone() };
        glyphs.push(slash);
    }
    (glyphs, left)
}

/// Whether a glyph is the sign of a root, and the line begins at its top.
fn is_root_of(glyph: &Glyph, line: &Rule) -> bool {
    glyph.text.ends_with('√')
        && (line.left - glyph.right).abs() < 0.3 * glyph.size
        && line.top < glyph.base - 0.4 * glyph.size
        && line.top > glyph.base - 2.0 * glyph.size
}

/// The line over what is in a root, as one glyph: `√(k − 1)`. With one sign it has no brackets.
fn root(glyphs: &mut Vec<Glyph>, line: &Rule) -> bool {
    let Some(at) = glyphs.iter().position(|glyph| is_root_of(glyph, line)) else { return false };
    let sign = glyphs.remove(at);
    let is_inside = |glyph: &Glyph| {
        middle(glyph) > line.left - 0.05 * sign.size
            && middle(glyph) < line.right + 0.1 * sign.size
            && glyph.base > line.top
            && glyph.base < sign.base + 0.8 * sign.size
    };
    let (inside, outside): (Vec<Glyph>, Vec<Glyph>) = std::mem::take(glyphs).into_iter().partition(is_inside);
    *glyphs = outside;
    let own = rows(inside);
    // Its first line is that of the root.
    let base = own.iter().max_by(|a, b| a.size.total_cmp(&b.size)).map_or(sign.base, |row| row.base);
    let text = own.into_iter().map(|row| self::line(row).text()).collect::<Vec<_>>().join(" ");
    let text = if text.chars().count() == 1 { text } else { format!("({text})") };
    glyphs.push(Glyph { text: format!("{}{text}", sign.text), right: line.right, base, ..sign });
    true
}

/// A thin box has an edge above and one below.
fn is_same(a: &Rule, b: &Rule) -> bool {
    (a.left - b.left).abs() < 0.8 && (a.right - b.right).abs() < 0.8 && (a.top - b.top).abs() < 1.2
}

/// Whether a line meets another one, as those of a table or a box do.
fn touches(line: &Rule, rules: &[Rule]) -> bool {
    let is_joined = |other: &Rule| {
        !is_same(line, other)
            && other.left < line.right + 0.8
            && other.right > line.left - 0.8
            && other.top < line.bottom + 0.8
            && other.bottom > line.top - 0.8
    };
    rules.iter().any(is_joined)
}

/// Whether the bracket that a text begins with is closed at its end.
fn is_in_brackets(text: &str) -> bool {
    let mut depth = 0;
    let end = text.char_indices().find(|(_, c)| {
        depth += i32::from(*c == '(') - i32::from(*c == ')');
        depth == 0
    });
    text.starts_with('(') && end.is_some_and(|(i, _)| i + 1 == text.len())
}

/// Whether a short line is of something else than a letter: of a table or a box, a drawing, or a root.
fn is_not_a_mark(
    line: &Rule,
    glyphs: &[Glyph],
    rules: &[Rule],
    slants: &[Slant],
    drawings: &[[f64; 4]],
) -> bool {
    // Letters that a file draws are a figure's, and their strokes are around them.
    let is_in = |&[left, right, top, bottom]: &[f64; 4]| {
        line.left > left - 1.0 && line.right < right + 1.0 && line.top > top - 1.0 && line.top < bottom + 1.0
    };
    let is_near = |slant: &Slant| {
        let is_at =
            |(x, y): (f64, f64)| x > line.left - 3.0 && x < line.right + 3.0 && (y - line.top).abs() < 12.0;
        is_at(slant.low) || is_at(slant.high)
    };
    let is_in_drawing = drawings.iter().any(is_in) || slants.iter().any(is_near);
    touches(line, rules)
        || is_drawn_on(line, slants)
        || is_in_drawing
        || is_of_table(line, rules)
        || glyphs.iter().any(|glyph| is_root_of(glyph, line))
}

/// Whether a line is one of a row that goes on at both its ends, as the lines of a table do where its cells have a little room between
/// them, in X.690.
fn is_of_table(line: &Rule, rules: &[Rule]) -> bool {
    let is_next = |at: f64, is_left: bool| {
        let is_it = |other: &Rule| {
            let end = if is_left { other.right } else { other.left };
            other.is_across()
                && (other.top - line.top).abs() < 0.3
                && (end - at).abs() < 3.0
                && !is_same(line, other)
        };
        rules.iter().any(is_it)
    };
    is_next(line.left, true) && is_next(line.right, false)
}

/// Whether something of a drawing begins or ends where a line does.
fn is_drawn_on(line: &Rule, slants: &[Slant]) -> bool {
    let is_near = |a: (f64, f64), b: (f64, f64)| (a.0 - b.0).abs() < 0.8 && (a.1 - b.1).abs() < 0.8;
    let ends = [(line.left, line.top), (line.right, line.top)];
    let is_at = |slant: &Slant| ends.iter().any(|end| is_near(slant.low, *end) || is_near(slant.high, *end));
    slants.iter().any(is_at)
}

/// From where to where some glyphs go.
fn ends<'a>(glyphs: impl Iterator<Item = &'a Glyph>) -> (f64, f64) {
    let ends = |(left, right): (f64, f64), glyph: &Glyph| (left.min(glyph.left), right.max(glyph.right));
    glyphs.fold((f64::MAX, f64::MIN), ends)
}

/// Letters under a line that is as wide as they are, and that neither touches another line nor has something standing on it: `x̄`, and
/// `e̅k̅` in FIPS 203 for a key that is not checked yet. What is small there, a script, has no mark of its own. And a letter on a line
/// that is as wide as it is: in SP 800-186 `P̲` is `P` in its compressed form. More letters on a line are words that are stressed or a
/// link, and a line over one letter of a word is a part of a drawing.
pub fn with_marks(
    mut glyphs: Vec<Glyph>,
    rules: &[Rule],
    slants: &[Slant],
    drawings: &[[f64; 4]],
) -> (Vec<Glyph>, Vec<Rule>) {
    let mut done: Vec<Rule> = Vec::new();
    for line in rules.iter().filter(|rule| rule.is_across() && rule.right - rule.left < 100.0) {
        let is_known = done.iter().any(|other| is_same(line, other));
        if is_known || is_not_a_mark(line, &glyphs, rules, slants, drawings) {
            continue;
        }
        let is_across = |glyph: &Glyph| {
            !is_blank(glyph) && middle(glyph) > line.left - 0.5 && middle(glyph) < line.right + 0.5
        };
        let is_as_wide = |(left, right): (f64, f64), size: f64| {
            (left - line.left).abs() < 0.2 * size && (right - line.right).abs() < 0.2 * size
        };
        let is_on = |glyph: &Glyph| {
            let above = (line.top - glyph.base) / glyph.size;
            is_across(glyph) && above > -0.1 && above < 0.28
        };
        let on: Vec<usize> = (0..glyphs.len()).filter(|i| is_on(&glyphs[*i])).collect();
        // An underline of words, stressed or a link, goes on beside where a script breaks it: `KECCAK-p[b, n_r]` in FIPS 202.
        let is_of_words = |size: f64| {
            let is_next = |other: &Rule| {
                let gap = (other.left - line.right).max(line.left - other.right);
                let is_on_it = |glyph: &&Glyph| {
                    let above = (other.top - glyph.base) / glyph.size;
                    let is_across = middle(glyph) > other.left && middle(glyph) < other.right;
                    !is_blank(glyph) && is_across && above > -0.1 && above < 0.28
                };
                let is_beside = (other.top - line.top).abs() < 0.5 && gap > -0.5 && gap < 0.5 * size;
                other.is_across() && is_beside && glyphs.iter().filter(is_on_it).count() > 1
            };
            rules.iter().any(is_next)
        };
        // The stroke of a fraction is above the base of its line, a line under a letter below it.
        let is_part = |is_above: bool| part(&glyphs, line, is_above).is_some();
        let is_fraction = line_beside(&glyphs, line).is_some() && is_part(true) && is_part(false);
        if let [i] = on[..] {
            let Glyph { left, right, size, .. } = glyphs[i];
            let is_letter = glyphs[i].text.chars().all(char::is_alphabetic);
            let is_mark = is_letter && is_as_wide((left, right), size);
            if is_mark && !is_of_words(size) && !is_fraction {
                glyphs[i].text.push('\u{332}');
                done.push(*line);
            }
        }
        let is_under = |glyph: &Glyph| {
            let below = (glyph.base - line.top) / glyph.size;
            is_across(glyph) && below > 0.45 && below < 1.05
        };
        let size = glyphs.iter().filter(|glyph| is_under(glyph)).map(|glyph| glyph.size).fold(0.0, f64::max);
        let is_letter = |glyph: &Glyph| is_under(glyph) && glyph.size > 0.85 * size;
        let own: Vec<usize> = (0..glyphs.len()).filter(|i| is_letter(&glyphs[*i])).collect();
        let is_text = own.iter().any(|i| glyphs[*i].text.starts_with(char::is_alphanumeric));
        // A script of the letters is under the line too: `Q̄_{2,U}` in SEC 1.
        let is_script = |glyph: &Glyph| {
            let below = (glyph.base - line.top) / size;
            is_across(glyph) && glyph.size < 0.85 * size && below > 0.45 && below < 1.3
        };
        let all = ends(glyphs.iter().filter(|glyph| is_under(glyph) || is_script(glyph)));
        if !on.is_empty() || !is_text || !is_as_wide(all, size) || is_fraction {
            continue;
        }
        let (left, right) = ends(own.iter().map(|i| &glyphs[*i]));
        let base = glyphs[own[0]].base;
        let is_of_word = |glyph: &Glyph| {
            let gap = (left - glyph.right).max(glyph.left - right);
            glyph.text.starts_with(char::is_alphanumeric)
                && (glyph.base - base).abs() < 0.05 * size
                && (glyph.size - size).abs() < 0.1 * size
                && gap > -0.1 * size
                && gap < 0.12 * size
        };
        if glyphs.iter().any(is_of_word) {
            continue;
        }
        let signs = own.iter().map(|i| glyphs[*i].text.chars().count()).sum::<usize>();
        let mark = if signs == 1 { '\u{304}' } else { '\u{305}' };
        for i in own {
            glyphs[i].text = glyphs[i].text.chars().flat_map(|c| [c, mark]).collect();
        }
        done.push(*line);
    }
    (glyphs, done)
}

/// A piece of a bracket that is made of several.
fn is_piece(glyph: &Glyph) -> bool {
    const PIECES: &str = "⎛⎜⎝⎞⎟⎠⎡⎢⎣⎤⎥⎦⎧⎨⎩⎪⎫⎬⎭";
    glyph.text.chars().count() == 1 && PIECES.contains(&glyph.text)
}

/// The brackets that a file makes of pieces one below the other, `⎡`, `⎢` and `⎣`. In a matrix each row has a piece of its own, and
/// they stay, as those of a brace before several cases do. Around a single row they are one bracket on its base; one piece alone is `⌈`
/// or `⌊`.
fn with_brackets(glyphs: Vec<Glyph>) -> Vec<Glyph> {
    const FIRST: &str = "⎛⎞⎡⎤⎧⎫";
    const LAST: &str = "⎝⎠⎣⎦⎩⎭";
    let (mut pieces, mut glyphs): (Vec<Glyph>, Vec<Glyph>) = glyphs.into_iter().partition(is_piece);
    // What makes a brace longer is a brace for the file.
    let is_longer = |glyph: &Glyph| {
        let is_at = |piece: &Glyph| {
            "⎧⎨⎩".contains(&piece.text)
                && (piece.left - glyph.left).abs() < 0.1 * piece.size
                && (piece.base - glyph.base).abs() < 2.0 * piece.size
        };
        glyph.text == "{" && pieces.iter().any(is_at)
    };
    glyphs.retain(|glyph| !is_longer(glyph));
    pieces.sort_by(|a, b| a.base.total_cmp(&b.base));
    let mut columns: Vec<Vec<Glyph>> = Vec::new();
    for piece in pieces {
        let is_next = |column: &&mut Vec<Glyph>| {
            let end = &column[column.len() - 1];
            (end.left - piece.left).abs() < 0.1 * piece.size
                && piece.base - end.base < 2.0 * piece.size
                && !LAST.contains(&end.text)
                && !FIRST.contains(&piece.text)
        };
        match columns.iter_mut().find(is_next) {
            Some(column) => column.push(piece),
            None => columns.push(vec![piece]),
        }
    }
    for column in columns {
        let (first, last) = (&column[0], &column[column.len() - 1]);
        let (top, bottom) = (first.base - first.size, last.base + 0.3 * last.size);
        let is_left = "⎛⎜⎝⎡⎢⎣".contains(&first.text);
        let beside = |most: f64| -> Vec<&Glyph> {
            let is_beside = |glyph: &&Glyph| {
                let gap = if is_left { glyph.left - first.right } else { first.left - glyph.right };
                let is_in = glyph.base > top && glyph.base < bottom;
                !is_blank(glyph) && is_in && gap > -0.2 * glyph.size && gap < most * first.size
            };
            glyphs.iter().filter(is_beside).collect()
        };
        let largest = |own: &[&Glyph]| own.iter().map(|glyph| glyph.size).fold(0.0, f64::max);
        let mut own = beside(0.8);
        // A script can stand between a bracket and the row.
        if largest(&own) < 0.85 * first.size {
            own = beside(3.0);
        }
        let size = largest(&own);
        let rows: Vec<f64> =
            own.iter().filter(|glyph| glyph.size > 0.85 * size).map(|glyph| glyph.base).collect();
        let is_one = !rows.is_empty() && rows.iter().all(|base| (base - rows[0]).abs() < 0.3 * size);
        let sign = match (first.text.as_str(), last.text.as_str()) {
            ("⎛", "⎝") => "(",
            ("⎞", "⎠") => ")",
            ("⎡", "⎣") => "[",
            ("⎤", "⎦") => "]",
            ("⎡", "⎡" | "⎢") => "⌈",
            ("⎤", "⎤" | "⎥") => "⌉",
            ("⎣" | "⎢", "⎣") => "⌊",
            ("⎦" | "⎥", "⎦") => "⌋",
            _ => "",
        };
        match (sign.is_empty() || !is_one, column.len()) {
            (true, _) => glyphs.extend(column),
            (false, 1) => glyphs.push(Glyph { text: sign.to_string(), ..first.clone() }),
            (false, _) => {
                let base = rows[0];
                glyphs.push(Glyph { text: sign.to_string(), base, size, ..first.clone() });
            }
        }
    }
    glyphs
}

/// Write each fraction and each root as one glyph, the shortest first, since one can be in another. The stroke of a fraction is a third of
/// the size above the base of the line that it is in, and what is beside it says so: under a line of prose nothing is.
pub fn with_fractions(mut glyphs: Vec<Glyph>, rules: &[Rule]) -> (Vec<Glyph>, Vec<Rule>) {
    let mut strokes: Vec<&Rule> =
        rules.iter().filter(|rule| rule.is_across() && rule.right - rule.left < 400.0).collect();
    strokes.sort_by(|a, b| (a.right - a.left).total_cmp(&(b.right - b.left)));
    let (mut done, mut used): (Vec<&Rule>, Vec<Rule>) = (Vec::new(), Vec::new());
    for stroke in strokes {
        // A thin box is one stroke.
        if done.iter().any(|other| is_same(stroke, other)) || touches(stroke, rules) {
            continue;
        }
        done.push(stroke);
        if root(&mut glyphs, stroke) {
            used.push(*stroke);
            continue;
        }
        let Some((base, size)) = line_beside(&glyphs, stroke) else { continue };
        let (above, below) = (part(&glyphs, stroke, true), part(&glyphs, stroke, false));
        let (Some(above), Some(below)) = (above, below) else { continue };
        used.push(*stroke);
        let first = glyphs[above[0]].clone();
        let of = |own: &[usize]| {
            let own: Vec<Glyph> = own.iter().map(|i| glyphs[*i].clone()).collect();
            let lines: Vec<String> =
                rows(with_brackets(own)).into_iter().map(|row| line(row).text()).collect();
            let text = lines.join(" ");
            let is_simple = !text.contains([' ', '+', '-', '−', '/', '⋅', '·', '*', '∥']);
            if is_simple || is_in_brackets(&text) { text } else { format!("({text})") }
        };
        let text = format!("{}/{}", of(&above), of(&below));
        let others = |i: &usize| !above.contains(i) && !below.contains(i);
        let mut left: Vec<Glyph> = (0..glyphs.len()).filter(others).map(|i| glyphs[i].clone()).collect();
        left.push(Glyph { text, left: stroke.left, right: stroke.right, base, size, ..first });
        glyphs = left;
    }
    (with_brackets(glyphs), used)
}

/// The base and the size of the line that the stroke of a fraction is in, by the nearest letter beside it.
fn line_beside(glyphs: &[Glyph], stroke: &Rule) -> Option<(f64, f64)> {
    let gap = |glyph: &Glyph| (stroke.left - glyph.right).max(glyph.left - stroke.right);
    let is_near =
        |glyph: &Glyph| !is_blank(glyph) && gap(glyph) > -0.1 * glyph.size && gap(glyph) < 0.8 * glyph.size;
    let is_line = |(base, size): &(f64, f64)| {
        let below = (base - stroke.top) / size;
        below > 0.12 && below < 0.42
    };
    let order = |a: &&Glyph, b: &&Glyph| is_tall(a).cmp(&is_tall(b)).then(gap(a).total_cmp(&gap(b)));
    let letters = glyphs.iter().filter(|glyph| is_near(glyph) && !is_sum(glyph));
    let letter = letters.filter(|glyph| is_line(&(glyph.base, glyph.size))).min_by(order);
    letter.map(|glyph| (glyph.base, glyph.size)).or_else(|| {
        let sums = glyphs.iter().filter(|glyph| is_near(glyph) && is_sum(glyph));
        sums.filter_map(|sum| line_of(glyphs, sum)).find(is_line)
    })
}

/// Which glyphs stand on the stroke of a fraction, or hang below it: those of the row next to it, with their scripts. What goes on beside
/// the stroke is of another line.
fn part(glyphs: &[Glyph], stroke: &Rule, is_above: bool) -> Option<Vec<usize>> {
    let far = |i: &usize| if is_above { stroke.top - glyphs[*i].base } else { glyphs[*i].base - stroke.top };
    let is_across = |glyph: &Glyph| {
        middle(glyph) > stroke.left - 0.1 * glyph.size && middle(glyph) < stroke.right + 0.1 * glyph.size
    };
    let is_in_row = |a: &Glyph, b: &Glyph| {
        (a.base - b.base).abs() < 0.05 * a.size && (a.size - b.size).abs() < 0.15 * a.size
    };
    let goes_on = |own: &Glyph| {
        let is_next = |other: &Glyph| {
            let gap = (own.left - other.right).max(other.left - own.right);
            !is_blank(other)
                && !is_across(other)
                && !is_piece(other)
                && is_in_row(own, other)
                && gap < 0.4 * own.size
        };
        glyphs.iter().any(is_next)
    };
    let is_side = |i: &usize| far(i) > if is_above { -0.1 } else { 0.1 } * glyphs[*i].size;
    let across: Vec<usize> = (0..glyphs.len()).filter(|i| is_across(&glyphs[*i]) && is_side(i)).collect();
    let open: Vec<&Glyph> =
        across.iter().map(|i| &glyphs[*i]).filter(|glyph| !is_blank(glyph) && goes_on(glyph)).collect();
    let is_own = |i: &usize| !open.iter().any(|other| is_in_row(other, &glyphs[*i]));
    let own: Vec<usize> = across.into_iter().filter(is_own).collect();
    let next = |most: f64| -> Vec<usize> {
        own.iter().copied().filter(|i| !is_blank(&glyphs[*i]) && far(i) < most * glyphs[*i].size).collect()
    };
    let largest = |own: &[usize]| own.iter().map(|i| glyphs[*i].size).fold(0.0, f64::max);
    let mut near = next(if is_above { 1.0 } else { 1.3 });
    // A high script can be all that is next to it: `1/2^{(a+b)/c}`. It has its base beside its letter, and what ends above the letters is a
    // row of its own. The pieces of a bracket go on further down.
    let more = next(2.1);
    let letters = more.iter().filter(|i| glyphs[**i].size > 0.85 * largest(&more));
    let top = letters.map(|i| far(i) - 0.75 * glyphs[*i].size).fold(f64::INFINITY, f64::min);
    let is_beside = near.iter().all(|i| far(i) > top || is_piece(&glyphs[*i]));
    if !is_above && largest(&more) > 1.3 * largest(&near) && is_beside {
        near = more;
    }
    let most = largest(&near);
    let base = near.iter().filter(|i| glyphs[**i].size > 0.85 * most).map(far).reduce(f64::min)?;
    let is_with_sum = near.iter().any(|i| is_sum(&glyphs[*i]));
    let scripts = match (is_with_sum, is_above) {
        (true, _) => 1.6,
        (_, true) => 0.95,
        _ => 0.45,
    };
    Some(own.into_iter().filter(|i| far(i) < base + scripts * most).collect())
}

/// Whether a glyph is a fraction that was written as one.
pub fn is_fraction(glyph: &Glyph) -> bool {
    glyph.text.chars().count() > 2 && glyph.text.contains('/')
}

/// Whether a glyph begins with the sign of a sum, a product or a union. Its limits can be there already.
pub fn is_sum(glyph: &Glyph) -> bool {
    glyph.text.starts_with(['∑', '∏', '⋃', '⋂', '⨁'])
}

/// The base and the size of the line that a sum is in: those of the nearest letter. One of TeX's hangs down from its own base, where only its
/// limits can be.
fn line_of(glyphs: &[Glyph], sum: &Glyph) -> Option<(f64, f64)> {
    let size = sum.size;
    let gap = |glyph: &Glyph| (sum.left - glyph.right).max(glyph.left - sum.right);
    let is_letter = |glyph: &&Glyph| {
        !is_blank(glyph)
            && !is_sum(glyph)
            && !is_tall(glyph)
            && glyph.size > 0.6 * size
            && glyph.size < 1.3 * size
            && (glyph.base - sum.base).abs() < 1.2 * size
            && gap(glyph) > -0.1 * size
            && gap(glyph) < 3.0 * size
    };
    let largest = glyphs.iter().filter(is_letter).map(|glyph| glyph.size).fold(0.0, f64::max);
    let is_of_another = |glyph: &Glyph| (glyph.base - sum.base).abs() > 0.3 * size;
    let order =
        |a: &&Glyph, b: &&Glyph| is_of_another(a).cmp(&is_of_another(b)).then(gap(a).total_cmp(&gap(b)));
    let letters = glyphs.iter().filter(is_letter).filter(|glyph| glyph.size > 0.85 * largest);
    letters.min_by(order).map(|letter| (letter.base, letter.size))
}

/// Write each sum, product and union with what stands under and over it as one glyph on the base of its line.
pub fn with_limits(mut glyphs: Vec<Glyph>) -> Vec<Glyph> {
    let sums: Vec<Glyph> = glyphs.iter().filter(|glyph| is_sum(glyph)).cloned().collect();
    for sum in sums {
        let Some((base, size)) = line_of(&glyphs, &sum) else { continue };
        let mut text = sum.text.clone();
        for is_above in [false, true] {
            let is_there = |glyph: &Glyph| {
                let far = (glyph.base - base).abs();
                glyph.size < 0.85 * size
                    && (glyph.base < base) == is_above
                    && far > 0.45 * size
                    && far < 2.4 * size
            };
            // The small glyphs next to each other that are over its middle.
            let small: Vec<Glyph> =
                glyphs.iter().filter(|glyph| is_there(glyph) && !is_blank(glyph)).cloned().collect();
            let run = rows(small).into_iter().flat_map(|row| {
                let mut glyphs = row.glyphs;
                glyphs.sort_by(|a, b| a.left.total_cmp(&b.left));
                let mut runs: Vec<Vec<Glyph>> = Vec::new();
                for glyph in glyphs {
                    let last = runs.last_mut().filter(|run| {
                        let right = run.iter().map(|glyph| glyph.right).fold(f64::MIN, f64::max);
                        glyph.left - right < 0.7 * glyph.size
                    });
                    match last {
                        Some(run) => run.push(glyph),
                        None => runs.push(vec![glyph]),
                    }
                }
                runs.into_iter().map(move |run| (run, row.base, row.size))
            });
            let is_over = |(run, ..): &(Vec<Glyph>, f64, f64)| {
                let left = run.iter().map(|glyph| glyph.left).fold(f64::MAX, f64::min);
                let right = run.iter().map(|glyph| glyph.right).fold(f64::MIN, f64::max);
                left < middle(&sum) && right > middle(&sum)
            };
            // The index of a letter in the line above is none.
            let is_script = |(run, own, _): &(Vec<Glyph>, f64, f64)| {
                let left = run.iter().map(|glyph| glyph.left).fold(f64::MAX, f64::min);
                let is_its = |glyph: &Glyph| {
                    !is_blank(glyph)
                        && glyph.size > 0.9 * size
                        && (glyph.base - base).abs() > 0.5 * size
                        && (glyph.right - left).abs() < 0.2 * size
                        && (own - glyph.base).abs() < 0.5 * size
                };
                // Nor is what is nearer to a sum in the next line.
                let is_of_other = |other: &Glyph| {
                    let right = run.iter().map(|glyph| glyph.right).fold(f64::MIN, f64::max);
                    is_sum(other)
                        && (other.base - sum.base).abs() > 0.5 * size
                        && other.left < right + size
                        && other.right > left - size
                        && (own - other.base).abs() < (own - sum.base).abs()
                };
                glyphs.iter().any(|glyph| is_its(glyph) || is_of_other(glyph))
            };
            let far = |(_, own, _): &(Vec<Glyph>, f64, f64)| (own - base).abs();
            let Some((run, own_base, own_size)) =
                run.filter(is_over).filter(|run| !is_script(run)).min_by(|a, b| far(a).total_cmp(&far(b)))
            else {
                continue;
            };
            glyphs.retain(|glyph| !run.iter().any(|own| own.left == glyph.left && own.base == glyph.base));
            text += &Scripts { glyphs: run, is_above, base: own_base, size: own_size, right: 0.0 }.text();
        }
        glyphs.retain(|glyph| !(is_sum(glyph) && glyph.left == sum.left && glyph.base == sum.base));
        glyphs.push(Glyph { text, base, size, ..sum });
    }
    glyphs
}

/// What is drawn among letters and is no part of a line: a slanted stroke as high as a letter, with an end at one, and a short line that is
/// right over letters and as wide as they are. Strokes that a figure has are near others that are longer than a letter, or form a box:
/// arrows, the edges of a tree, hatching.
pub fn left_over(
    glyphs: &[Glyph],
    rules: &[Rule],
    slants: &[Slant],
    used: &[Rule],
    drawings: &[[f64; 4]],
) -> Vec<Rule> {
    let is_near = |a: (f64, f64), place: &Rule, far: f64| {
        a.0 > place.left - far && a.0 < place.right + far && a.1 > place.top - far && a.1 < place.bottom + far
    };
    let is_at_letter = |(x, y): (f64, f64)| {
        let is_it = |glyph: &Glyph| {
            !is_blank(glyph)
                && x > glyph.left - 0.2 * glyph.size
                && x < glyph.right + 0.2 * glyph.size
                && y > glyph.base - glyph.size
                && y < glyph.base + 0.3 * glyph.size
        };
        glyphs.iter().any(is_it)
    };
    let mut found = Vec::new();
    for slant in slants {
        let (height, width) = (slant.low.1 - slant.high.1, (slant.high.0 - slant.low.0).abs());
        let place = Rule {
            left: slant.low.0.min(slant.high.0),
            right: slant.low.0.max(slant.high.0),
            top: slant.high.1,
            bottom: slant.low.1,
        };
        let is_letter_high = height > 3.0 && height < 20.0 && width < height;
        let is_in = |&[left, right, top, bottom]: &[f64; 4]| {
            place.left > left - 1.0
                && place.right < right + 1.0
                && place.top > top - 1.0
                && place.bottom < bottom + 1.0
        };
        // A stroke of a figure ends at a long one, as a tick does; two that meet at an end where a line ends are an arrow's head.
        let ends = [slant.low, slant.high];
        let is_long = |rule: &Rule| rule.right - rule.left > 20.0 || rule.bottom - rule.top > 20.0;
        let is_on = |rule: &Rule| is_long(rule) && ends.iter().any(|end| is_near(*end, rule, 1.5));
        let is_by_long_slant = |other: &Slant| {
            let place = Rule {
                left: other.low.0.min(other.high.0),
                right: other.low.0.max(other.high.0),
                top: other.high.1,
                bottom: other.low.1,
            };
            other.low.1 - other.high.1 > 20.0 && ends.iter().any(|end| is_near(*end, &place, 1.5))
        };
        let meets = |a: (f64, f64), b: (f64, f64)| (a.0 - b.0).abs() < 0.5 && (a.1 - b.1).abs() < 0.5;
        let is_head = |other: &&Slant| {
            *other != slant
                && [other.low, other.high].iter().any(|own| ends.iter().any(|end| meets(*own, *end)))
        };
        let is_at_line = rules.iter().any(|rule| ends.iter().any(|end| is_near(*end, rule, 1.5)));
        // A short line that ends inside of a head is that arrow's: OpenGL ES 2.0, figure 2.3.
        let has_head = slants.iter().filter(|other| other.is_of_a_head).any(|other| {
            let (low, high) = (other.low, other.high);
            let place =
                Rule { left: low.0.min(high.0), right: low.0.max(high.0), top: high.1, bottom: low.1 };
            ends.iter().any(|end| is_near(*end, &place, 0.0))
        });
        let is_arrow =
            slant.is_of_a_head || has_head || slants.iter().filter(is_head).count() == 1 && is_at_line;
        // A thick line is drawn as a thin box, two strokes beside each other: in X.501 the dashes of a curve.
        let is_edge = slants.iter().any(|other| {
            // The other edge is the same stroke moved by less than a point and a half.
            let moved = |a: (f64, f64), b: (f64, f64)| (a.0 - b.0, a.1 - b.1);
            let (low, high) = (moved(other.low, slant.low), moved(other.high, slant.high));
            let is_same_way = (low.0 - high.0).abs() < 0.3 && (low.1 - high.1).abs() < 0.3;
            other != slant && is_same_way && low.0.hypot(low.1) < 1.5
        });
        let is_figure = drawings.iter().any(is_in)
            || rules.iter().any(is_on)
            || slants.iter().any(is_by_long_slant)
            || is_arrow
            || is_edge;
        if is_letter_high && !is_figure && (is_at_letter(slant.low) || is_at_letter(slant.high)) {
            found.push(place);
        }
    }
    for line in rules.iter().filter(|rule| rule.is_across() && rule.right - rule.left < 100.0) {
        let is_known = used.iter().chain(&found).any(|other| is_same(line, other));
        if is_known || is_not_a_mark(line, glyphs, rules, slants, drawings) {
            continue;
        }
        let is_under = |glyph: &&Glyph| {
            let below = (glyph.base - line.top) / glyph.size;
            let is_across = middle(glyph) > line.left && middle(glyph) < line.right;
            !is_blank(glyph) && is_across && below > 0.45 && below < 1.05
        };
        let under: Vec<&Glyph> = glyphs.iter().filter(is_under).collect();
        let size = under.iter().map(|glyph| glyph.size).fold(0.0, f64::max);
        // With the scripts of what is under it.
        let is_script = |glyph: &&Glyph| {
            let below = (glyph.base - line.top) / size;
            let is_across = middle(glyph) > line.left && middle(glyph) < line.right;
            !is_blank(glyph) && is_across && glyph.size < 0.85 * size && below > 0.45 && below < 1.3
        };
        let under: Vec<&Glyph> = glyphs.iter().filter(|glyph| is_under(glyph) || is_script(glyph)).collect();
        let (left, right) = ends(under.iter().copied());
        let is_over = (left - line.left).abs() < 0.2 * size && (right - line.right).abs() < 0.2 * size;
        let is_marked = under.iter().any(|glyph| glyph.text.contains(['\u{304}', '\u{305}']));
        let is_on = |glyph: &Glyph| {
            let above = (line.top - glyph.base) / glyph.size;
            let is_across = middle(glyph) > line.left && middle(glyph) < line.right;
            !is_blank(glyph) && is_across && above > -0.1 && above < 0.6
        };
        if !under.is_empty() && is_over && !is_marked && !glyphs.iter().any(is_on) {
            found.push(*line);
        }
    }
    found
}
