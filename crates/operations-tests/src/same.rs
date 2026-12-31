//! When two answers are the same.
//!
//! **Colors of pixels** are the same when none of the four numbers is further away than `NEAR`, after the three colors are multiplied by the opacity: that's what a screen shows of them, and an engine keeps them so.
//! **Other numbers** are the same to four digits, for the engines calculate with numbers of 32 bits and write some of them with six digits. **Everything else** has to be the same text.

/// How far two bytes of a pixel can be from each other: every engine rounds them at several places.
const NEAR: f64 = 3.0;

/// How far two numbers can be from each other, as a part of the larger one, and of 1 below that.
const PART: f64 = 0.00011;

/// The four numbers of a pixel, as they are after the opacity.
fn pixel(word: &str) -> Option<[f64; 4]> {
    let all: Vec<f64> = word.split(',').map(|part| part.parse().ok()).collect::<Option<_>>()?;
    let [red, green, blue, opacity] = all.try_into().ok()?;
    Some([red * opacity / 255.0, green * opacity / 255.0, blue * opacity / 255.0, opacity])
}

/// A piece of a word: a number, or the text between two.
#[derive(Debug, PartialEq)]
enum Piece<'a> {
    Number(f64),
    Text(&'a str),
}

/// How many bytes at the start are a number, as programs write one: `-1`, `.5`, `6.12e-17`.
fn number(text: &str) -> usize {
    let bytes = text.as_bytes();
    let digits = |from: usize| bytes[from..].iter().take_while(|c| c.is_ascii_digit()).count();
    let mut end = usize::from(bytes.first() == Some(&b'-'));
    let whole = digits(end);
    end += whole;
    let mut fraction = 0;
    if bytes.get(end) == Some(&b'.') {
        fraction = digits(end + 1);
        end += if fraction > 0 { fraction + 1 } else { 0 };
    }
    if whole + fraction == 0 {
        return 0;
    }
    if bytes.get(end) == Some(&b'e') {
        let sign = usize::from(matches!(bytes.get(end + 1), Some(b'-' | b'+')));
        let power = digits(end + 1 + sign);
        end += if power > 0 { 1 + sign + power } else { 0 };
    }
    end
}

fn pieces(word: &str) -> Vec<Piece<'_>> {
    let mut out = Vec::new();
    let (mut from, mut at) = (0, 0);
    while at < word.len() {
        // A digit inside of a name, such as the 2 of `m21`, is text.
        let is_in_a_name =
            word[..at].chars().next_back().is_some_and(|c| c.is_ascii_alphanumeric() || c == '#');
        let length = if is_in_a_name { 0 } else { number(&word[at..]) };
        if let Some(value) = word[at..at + length].parse().ok().filter(|_| length > 0) {
            if from < at {
                out.push(Piece::Text(&word[from..at]));
            }
            out.push(Piece::Number(value));
            at += length;
            from = at;
        } else {
            at += word[at..].chars().next().map_or(1, char::len_utf8);
        }
    }
    if from < word.len() {
        out.push(Piece::Text(&word[from..]));
    }
    out
}

fn is_the_same_word(a: &str, b: &str) -> bool {
    if a == b {
        return true;
    }
    if let (Some(a), Some(b)) = (pixel(a), pixel(b)) {
        return a.iter().zip(&b).all(|(a, b)| (a - b).abs() <= NEAR);
    }
    let (a, b) = (pieces(a), pieces(b));
    a.len() == b.len()
        && a.iter().zip(&b).all(|two| match two {
            (Piece::Number(a), Piece::Number(b)) => (a - b).abs() <= PART * a.abs().max(b.abs()).max(1.0),
            (a, b) => a == b,
        })
}

/// Whether two answers are the same, word by word.
pub fn is_same(a: &str, b: &str) -> bool {
    let (a, b): (Vec<&str>, Vec<&str>) = (a.split(' ').collect(), b.split(' ').collect());
    a.len() == b.len() && a.iter().zip(&b).all(|(a, b)| is_the_same_word(a, b))
}

/// The first word of an answer that is another one, with its number, and what stands there in the other answer.
pub fn first_difference<'a>(a: &'a str, b: &'a str) -> Option<(usize, &'a str, &'a str)> {
    let (mut a, mut b) = (a.split(' '), b.split(' '));
    (0..)
        .map_while(|i| match (a.next(), b.next()) {
            (None, None) => None,
            (one, other) => Some((i, one.unwrap_or("nothing"), other.unwrap_or("nothing"))),
        })
        .find(|(_, one, other)| !is_the_same_word(one, other))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 023 FR14: bytes of a pixel can be three away from each other, by what is seen of them, and other numbers in the fifth digit; a text has to be the same.
    #[test]
    fn what_counts_as_the_same() {
        for (a, b) in [
            ("1,2,3,255 9", "4,0,3,252 9"),
            ("0,0,0,0", "255,255,255,3"),
            ("200,0,0,10", "150,0,0,10"),
            ("matrix(6.12323e-17, 1)", "matrix(0, 1)"),
            ("0.333333", "0.33333334"),
            ("1234567.9", "1.23457e+06"),
            ("2.54cm", "2.5400001cm"),
            ("a1 #1", "a1 #1"),
        ] {
            assert!(is_same(a, b) && is_same(b, a), "{a} and {b}");
        }
        for (a, b) in [
            ("1,2,3,255", "5,2,3,255"),
            ("0,0,0,0", "0,0,0,4"),
            ("1 2", "1"),
            ("1", "1.001"),
            ("1", "-1"),
            ("true", "false"),
            ("a1", "a2"),
            ("#000001", "#000002"),
            ("translate(1, 0)", "translate(1 0)"),
            ("", "0"),
        ] {
            assert!(!is_same(a, b) && !is_same(b, a), "{a} and {b}");
        }
        assert_eq!(first_difference("1 2 3", "1 2 4"), Some((2, "3", "4")));
        assert_eq!(first_difference("1 2", "1 2 4"), Some((2, "nothing", "4")));
        assert_eq!(first_difference("1", "1"), None);
    }
}
