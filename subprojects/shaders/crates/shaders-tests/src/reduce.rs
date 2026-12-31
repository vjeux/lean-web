//! Make a module smaller while something still holds of it, so that whoever reads a difference reads a few lines (spec 067 FR15).

use crate::programs::tokens;

/// Every way to make a module smaller by one step, the greatest steps first.
fn smaller(code: &str) -> Vec<String> {
    let lines: Vec<&str> = code.lines().collect();
    let without = |gone: &dyn Fn(usize) -> bool| {
        let kept: Vec<&str> = (0..lines.len()).filter(|i| !gone(*i)).map(|i| lines[i]).collect();
        kept.join("\n") + "\n"
    };
    let mut out = Vec::new();
    // A block goes with all in it, and then only what is around it.
    let indentation = |line: &str| line.len() - line.trim_start().len();
    let blocks = (0..lines.len()).filter(|i| lines[*i].ends_with('{')).filter_map(|from| {
        let own = indentation(lines[from]);
        (from + 1..lines.len()).find(|i| indentation(lines[*i]) == own).map(|to| (from, to))
    });
    let mut blocks: Vec<(usize, usize)> = blocks.collect();
    blocks.sort_by_key(|(from, to)| from.abs_diff(*to));
    for (from, to) in blocks.iter().rev() {
        out.push(without(&|i| (*from..=*to).contains(&i)));
        // The end of one can be the beginning of the next one: `} else {`.
        out.push(without(&|i| (*from..*to).contains(&i)));
        out.push(without(&|i| i == *from || i == *to));
    }
    let mut size = lines.len() / 2;
    while size > 0 {
        out.extend((0..lines.len()).step_by(size).map(|from| without(&|i| (from..from + size).contains(&i))));
        size /= 2;
    }
    out.extend(expressions(code));
    out
}

/// The module with one expression in parentheses replaced by one of its parts: an argument of a call, or a side of an operator.
fn expressions(code: &str) -> Vec<String> {
    let all = tokens(code);
    let mut out = Vec::new();
    for from in (0..all.len()).filter(|i| all[*i] == "(") {
        let Some(to) = end(&all, from) else { continue };
        // Where the name of a function stands before it, or its type with `<…>`.
        let mut first = from;
        if first > 0 && all[first - 1] == ">" {
            let mut depth = 0;
            while first > 0 {
                first -= 1;
                depth += i32::from(all[first] == ">") - i32::from(all[first] == "<");
                if depth == 0 {
                    break;
                }
            }
        }
        if first > 0 && all[first - 1].starts_with(|c: char| c.is_alphabetic()) {
            first -= 1;
        }
        let mut depth = 0;
        let mut parts = vec![Vec::new()];
        for token in &all[from + 1..to] {
            depth += i32::from(matches!(*token, "(" | "[")) - i32::from(matches!(*token, ")" | "]"));
            if depth == 0 && (*token == "," || token.trim().is_empty()) {
                parts.push(Vec::new());
            } else if let Some(part) = parts.last_mut() {
                part.push(*token);
            }
        }
        // What stands between two operands is none.
        let is_operand = |part: &Vec<&str>| part.iter().any(|token| token.contains(char::is_alphanumeric));
        let parts = parts.into_iter().filter(is_operand);
        for part in parts {
            out.push([&all[..first], &part[..], &all[to + 1..]].concat().concat());
        }
    }
    out
}

/// The place of the parenthesis that ends one.
fn end(all: &[&str], from: usize) -> Option<usize> {
    let mut depth = 0;
    (from..all.len()).find(|i| {
        depth += i32::from(all[*i] == "(") - i32::from(all[*i] == ")");
        depth == 0
    })
}

/// The smallest module that is found with so many tries.
pub fn reduce(code: &str, tries: usize, mut holds: impl FnMut(&str) -> bool) -> String {
    let (mut code, mut left) = (code.to_string(), tries);
    'again: loop {
        for next in smaller(&code) {
            if next.len() >= code.len() {
                continue;
            }
            if left == 0 {
                return code;
            }
            left -= 1;
            if holds(&next) {
                code = next;
                continue 'again;
            }
        }
        return code;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR15: a module gets as small as it can be: lines, blocks and the parts of expressions go, and what makes the difference stays.
    #[test]
    fn a_module_gets_small() {
        let code = "const a = 1;\nfn f() {\n  if a > 0 {\n    let x = max(vec2<f32>(1f, abs(3f)), y);\n  } else {\n    let z = 1;\n  }\n}\n";
        assert_eq!(reduce(code, 1_000, |code| code.contains("abs")), "    let x = abs(3f);\n");
        assert_eq!(
            reduce(code, 1_000, |code| code.contains("let z") && code.contains("if")),
            "  if a > 0 {\n    let z = 1;\n"
        );
        assert_eq!(reduce(code, 0, |_| true), code);
        let parts = expressions("a = vec2<f32>((x + y), z[(1)]);");
        assert_eq!(parts[..2], ["a = (x + y);", "a = z[(1)];"]);
        assert_eq!(parts[2..4], ["a = vec2<f32>(x, z[(1)]);", "a = vec2<f32>(y, z[(1)]);"]);
        assert_eq!(parts[4..], ["a = vec2<f32>((x + y), z[1]);"]);
    }
}
