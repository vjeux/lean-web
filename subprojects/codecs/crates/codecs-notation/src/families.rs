//! H.264 has names that differ by one letter, and says with it which of them is meant: `mvLX` with X 0 or 1, `mbAddrN` with N being A or B, `pred_C` with C
//! being Cb or Cr. Here each family is one array and the letter its index, so that what holds for each of them is an ordinary loop.

/// Before the number of a list of reference pictures, or X.
const LISTS: &[&str] = &[
    "mvL",
    "mvCL",
    "mvpL",
    "MvL",
    "refIdxL",
    "RefIdxL",
    "predFlagL",
    "PredFlagL",
    "RefPicList",
    "picNumL",
    "refPicL",
    "predPartL",
    "refFrameList",
    "ref_idx_l",
    "mvd_l",
    "num_ref_idx_l",
    "ref_pic_list_modification_flag_l",
    "luma_weight_l",
    "luma_offset_l",
    "chroma_weight_l",
    "chroma_offset_l",
];

/// What stands behind that number and is a part of the name.
const BEHIND: &[&str] = &["WP", "Col", "Frm", "Pred", "NoWrap", "ShortTerm", "_flag", "_active_minus1"];

/// Before the letter of a neighbour: A, B, C or D, or N for any of them.
const NEIGHBOURS: &[&str] = &[
    "absMvdComp",
    "availableFlag",
    "blk",
    "cb4x4BlkIdx",
    "cb8x8BlkIdx",
    "chroma4x4BlkIdx",
    "condTermFlag",
    "cr4x4BlkIdx",
    "cr8x8BlkIdx",
    "intraMxMPredMode",
    "luma4x4BlkIdx",
    "luma8x8BlkIdx",
    "mbAddr",
    "mbPartIdx",
    "mbType",
    "predModeEqualFlag",
    "refIdxZeroFlag",
    "subMbPartIdx",
    "subMbType",
    "transBlock",
];

/// Before the letters of a component: L, Cb or Cr, or C for any of them.
const COMPONENTS: &[&str] = &["S", "Sprime", "pred", "predPart", "logWD"];

/// The levels of a macroblock, which each of its components has: what stands before one of these names says of which, and nothing or `Luma` is luma.
const LEVELS: &[&str] = &["Level4x4", "Level8x8", "Intra16x16DCLevel", "Intra16x16ACLevel"];

/// The arrays by component: the first index of each is 0 for luma, 1 for Cb and 2 for Cr.
pub const BY_COMPONENT: &[&str] =
    &["Sprime", "pred_C", "Level4x4_C", "Level8x8_C", "Intra16x16DCLevel_C", "Intra16x16ACLevel_C"];

/// The letter that stands for any of the neighbours.
pub const ANY: &str = "N";

fn neighbour(letter: &str) -> Option<&'static str> {
    Some(match letter {
        "A" => "0",
        "B" => "1",
        "C" => "2",
        "D" => "3",
        "N" => "N",
        _ => return None,
    })
}

fn component(letters: &str) -> Option<&'static str> {
    Some(match letters {
        "L" => "0",
        "Cb" => "1",
        "Cr" => "2",
        "C" => "C",
        _ => return None,
    })
}

/// A name of a family as a place of its array.
fn place(name: &str) -> Option<String> {
    // The numbers of coefficients beside a block, but not `nC`, which is what comes of them.
    if let "nA" | "nB" | "nN" = name {
        return Some(format!("n_N[ {} ]", neighbour(&name[1..])?));
    }
    // Of the two sides of an edge, or of any of them.
    if let "qP_p" | "qP_q" | "qP_z" = name {
        let index = match &name[3..] {
            "p" => "0",
            "q" => "1",
            _ => "z",
        };
        return Some(format!("qP_z[ {index} ]"));
    }
    // The array whose edges are filtered is that of the component that is decoded.
    if name == "sprime" {
        return Some("Sprime[ Component ]".into());
    }
    // Above a line its letter stands on no line of its own.
    if name == "logWDC" {
        return Some("logWD[ C ]".into());
    }
    // The arrays of both components of the chroma, which a process is given together.
    if name == "cS_C" {
        return Some("cS_C[ C ]".into());
    }
    for own in LEVELS {
        let index = match name.strip_suffix(own) {
            Some("Luma") => "0",
            Some("") if own.starts_with("Intra") => "0",
            Some("Cb") => "1",
            Some("Cr") => "2",
            _ => continue,
        };
        return Some(format!("{own}_C[ {index} ]"));
    }
    if let Some(rest) = name.strip_prefix("w_").or_else(|| name.strip_prefix("o_"))
        && let Some(list @ ("0" | "1")) = rest.strip_suffix('C')
    {
        return Some(format!("{}_C[ {list} ][ C ]", &name[..1]));
    }
    if let Some((of, letters)) = name.rsplit_once('_')
        && COMPONENTS.contains(&of)
        && let Some(index) = component(letters)
    {
        // The prediction of a macroblock is there for what comes after it: its name says so.
        return Some(if of == "pred" { format!("pred_C[ {index} ]") } else { format!("{of}[ {index} ]") });
    }
    for own in LISTS {
        let Some(rest) = name.strip_prefix(own) else { continue };
        let Some(list @ ("0" | "1" | "X")) = rest.get(..1) else { continue };
        let behind = &rest[1..];
        if behind.is_empty() {
            return Some(format!("{own}[ {list} ]"));
        }
        if BEHIND.contains(&behind) {
            return Some(format!("{own}{behind}[ {list} ]"));
        }
        if let Some(letter) = neighbour(behind) {
            return Some(format!("{own}N[ {list} ][ {letter} ]"));
        }
        if let Some(index) = behind.strip_prefix('_').and_then(component) {
            return Some(format!("{own}[ {list} ][ {index} ]"));
        }
    }
    let (of, letter) = name.split_at_checked(name.len() - 1)?;
    let is_one = NEIGHBOURS.contains(&of);
    is_one.then(|| neighbour(letter)).flatten().map(|index| format!("{of}N[ {index} ]"))
}

/// The names of families in a text as places.
pub fn places(text: &str) -> String {
    let is_part = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut rest = text;
    while let Some(start) = rest.find(|c: char| c.is_ascii_alphabetic()) {
        let end = rest[start..].find(|c| !is_part(c)).map_or(rest.len(), |end| start + end);
        out.push_str(&rest[..start]);
        let name = &rest[start..end];
        out.push_str(&place(name).unwrap_or_else(|| name.to_string()));
        rest = &rest[end..];
    }
    out + rest
}

/// Which of a family a letter can be, in the order of their numbers.
const LETTERS: &[(&str, &[&str])] =
    &[("N", &["A", "B", "C", "D"]), ("X", &["0", "1"]), ("LX", &["L0", "L1"])];

/// Where the text says of a letter which of its family are meant, their numbers: behind `being` stands how that is, and then a list.
fn meant(words: &[&str]) -> Option<(String, usize)> {
    let letter = words.first()?.trim_start_matches('(');
    let (_, all) = LETTERS.iter().find(|(own, _)| *own == letter)?;
    (*words.get(1)? == "being").then_some(())?;
    let how = words[2..].iter().take_while(|own| ["either", "replaced", "by"].contains(own)).count();
    let mut at = 2 + how;
    let (mut count, mut end) = (0, at);
    let mut mark = "";
    while let Some(own) = words.get(at) {
        let item = own.trim_end_matches([',', '.', ')', ':']);
        if all.get(count) == Some(&item) {
            count += 1;
            at += 1;
            (end, mark) = (at, &own[item.len()..]);
            if !mark.is_empty() && mark != "," {
                break;
            }
        } else if count > 0 && ["or", "and"].contains(own) {
            at += 1;
        } else {
            break;
        }
    }
    let name = letter.trim_start_matches('L');
    (count > 1).then(|| (format!("{name} = 0..{}{mark}", count - 1), end))
}

/// What the text says about which of a family are meant, as ranges of their numbers.
pub fn ranges(text: &str) -> String {
    let words: Vec<&str> = text.split_whitespace().collect();
    let mut out: Vec<String> = Vec::new();
    let mut at = 0;
    while at < words.len() {
        match meant(&words[at..]) {
            Some((range, count)) => {
                // In parentheses it is a remark, and out of them it says for which numbers something is so.
                let is_inside = out.last().is_some_and(|own| own == "(with");
                match range.strip_suffix(')').filter(|_| is_inside) {
                    Some(range) => {
                        out.pop();
                        if let Some(last) = out.last_mut() {
                            last.push(',');
                        }
                        out.extend(["with".to_string(), range.to_string()]);
                    }
                    None => out.push(range),
                }
                at += count;
            }
            None => {
                out.push(words[at].to_string());
                at += 1;
            }
        }
    }
    out.join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR21: names that differ by a letter are one array, and what only looks like one of them stays.
    #[test]
    fn families_are_arrays() {
        for (name, own) in [
            ("mvLX[ 0 ]", "mvL[ X ][ 0 ]"),
            ("mvL1A", "mvLN[ 1 ][ 0 ]"),
            ("mbAddrC", "mbAddrN[ 2 ]"),
            ("predPartL0_Cb[ x ]", "predPartL[ 0 ][ 1 ][ x ]"),
            ("w_1C", "w_C[ 1 ][ C ]"),
            ("Sprime_L", "Sprime[ 0 ]"),
            ("num_ref_idx_l0_active_minus1", "num_ref_idx_l_active_minus1[ 0 ]"),
            ("qP_q", "qP_z[ 1 ]"),
            ("qP_z", "qP_z[ z ]"),
            ("sprime[ x ]", "Sprime[ Component ][ x ]"),
        ] {
            assert_eq!(places(name), own);
        }
        for name in [
            "nC",
            "mbAddrX",
            "mbAddrCol",
            "PicWidthInSamples_L",
            "Pred_L0",
            "P_L0_16x16",
            "mvCol",
            "1A",
            "qP_av",
        ] {
            assert_eq!(places(name), name);
        }
        for (words, own) in [
            ("a\nb (with N being A or B) is", "a b, with N = 0..1 is"),
            ("c, with N being replaced by C or D", "c, with N being replaced by C or D"),
            ("For N being either A, B, or C, d", "For N = 0..2, d"),
            ("e, with LX being L0 or L1.", "e, with X = 0..1."),
        ] {
            assert_eq!(ranges(words), own);
        }
    }
}
