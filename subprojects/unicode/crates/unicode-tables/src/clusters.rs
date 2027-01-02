//! What the formula of one rule of UAX #29 asks for in each version (spec 061 FR4, FR7). The other rules for grapheme clusters are the same in all versions that are here, and `Unicode/Segmentation/Clusters.lean` has them.

use anyhow::{Context as _, Result, bail};

/// The values of Indic_Conjunct_Break that the cell in front of the place names, in their order, for the two formulas that rule GB9c has had: the newer one has a linker and what extends it, and the older one a consonant in front of them.
const SINCE_18: [&str; 2] = ["Linker", "Extend"];
const UP_TO_17: [&str; 6] = ["Consonant", "Extend", "Linker", "Linker", "Extend", "Linker"];

/// The values that a cell of the table names.
fn values(cell: &str) -> Vec<&str> {
    let named = cell.split("InCB=").skip(1);
    named.map(|rest| rest.split('}').next().unwrap_or_default()).collect()
}

/// Whether rule GB9c asks for a consonant in front of the linker, as it did up to Unicode 17.0.0. A formula that is none of the two is an error.
pub fn conjuncts_begin_with_a_consonant(annex: &str) -> Result<bool> {
    let row = annex.split("<a name=\"GB9c\"").nth(1).context("no rule GB9c")?;
    let row = row.split("</tr>").next().unwrap_or_default();
    let cells: Vec<Vec<&str>> = row.split("<td").skip(1).map(values).collect();
    match &cells[..] {
        [before, place, after] if place.is_empty() && after[..] == ["Consonant"] => {
            if before[..] == UP_TO_17 {
                return Ok(true);
            }
            if before[..] == SINCE_18 {
                return Ok(false);
            }
        }
        _ => (),
    }
    bail!("rule GB9c names {cells:?}")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 061 FR4, FR7: both formulas are told apart by what the row of the rule names, and another one is an error.
    #[test]
    fn the_rule_of_a_version() {
        let annex = |names: &[&str]| {
            let all: String = names.iter().map(|name| format!("{{InCB={name}}} ")).collect();
            format!(
                "<td>GB9c</td><tr>\n<td><a name=\"GB9c\" href=\"#GB9c\">GB9c</a></td>\n<td style=\"text-align: right\">{all}</td>\n<td>×</td><td>{{InCB=Consonant}}</td>\n</tr><tr><td>GB11</td></tr>"
            )
        };
        assert!(conjuncts_begin_with_a_consonant(&annex(&UP_TO_17)).unwrap());
        assert!(!conjuncts_begin_with_a_consonant(&annex(&SINCE_18)).unwrap());
        assert!(conjuncts_begin_with_a_consonant(&annex(&["Linker"])).is_err());
        assert!(conjuncts_begin_with_a_consonant("<tr></tr>").is_err());
    }
}
