//! The pages by which Firefox's reference tests say what a picture looks like: a table with a cell for each pixel, which has its color as its ground.

use anyhow::{Context as _, Result, ensure};

use crate::picture::Picture;

/// What a page shows: the colors of its cells, row by row. Where a cell lets its ground through, so does the picture that stands on that ground. Some pages have two colors for a pixel, one for
/// qcms with the processor's wide registers and one without them: the first one is of `if (qcms_has_assembly)`, which holds on every machine that Firefox's profile is for.
pub fn read(page: &str) -> Result<Picture> {
    // What a page says in front of its table is how somebody has made it.
    let table = page.rsplit_once("<table").context("no table")?.1;
    let of = |row: &str| -> Result<Vec<[u8; 4]>> {
        let without =
            |part: &str| part.split_once("</script>").map_or(String::new(), |(_, rest)| rest.to_string());
        let mut parts = row.split("} else {");
        let row: String = parts.next().into_iter().map(str::to_string).chain(parts.map(without)).collect();
        row.split("<td")
            .skip(1)
            .map(|cell| color(cell).with_context(|| format!("no color in `{cell:.60}`")))
            .collect()
    };
    let rows: Vec<Vec<[u8; 4]>> = table.split("<tr").skip(1).map(of).collect::<Result<_>>()?;
    let width = rows.first().context("no row")?.len();
    ensure!(rows.iter().all(|row| row.len() == width), "rows of different lengths");
    Picture::of_bytes(width, rows.len(), 8, rows.concat().as_flattened())
}

/// The color in `rgba(18,105,250,1)`, whose alpha is from 0 to 1.
fn color(cell: &str) -> Option<[u8; 4]> {
    let all: Vec<&str> = cell.split_once("rgba(")?.1.split_once(')')?.0.split(',').collect();
    let [r, g, b, alpha] = all[..] else { return None };
    let alpha: f32 = alpha.trim().parse().ok()?;
    Some([
        r.trim().parse().ok()?,
        g.trim().parse().ok()?,
        b.trim().parse().ok()?,
        (alpha * 255.0).round() as u8,
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR10: a page has a picture in its last table, and one without a color for each cell is none.
    #[test]
    fn pages_are_pictures() {
        let page = "<!-- print \"<table><tr><td>\" --><table width='2'>\n<tr height='1'>\n <td style='background-color: rgba(1,2,3,1)'></td>\n <td style='background-color: rgba(0, 0, 0, 0)'></td>\n</tr></table>";
        assert_eq!(read(page).unwrap(), Picture::of_bytes(2, 1, 8, &[1, 2, 3, 255, 0, 0, 0, 0]).unwrap());
        let two = "<script>\nif (qcms_has_assembly) {\n  document.write(\"<td style='rgba(1,2,3,1)'></td>\");\n} else {\n  document.write(\"<td style='rgba(1,2,4,1)'></td>\");\n}\n</script>";
        let cell = "<td style='background-color: rgba(1,2,3,1)'></td>";
        assert_eq!(read(&page.replace(cell, two)).unwrap(), read(page).unwrap());
        assert!(read(&page.replace("rgba(1,2,3,1)", "red")).is_err());
        assert!(
            read(&page.replace("</tr></table>", "</tr><tr><td style='rgba(1,2,3,1)'></td></tr></table>"))
                .is_err()
        );
        assert!(read("<p>").is_err());
    }
}
