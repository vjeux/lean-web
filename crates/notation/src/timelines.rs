//! The steps of each timeline under the step that issues them, for a text that writes an algorithm in blocks.
//!
//! WebGPU has a block for each timeline of a method (§3.4): “Issue the _validation steps_ on the Device timeline of _this_.[[device]].” stands in the
//! first one, and “Device timeline _validation steps_:” with a list in the next. The second block is a closure of the first, for it speaks of the names that
//! the first one has. So a block with a name becomes an item of the list that issues it, in front of the first item that does, and one without a name,
//! “Device timeline steps:”, stands under the step that says “the subsequent steps” or “the following steps” and names its timeline. Where none does, or
//! several do, the block stays where it is, as steps of its own that nobody has transcribed. No word can go: `of_page` gives back what is nowhere any more.
//!
//! What such a text requires stands in a box, as points that can have points of their own: “If any of the following conditions are unsatisfied, invalidate
//! _this_ and return. • _size_ must be > 0. • If _x_ is null: • _y_ must be 1.” Each point there is a step, as those of a list with numbers are. One that
//! says what has to be so keeps its `•`, for its words alone do not tell that it is a requirement: “_x_ is null.” One that does something or opens a list is
//! a step as any other. And “<var>must</var>” is a word, and no name. No word is changed.

use std::collections::BTreeMap;

use crate::whatwg::{Element, Node, Piece};

/// The attribute of a block: `<div data-timeline="device">`.
const TIMELINE: &str = "data-timeline";

/// The class of a box with requirements.
const REQUIREMENTS: &str = "validusage";

/// The attribute of an item of a list that says what has to be so. No page has one with this name.
pub const REQUIRED: &str = "#required";

/// What the line in front of points says that are cases, and not requirements which all have to be met.
const CASES: &[&str] =
    &["one of ", "either", "any of the following are true", "types", "must be provided if"];

/// How a point begins that is a step: “If _x_ is `false`: • Let _y_ be 1.”
const DOES: &[&str] = &["Let ", "Set ", "Execute "];

/// The same in a box with requirements, in small letters.
const DOES_IN_A_BOX: &[&str] = &[
    "let ",
    "set ",
    "execute ",
    "assert",
    "increment ",
    "decrement ",
    "append ",
    "add ",
    "throw ",
    "invalidate ",
    "otherwise return ",
    "return ",
];

/// Put each block of the page's algorithms where its steps are issued, if the page has such blocks, and make its boxes of requirements steps. What is
/// nowhere in the page any more comes back: these are words that got lost here.
pub fn of_page(page: &mut Element) -> Vec<Piece> {
    fn pieces(element: &Element, out: &mut BTreeMap<usize, Piece>) {
        for node in &element.children {
            match node {
                Node::Text(piece) => drop(out.insert(piece.number, piece.clone())),
                Node::Element(child) => pieces(child, out),
            }
        }
    }
    if !has_blocks(page) {
        return vec![];
    }
    let (mut before, mut after) = (BTreeMap::new(), BTreeMap::new());
    pieces(page, &mut before);
    nest(page);
    pieces(page, &mut after);
    before.into_iter().filter(|(number, _)| !after.contains_key(number)).map(|(_, piece)| piece).collect()
}

fn has_blocks(element: &Element) -> bool {
    element.children.iter().any(|node| match node {
        Node::Element(child) => is_block(node) || child.has_class(REQUIREMENTS) || has_blocks(child),
        Node::Text(_) => false,
    })
}

/// Put each block of the algorithms in an element where its steps are issued.
fn nest(element: &mut Element) {
    for node in &mut element.children {
        let Node::Element(child) = node else { continue };
        if child.name == "var" && words(&child.children) == "must" {
            child.name = "span".to_string();
        }
    }
    for i in 0..element.children.len() {
        // “If any of the following conditions are unsatisfied:” has the points of its box in the line when the list behind the box has what is done then.
        let next = element.children[i + 1..].iter().find(|node| !is_blank(node));
        let is_followed = matches!(next, Some(Node::Element(e)) if e.name == "ol");
        // “All of the requirements in the following steps must be met.” in front of a list without a box (§10.1.2).
        let asks = element.children[..i].iter().rfind(|node| !is_blank(node)).is_some_and(|node| {
            words(std::slice::from_ref(node)).contains("the requirements in the following steps")
        });
        let Node::Element(child) = &mut element.children[i] else { continue };
        if asks && child.name == "ol" {
            ask(child);
        }
        if child.has_class(REQUIREMENTS) {
            if !is_followed {
                join_points(child);
                number(child);
            }
            ask(child);
        }
        // “If _x_ is `false`: • Let _y_ be 1.” in a list of steps.
        if child.name == "li" {
            number_steps(child);
        }
        nest(child);
        if child.has_class("algorithm") {
            nest_in(child);
        }
    }
}

fn is_blank(node: &Node) -> bool {
    matches!(node, Node::Text(text) if text.trim().is_empty())
}

/// A box can say what holds for each of several things in a line of its own: “• _a_ must be 1.</ul> For each _x_ in _xs_: <ul>• _x_ must be 2.” (WebGPU §8.2.1). That line
/// with its points is one more point of the list in front of it, so all that the box asks for is in one list.
fn join_points(boxed: &mut Element) {
    let is_list = |node: &Node| matches!(node, Node::Element(e) if e.name == "ul");
    let opens = |node: &Node| matches!(node, Node::Element(e) if e.name == "p" && !is_aside(e) && words(&e.children).ends_with(':'));
    let mut at = 0;
    while at < boxed.children.len() {
        let next =
            |from: usize| boxed.children[from..].iter().position(|node| !is_blank(node)).map(|i| from + i);
        if is_list(&boxed.children[at])
            && let Some(line) = next(at + 1).filter(|&i| opens(&boxed.children[i]))
            && let Some(list) = next(line + 1).filter(|&i| is_list(&boxed.children[i]))
        {
            let moved: Vec<Node> = boxed.children.drain(at + 1..=list).collect();
            let point = Element { name: "li".to_string(), attributes: vec![], children: moved };
            let Node::Element(first) = &mut boxed.children[at] else { unreachable!("a list is an element") };
            first.children.push(Node::Element(point));
        } else {
            at += 1;
        }
    }
}

/// Make a step of each point in a box with requirements.
fn number(element: &mut Element) {
    for i in 0..element.children.len() {
        let before = words(&element.children[..i]).to_lowercase();
        let Node::Element(child) = &mut element.children[i] else { continue };
        number(child);
        if child.name == "ul" && !CASES.iter().any(|case| before.contains(case)) {
            child.name = "ol".to_string();
        }
    }
}

/// Give each item of the lists and of the cases in a box its mark that says what has to be so. One with steps or cases under it says when they are asked:
/// “If _x_ is `null`: …”. The cases of “Let _x_ be:” are values.
fn ask(element: &mut Element) {
    let opens = |node: &Node| matches!(node, Node::Element(e) if e.name == "ol" || e.name == "dl");
    let is_list = element.name == "ol" || element.name == "dl";
    if element.name == "li" && words(&element.children).to_lowercase().starts_with("let ") {
        return;
    }
    for node in &mut element.children {
        let Node::Element(child) = node else { continue };
        ask(child);
        let says = words(&child.children).to_lowercase();
        // A line that opens something has a colon at its end, whatever kind of list is behind it.
        let line = child.children.iter().find(|node| !is_blank(node));
        let line = line.map(|node| words(std::slice::from_ref(node)).to_lowercase()).unwrap_or_default();
        let does = DOES_IN_A_BOX.iter().any(|start| says.starts_with(start))
            || [", continue.", ", return false.", ":"].iter().any(|end| says.ends_with(end))
            || line.ends_with(':') && ["for each ", "if "].iter().any(|start| line.starts_with(start))
            || child.children.iter().any(opens);
        if is_list && (child.name == "li" || child.name == "dd") && !does && !says.is_empty() {
            child.attributes.push((REQUIRED.to_string(), String::new()));
        }
    }
}

/// Make a step of each point behind a condition or a loop that tells what is done.
fn number_steps(item: &mut Element) {
    for i in 1..item.children.len() {
        let before = item.children[..i]
            .iter()
            .rfind(|node| !is_blank(node))
            .map(|node| words(std::slice::from_ref(node)));
        let opens = before.is_some_and(|line| {
            line.ends_with(':')
                && ["If ", "Otherwise", "For each "].iter().any(|start| line.starts_with(start))
        });
        let Node::Element(list) = &mut item.children[i] else { continue };
        let does = |node: &Node| match node {
            Node::Element(point) => DOES.iter().any(|start| words(&point.children).starts_with(start)),
            Node::Text(text) => text.trim().is_empty(),
        };
        if opens && list.name == "ul" && list.children.iter().all(does) {
            list.name = "ol".to_string();
        }
    }
}

fn is_block(node: &Node) -> bool {
    matches!(node, Node::Element(e) if e.name == "div" && !e.attribute(TIMELINE).is_empty())
}

/// The blocks of an algorithm under its first one.
fn nest_in(algorithm: &mut Element) {
    let Some(first) = algorithm.children.iter().position(is_block) else { return };
    let (mut before, after) = {
        let after = algorithm.children.split_off(first + 1);
        (std::mem::take(&mut algorithm.children), after)
    };
    let Some(Node::Element(mut whole)) = before.pop() else { unreachable!("a block is an element") };
    join_lists(&mut whole);
    let mut rest = Vec::new();
    for node in after {
        match node {
            Node::Element(mut block) if is_block(&Node::Element(block.clone())) => {
                join_lists(&mut block);
                rest.extend(place(&mut whole, block).map(Node::Element));
            }
            node => rest.push(node),
        }
    }
    before.push(Node::Element(whole));
    before.extend(rest);
    algorithm.children = before;
}

/// Two lists of a block are one: “Set _x_ to</ol> *"consumed"*. <ol><li>Issue …” (WebGPU §4.3) has the end of a step between them.
fn join_lists(block: &mut Element) {
    let is_list = |node: &Node| matches!(node, Node::Element(e) if e.name == "ol");
    while let Some(at) = block.children.iter().position(is_list)
        && let Some(next) = block.children.iter().skip(at + 1).position(is_list)
    {
        let Node::Element(second) = block.children.remove(at + 1 + next) else { unreachable!("a list") };
        let between: Vec<Node> = block.children.drain(at + 1..at + 1 + next).collect();
        let Node::Element(first) = &mut block.children[at] else { unreachable!("a list") };
        // What is no end of a step is a note about the steps in front of it, or space.
        if between.iter().any(|node| !words(std::slice::from_ref(node)).trim().is_empty()) {
            last_line(first).children.extend(between);
        } else if let Some(Node::Element(last)) =
            first.children.iter_mut().rfind(|node| matches!(node, Node::Element(e) if e.name == "li"))
        {
            last.children.extend(between);
        } else {
            first.children.extend(between);
        }
        first.children.extend(second.children);
    }
}

/// The last paragraph in an element, or the element.
fn last_line(element: &mut Element) -> &mut Element {
    let last = element.children.iter().rposition(|node| matches!(node, Node::Element(e) if !is_aside(e)));
    match last {
        Some(at) if element.name != "p" => match &mut element.children[at] {
            Node::Element(child) => last_line(child),
            Node::Text(_) => unreachable!("an element"),
        },
        _ => element,
    }
}

fn is_aside(element: &Element) -> bool {
    element.has_class("note") || element.has_class("example")
}

/// The words of some nodes, without those of the lists in them and of notes.
fn words(nodes: &[Node]) -> String {
    let one = |node: &Node| match node {
        Node::Text(text) => text.words.clone(),
        Node::Element(e) if e.name == "ol" || is_aside(e) => String::new(),
        Node::Element(e) => words(&e.children),
    };
    nodes.iter().map(one).collect::<String>().split_whitespace().collect::<Vec<_>>().join(" ")
}

/// What a block's first words call its steps: “initialization steps” of “Device timeline _initialization steps_:”.
fn name_of(block: &Element) -> Option<String> {
    let before: Vec<Node> = block
        .children
        .iter()
        .take_while(|node| !matches!(node, Node::Element(e) if e.name == "ol"))
        .cloned()
        .collect();
    let said = words(&before).to_lowercase();
    let name = said.split_once(" timeline ")?.1.trim_end_matches(':').trim().to_string();
    (name != "steps").then_some(name)
}

/// Where in an element each list item is whose own words are like that, as the places of the elements around it.
fn items(element: &Element, is_one: &impl Fn(&Element) -> bool) -> Vec<Vec<usize>> {
    let mut found = Vec::new();
    for (i, node) in element.children.iter().enumerate() {
        let Node::Element(child) = node else { continue };
        if is_aside(child) {
            continue;
        }
        if child.name == "li" && is_one(child) {
            found.push(vec![i]);
        }
        found.extend(items(child, is_one).into_iter().map(|path| [vec![i], path].concat()));
    }
    found
}

fn at<'e>(element: &'e mut Element, path: &[usize]) -> &'e mut Element {
    path.iter().fold(element, |element, i| match &mut element.children[*i] {
        Node::Element(child) => child,
        Node::Text(_) => unreachable!("a path goes through elements"),
    })
}

/// Put a block where its steps are issued. It comes back when no step does.
fn place(whole: &mut Element, block: Element) -> Option<Element> {
    let Some(name) = name_of(&block) else {
        // “If _x_: … Otherwise, issue the following steps to _y_:” has a list of its own in front of these words.
        let has_list = |item: &Element| {
            let last = item
                .children
                .iter()
                .rfind(|node| !is_blank(node) && !matches!(node, Node::Element(e) if is_aside(e)));
            last.is_some_and(|node| is_block(node) || matches!(node, Node::Element(e) if e.name == "ol"))
        };
        // “Issue the subsequent steps on the Device timeline of _this_.”, “… on _contentTimeline_”: which block is meant is said by its timeline.
        let own = format!("{}timeline", block.attribute(TIMELINE).to_lowercase());
        let issues = |item: &Element| {
            let said = words(&item.children).to_lowercase();
            let is_one = said.contains("the subsequent steps") || said.contains("the following steps");
            is_one && said.replace(' ', "").contains(&own) && !has_list(item)
        };
        let [path] = &items(whole, &issues)[..] else { return Some(block) };
        at(whole, path).children.push(Node::Element(block));
        return None;
    };
    let issues = items(whole, &|item| words(&item.children).to_lowercase().contains(&name));
    let Some(first) = issues.first() else { return Some(block) };
    // The innermost list that has them all: a name counts in the list that defines it.
    let shared =
        (0..first.len()).take_while(|i| issues.iter().all(|path| path.get(*i) == first.get(*i))).count();
    let list = (0..=shared.min(first.len() - 1)).rev().find(|len| {
        let around = at(whole, &first[..*len]);
        around.name == "ol"
    });
    let Some(list) = list else { return Some(block) };
    let item = Element { name: "li".to_string(), attributes: vec![], children: vec![Node::Element(block)] };
    at(whole, &first[..list]).children.insert(first[list], Node::Element(item));
    None
}

#[cfg(test)]
mod tests {
    use crate::whatwg::{self, Standard};

    fn steps(page: &str) -> String {
        let page = Standard::parse(page).expect("a page");
        let mut out = String::new();
        for listed in page.lists() {
            out += &format!("{}\n", listed.algorithm.intro);
            whatwg::show(&listed.algorithm.steps, 1, &mut out);
        }
        out
    }

    /// spec 020 FR1: the steps that an algorithm has for another timeline stand under the step that issues them, or in front of the first one that
    /// does when they have a name, and no word of the page is lost.
    #[test]
    fn steps_of_a_timeline_are_where_they_are_issued() {
        let page = "<h2 id=s>Maps</h2><div class=algorithm><div data-timeline=content>Content timeline steps:<ol><li><p>Let <var>p</var> be 1.\
                    <li><p>Issue the <var>check steps</var> on <var>d</var>.</ol></div>\
                    <div data-timeline=device>Device timeline <var>check steps</var>:<ol><li><p>If <var>p</var> is 1:<ol><li><p>Issue the \
                    <var>end steps</var>.<li><p>Return.</ol><li><p>Issue the subsequent steps on the Queue timeline of <var>q</var>.</ol></div>\
                    <div data-timeline=queue>Queue timeline steps:<ol><li><p>Issue the <var>end steps</var>.</ol></div>\
                    <div data-timeline=content>Content timeline <var>end steps</var>:<ol><li><p>Set <var>p</var> to</ol> 2. <ol><li><p>Return.\
                    </ol></div></div>";
        let expected = "Maps\n  Let _p_ be 1.\n  Device timeline _checkSteps_:\n    Content timeline _endSteps_:\n      Set _p_ to 2.\n      Return.\n    If _p_ is 1:\n      Issue the _endSteps_.\n      Return.\n    Issue the subsequent steps on the Queue timeline of _q_. Queue timeline steps:\n      Issue the _endSteps_.\n  Issue the _checkSteps_ on _d_.\n";
        assert_eq!(steps(page), expected);
        assert!(Standard::parse(page).expect("a page").lost().is_empty());
    }

    /// spec 020 FR1: of two blocks without a name each stands under the step that names its timeline, whatever their order is. One that no step names, or two do, stays where it is, and so
    /// does one that is issued where no list is around the step. No word of these pages is lost.
    #[test]
    fn a_block_is_where_its_timeline_is_named() {
        let of = |first: &str, blocks: &str| {
            let page = format!(
                "<h2 id=s>Maps</h2><div class=algorithm><div data-timeline=content>Content timeline steps:<ol>{first}</ol></div>{blocks}</div>"
            );
            assert!(Standard::parse(&page).expect("a page").lost().is_empty(), "{page}");
            steps(&page)
        };
        let device = "<div data-timeline=device>Device timeline steps:<ol><li><p>Return 1.</ol></div>";
        let queue = "<div data-timeline=queue>Queue timeline steps:<ol><li><p>Return 2.</ol></div>";
        let (on_device, on_queue) = (
            "<li><p>Issue the subsequent steps on the Device timeline of <var>d</var>.",
            "<li><p>Issue the subsequent steps on the Queue timeline of <var>d</var>.",
        );
        let expected = "Maps\n  Issue the subsequent steps on the Device timeline of _d_. Device timeline steps:\n    Return 1.\n  \
                        Issue the subsequent steps on the Queue timeline of _d_. Queue timeline steps:\n    Return 2.\n";
        let both = format!("{on_device}{on_queue}");
        assert_eq!(of(&both, &format!("{device}{queue}")), expected);
        assert_eq!(of(&both, &format!("{queue}{device}")), expected);
        // Two steps could be meant, or none: it is an algorithm by itself.
        assert!(of(&format!("{on_device}{on_device}"), device).ends_with("\n  Return 1.\n"));
        assert!(of(on_queue, device).ends_with("\n  Return 1.\n"));
        // A step that is no item of a list with numbers issues a block by its name.
        let page = "<h2 id=s>Maps</h2><div class=algorithm><div data-timeline=content>Content timeline steps:<ul><li>Issue the <var>check steps</var>.</ul></div>\
                    <div data-timeline=device>Device timeline <var>check steps</var>:<ol><li><p>Return 2.</ol></div></div>";
        assert!(Standard::parse(page).expect("a page").lost().is_empty());
        assert!(steps(page).ends_with("\n  Return 2.\n"), "{}", steps(page));
        // A note between two lists of a block belongs to the step in front of it (WebGPU §5.1.3).
        let page = "<h2 id=s>Maps</h2><div class=algorithm><div data-timeline=content>Content timeline steps:<ol><li><p>Let <var>x</var> be 1.</ol>\
                    <p class=note>Note: It is small.<ol><li><p>Return.</ol></div></div>";
        assert!(Standard::parse(page).expect("a page").lost().is_empty());
        assert_eq!(steps(page), "Maps\n  Let _x_ be 1.\n  Return.\n");
    }

    /// spec 020 FR1: a block that nothing issues stays where it is.
    #[test]
    fn a_block_that_nothing_issues_stays() {
        let page = "<h2 id=s>Maps</h2><div class=algorithm><div data-timeline=content>Steps:<ol><li><p>Return 1.</ol></div>\
                    <div data-timeline=device>Device timeline steps:<ol><li><p>Return 2.</ol></div></div>";
        assert_eq!(steps(page), "Maps\n  Return 1.\nMaps\n  Return 2.\n");
    }

    /// spec 020 FR1: each requirement in a box is a step with its mark, and what is under one that has a condition stays under it. Cases stay in their line. What does something in a box
    /// has no mark, and neither has a list outside of one, but for one that all have to be met of (WebGPU §10.1.2).
    #[test]
    fn a_requirement_is_a_step() {
        let page = "<h2 id=s>Maps</h2><p>To <dfn id=x>do it</dfn>:<ol><li><p>If any are unmet, return.<div class=validusage><ul><li><p><var>a</var> \
                    must be 1.<li><p>If <var>b</var> is 2:<ul><li><p><var>c</var> must be 3.</ul><li><p>One of the following is true:<ul><li>\
                    <p><var>d</var> is 4<li><p><var>e</var> is 5</ul></ul></div><li><p>Return: <ul><li>1<li>2</ul></ol>";
        let expected = "To do it:\n  If any are unmet, return.\n    • _a_ must be 1.\n    If _b_ is 2:\n      • _c_ must be 3.\n    • One of the following is true: • _d_ is 4 • _e_ is 5.\n  Return: • 1 • 2\n";
        assert_eq!(steps(page), expected);
    }

    /// spec 020 FR1: a line of a box with points of its own is one more requirement, and a remark behind the list is none.
    #[test]
    fn a_line_in_a_box_with_points_is_a_requirement() {
        let page = "<h2 id=s>Maps</h2><p>To <dfn id=x>do it</dfn>:<ol><li><p>If any are unmet, return.<div class=validusage><ul><li><p><var>a</var> \
                    must be 1.</ul><p>For each <var>b</var> in <var>c</var>:<ul><li><p><var>b</var> must be 2.</ul></div><li><p>Return.</ol>";
        let expected = "To do it:\n  If any are unmet, return.\n    • _a_ must be 1.\n    For each _b_ in _c_:\n      • _b_ must be 2.\n  Return.\n";
        assert_eq!(steps(page), expected);
        let does = "<h2 id=s>Maps</h2><p>To <dfn id=x>do it</dfn>:<ol><li><p>Return whether all are met.<div class=validusage><ul><li><p>Let <var>a</var> be 1.<li><p>If <var>b</var> is null, continue.<li>\
                    <p><var>a</var> is 1.</ul></div></ol>";
        let expected = "To do it:\n  Return whether all are met.\n    Let _a_ be 1.\n    If _b_ is null, continue.\n    • _a_ is 1.\n";
        assert_eq!(steps(does), expected);
        // A list without a box, behind the line that asks for all of it (WebGPU §10.1.2). Only a page with blocks or boxes is read so.
        let list = "<h2 id=s>Maps</h2><div class=algorithm data-algorithm=x><p><dfn id=x>asking</dfn>(<var>a</var>)<p>All of the requirements in the following steps must be met. If any are unmet, return no.\
                    <ol><li><p><var>a</var> must be 1.<li><p>Let <var>b</var> be 2.</ol></div><h2 id=t>Hats</h2><div class=validusage></div>";
        assert!(steps(list).contains("  • _a_ must be 1.\n  Let _b_ be 2.\n"), "{}", steps(list));
        let remark = "<h2 id=s>Maps</h2><p>To <dfn id=x>do it</dfn>:<ol><li><p>If any are unmet, return.<div class=validusage><ul><li><p><var>a</var> \
                    must be 1.</ul><p class=note>Note: So <var>a</var> is:<ul><li><p>1</ul></div></ol>";
        assert!(!steps(remark).contains("Note"), "{}", steps(remark));
    }
}
