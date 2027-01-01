//! Algorithms whose steps are paragraphs, and not a list with numbers.
//!
//! CSS Syntax writes most of its algorithms so: “To ⟦consume a block⟧, from a token stream _input_:”, and a paragraph behind it for each step, up to the next heading; or “This section describes
//! how to ⟦consume comments⟧ from a stream of code points.” with the steps behind it. Here such paragraphs become the items of a list, `<ol>`, which is read as any other. No word is
//! changed, and none goes.
//!
//! - A list with numbers among them has the steps that stand there, or those of the paragraph in front of it that ends in “then:”.
//! - Points behind “If all of the following are true:” are part of that paragraph, and so is “then return true.” behind them.
//! - A list of cases goes with the paragraph that it is for: “Process _input_:”, “Look at the first code point:”. Some of these texts give such a list no class, so it gets `switch` here.

use crate::cases;
use crate::whatwg::{self, Element, Node};

/// The class of a list of steps that is made here, and that no page has.
pub const MADE: &str = "#paragraphs";

/// How a paragraph goes on with what the points in front of it say.
const GOES_ON: &[&str] = &["then ", "Then "];

/// Make lists of the paragraphs that are steps.
pub fn of_page(page: &mut Element) {
    for node in &mut page.children {
        if let Node::Element(child) = node {
            of_page(child);
        }
    }
    let mut at = 0;
    while at < page.children.len() {
        let is_title = |place: usize| matches!(&page.children[place], Node::Element(one) if introduces(one));
        // “<div class=algorithm>To <dfn>…</dfn> …: <p>…”: the words in front are in no paragraph.
        let is_loose = at == 0 && page.name == "div" && introduces_in_front(&page.children);
        if !is_title(at) && !is_loose {
            at += 1;
            continue;
        }
        let from = if is_loose { first_block(&page.children) } else { at + 1 };
        let end =
            (from..page.children.len()).find(|i| ends(&page.children[*i])).unwrap_or(page.children.len());
        at = end.max(at + 1);
        let Some(steps) = steps(&page.children[from..end]) else { continue };
        let list = Element {
            name: "ol".to_string(),
            attributes: vec![("class".to_string(), MADE.to_string())],
            children: steps,
        };
        page.children.splice(from..end, [Node::Element(list)]);
        at = from + 1;
    }
}

fn blank(node: &Node) -> bool {
    matches!(node, Node::Text(text) if text.trim().is_empty())
}

/// The definitions in some nodes.
fn defines(nodes: &[Node]) -> bool {
    nodes.iter().any(|node| match node {
        Node::Element(one) => one.name == "dfn" || defines(&one.children),
        Node::Text(_) => false,
    })
}

/// Whether some words with a definition introduce the paragraphs behind them.
fn are_an_introduction(nodes: &[Node]) -> bool {
    if !defines(nodes) {
        return false;
    }
    let words = whatwg::words_of(nodes);
    words.starts_with("To ") && words.ends_with(':') || words.starts_with("This section describes how to ")
}

fn introduces(element: &Element) -> bool {
    element.name == "p" && are_an_introduction(&element.children)
}

/// Where the first block of an element stands.
fn first_block(nodes: &[Node]) -> usize {
    let is_block = |node: &Node| matches!(node, Node::Element(one) if whatwg::is_block(one));
    nodes.iter().position(is_block).unwrap_or(nodes.len())
}

fn introduces_in_front(nodes: &[Node]) -> bool {
    are_an_introduction(&nodes[..first_block(nodes)])
}

/// Whether an algorithm of paragraphs ends in front of this.
fn ends(node: &Node) -> bool {
    let Node::Element(one) = node else { return false };
    whatwg::is_heading(one)
        || introduces(one)
        || one.name == "section"
        || one.name == "div" && introduces_in_front(&one.children)
}

/// The items that some blocks are, or none when they are steps already, or none at all.
fn steps(nodes: &[Node]) -> Option<Vec<Node>> {
    let item =
        |children: Vec<Node>| Node::Element(Element { name: "li".to_string(), attributes: vec![], children });
    let mut out: Vec<Node> = Vec::new();
    // What stands between the steps, such as a note, goes with the one in front of it.
    let add = |out: &mut Vec<Node>, node: &Node| match out.last_mut() {
        Some(Node::Element(last)) => last.children.push(node.clone()),
        _ => out.push(node.clone()),
    };
    // “To ⟦get the child navigables⟧ …: TODO: make this return a list in document order. 1. …” (WebDriver BiDi §7.3.2.2): a remark of the editors is no step.
    // “To ⟦do it⟧: 1. …”, “To ⟦get a copy⟧ of it: _it_: the context. Returns: an image. 1. …” (WebGPU §21.3): the steps are in a list already, whatever stands beside that.
    let blocks: Vec<&Element> = nodes
        .iter()
        .filter_map(|node| match node {
            Node::Element(one)
                if !whatwg::aside(one) && !whatwg::is_around(one) && !whatwg::is_example(one) =>
            {
                Some(one)
            }
            _ => None,
        })
        .collect();
    let first = blocks.first().filter(|one| one.name == "p")?;
    let has_a_list = blocks.iter().any(|one| one.name == "ol");
    let is_a_remark = whatwg::words_of(&first.children).starts_with("TODO");
    if has_a_list && (is_a_remark || !whatwg::does_something(&first.children)) {
        return None;
    }
    for node in nodes {
        let Node::Element(one) = node else {
            if !blank(node) {
                return None;
            }
            continue;
        };
        if whatwg::aside(one) || whatwg::is_around(one) || whatwg::is_example(one) {
            add(&mut out, node);
            continue;
        }
        let said = match out.last() {
            Some(Node::Element(last)) if last.name == "li" => whatwg::words_of(&last.children),
            _ => String::new(),
        };
        match one.name.as_str() {
            "p" if GOES_ON.iter().any(|start| whatwg::words_of(&one.children).starts_with(start)) => {
                add(&mut out, node);
            }
            "p" => out.push(item(vec![node.clone()])),
            // The list that is there has the steps, and the paragraphs in front of it are the first ones.
            "ol" if !said.ends_with(':') => {
                out.extend(one.children.iter().filter(|node| !blank(node)).cloned())
            }
            // “If …, then:” and the list under it.
            "ol" => add(&mut out, node),
            "ul" if said.ends_with(':') => add(&mut out, node),
            "dl" if said.ends_with(':') || said == cases::CONSUMES => {
                let mut list = one.clone();
                match list.attributes.iter_mut().find(|(name, _)| name == "class") {
                    Some((_, class)) => *class += " switch",
                    None => list.attributes.push(("class".to_string(), "switch".to_string())),
                }
                add(&mut out, &Node::Element(list));
            }
            _ => return None,
        }
    }
    let has_steps = out.iter().any(|node| matches!(node, Node::Element(one) if one.name == "li"));
    has_steps.then_some(out)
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
        assert!(page.lost().is_empty());
        out
    }

    /// spec 020 FR1: paragraphs behind an introduction are its steps, with the cases, the points and the lists that belong to them, up to the next heading (CSS Syntax 3 §4.3 and §5.5).
    #[test]
    fn paragraphs_are_steps() {
        let page = "<h4 id=s>Consume</h4><p>This section describes how to <dfn id=a>consume a token</dfn> from a stream.</p><p class=note>A note.</p><p>Consume the next input code point.</p>\
                    <dl><dt>digit<dd>Return 1.<dt>anything else<dd>Return 2.</dl>\
                    <h4 id=t>Check</h4><p>To <dfn id=b>check it</dfn>:</p><p>If all of the following are true:</p><ul><li>_a_ is 1.<li>_b_ is 2.</ul><p>then return true.</p><p>Otherwise return false.</p>\
                    <h4 id=u>Number</h4><p>To <dfn id=c>count</dfn>:</p><p>If _a_ is 1, then:</p><ol><li>Return 1.</ol><p>Return 2.</p>";
        assert_eq!(
            steps(page),
            "This section describes how to consume a token from a stream.\n  Consume the next input code point. ↪\n    If the current input code point is digit:\n      Return 1.\n    Otherwise:\n      \
             Return 2.\nTo check it:\n  If all of the following are true: • _a_ is 1. • _b_ is 2. then return true.\n  Otherwise return false.\nTo count:\n  If _a_ is 1, then:\n    Return 1.\n  Return 2.\n"
        );
    }

    /// spec 020 FR1: what stands in front of a list with numbers and does nothing makes no step: the arguments of an algorithm, and a remark of the editors.
    #[test]
    fn a_list_with_numbers_keeps_its_steps() {
        for words in ["TODO: make this a list.", "<b>Arguments:</b>"] {
            let page = format!(
                "<h4 id=s>Get</h4><p>To <dfn id=a>get it</dfn>:</p><p>{words}</p><ol><li>Return 1.</ol>"
            );
            let read = steps(&page);
            assert!(
                read.ends_with("\n  Return 1.\n")
                    && !read.contains("\n  TODO")
                    && !read.contains("\n  Arguments"),
                "{read}"
            );
        }
    }

    /// spec 020 FR1: a definition whose paragraph introduces nothing keeps its page as it is.
    #[test]
    fn other_paragraphs_stay() {
        let page = "<h4 id=s>Boxes</h4><p>A <dfn id=a>box</dfn> is a thing.</p><p>Return it.</p>";
        assert_eq!(steps(page), "");
    }
}
