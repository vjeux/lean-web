/- Ported from libjpeg-turbo 3.2.2 and from Chromium, and under their licenses, which are in `spec-data/libjpeg-turbo/3.2.2/LICENSE.md` with what is changed and in `spec-data/chromium/159.0.8154.112/LICENSE.md`. This software is based in part on the work of the Independent JPEG Group. -/
import Images.Jpeg.Libjpeg.Shown

/-!
# What is shown of an image while its scans come

A program can ask libjpeg-turbo for lines before the last scan is there, and gets what the coefficients are by then. It reads on only as far as the next line needs, so that what it shows and what it reads go on in step: first the scan
before the one that is read, whole, and then each scan as it comes. Chromium does so with a file once it has found damage in it, and what it has shown by the time when nothing more comes is what stays.

A strip is made when its row is asked for, with what was known of the coefficients when the scan began to be shown, but with the last good row as it is by then. So this isn't what the same coefficients give in the end.
-/

namespace Images.Jpeg.Libjpeg

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmainct.c#L334-L400
/-- How many lines are there when so many rows of units are. The last line of each group waits for its neighbor where a component has half as many lines. -/
def linesIn (r : Reader) (rows : Nat) : Nat :=
  if r.down ≤ rows then r.height else
    let (h, v) := (mostH r.headers, mostV r.headers)
    let waits := !r.isLossless && r.parts.any fun p =>
      2 * p.header.V = v && (p.header.H = h || 2 * p.header.H = h && 2 < columns r.headers r.width p.header)
    min r.height (rows * r.side * v - if waits then v else 0)

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/jpeg/jpeg_image_decoder.cc#L590-L604
/-- Whether every component of a progressive file has a DC coefficient. -/
def isSeen (r : Reader) : Bool := r.isProgressive && r.parts.all fun p => 0 ≤ p.known[0]!

/-- The next strip of a page with the lines that it brings. When there are too many scans the next line is the last one. -/
def Page.strip (r : Reader) (page : Page) : Page :=
  let next := { page with row := page.row + 1, isAsked := false, isOver := page.most ≤ r.scans }
  if page.pass < page.least then next else
    let view := { r with parts := page.parts, scans := page.scans }
    let here := if view.isBlankAt page.row then page.blank else view.strip page.blank page.hasGuesses page.row
    let isPlain := page.above.isBlank && here.isBlank
    let sizes := r.sizes
    let inStrip := r.side * mostV r.headers
    let first := linesIn r page.row
    let count := linesIn r (page.row + 1) - first
    let count := if next.isOver then min 1 count else count
    let { lines, .. } := next
    { next with
      above := here
      lines := Nat.fold count (init := lines) fun k _ lines =>
        let y := first + k
        let image := y / inStrip
        let own := if isPlain then page.plain else if image = page.row then r.line sizes page.above here page.blank image y else r.line sizes page.blank page.above here image y
        if y < lines.size then lines.set! y own else lines.push own }

/-- Show scan `pass` from its topmost row on. -/
def Page.begin (r : Reader) (page : Page) (pass : Nat) : Page :=
  { page with pass, isOpen := true, row := 0, isAsked := false, parts := r.parts, scans := r.scans, hasGuesses := isGuessed r, above := page.blank }

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/jpeg/jpeg_image_decoder.cc#L605-L677
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdcoefct.c#L500-L515
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdapistd.c#L772-L786
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdapistd.c#L796-L817
/-- Go on for as long as what has been read is enough. -/
def Page.go (r : Reader) : Nat → Page → Page
  | 0, page => page
  | more + 1, page =>
    if page.isOver then page
    else if !page.isOpen then
      if page.pass = 0 then
        let page := if page.first = 0 && isSeen r then { page with first := r.scans } else page
        if !r.isDamaged then page
        else if page.first = 0 then { page with isOver := true }
        else go r more (page.begin r (if page.first < r.scans && !r.isAtEnd then r.scans - 1 else r.scans))
      else if page.pass < r.scans then go r more (page.begin r r.scans)
      else if r.isAtEnd then { page with isOver := true } else page
    else if r.down ≤ page.row then go r more { page with isOpen := false }
    else if !page.isAsked && page.most ≤ r.scans then { page with isOver := true }
    else
      -- Where coefficients are guessed, the DC coefficients have to be two rows ahead.
      let ahead := if page.hasGuesses && r.Ss = 0 then 2 else 0
      if page.pass < r.scans || page.row + ahead < r.finished || page.hasGuesses && r.isAtEnd then go r more (page.strip r)
      else { page with isAsked := true }

/-- Look whether there is damage, and show what can be shown by now. -/
def Reader.advance (r : Reader) : Reader := match r.page with
  | none => { r with wasDamaged := r.isDamaged }
  | some page =>
    let r := { r with page := none, wasDamaged := r.isDamaged }
    let page := Page.go r (3 * r.down + 8) page
    { r with page := some page }

/-- A page of an image without any line. Scans before the one with the number `least` are not painted. -/
def Reader.newPage (r : Reader) (least : Nat) : Page :=
  let blank := r.blank
  { blank, plain := r.line r.sizes blank blank blank 0 0, least }

/-- What the page shows. -/
def Reader.onPage (r : Reader) : Shown :=
  { width := r.width, height := r.height, precision := r.precision, colors := r.colors, runs := ((r.page.map (·.lines)).getD #[]).map fun line => (1, line) }

end Images.Jpeg.Libjpeg
