/-!
# Who shows a document (spec 070 FR17)
-/

namespace Pdf

/-- Who shows a document, where the viewers of browsers don't all do the same: one who does as the text says, or the viewer of Chromium, which is
PDFium, or that of Firefox, pdf.js. What both of them do against the text every profile does (`DIFFERENCES.md`). -/
inductive Profile where
  | standard
  | chromium
  | firefox
deriving Repr, DecidableEq, Inhabited

end Pdf
