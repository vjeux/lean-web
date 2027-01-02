import Pdf.Gen.Data.Operators
import Pdf.Object

/-!
# Where an operator can stand (ISO 32000-2, 8.2, Figure 9)

A content stream is a list of objects that are painted, and what stands between them (7.8.2; 8.2: 0x9bccd4fa, 0x285d7ad0). Each kind of
object allows some operators, and some of these lead to another kind (0xac999886). `Gen.operatorCategories` has the operators of each
category (table 50).
-/

namespace Pdf

/-- The boxes of Figure 9 where operators can stand. `sh`, `Do` and an image between `BI` and `EI` go through theirs at once. -/
inductive Level where
  /-- Between all objects. -/
  | page
  | path
  /-- Behind `W` or `W*`. -/
  | clippingPath
  | text
deriving Repr, DecidableEq, Inhabited

namespace Level

/-- The categories that a box allows. Operators of the text state can stand outside of text objects, too (9.3.1, 0x8929aa2d): what they set is in the graphics state, and stays from one such object to
the next. In a text object those for the general state, for colors and for marked content stand beside the ones for text (9.4.1, 0x04376cc5). -/
def allowed : Level → List Category
  | page => [.generalState, .specialState, .color, .textState, .markedContent, .compatibility]
  | path => [.pathConstruction]
  | clippingPath => []
  | text => [.generalState, .color, .textState, .textShowing, .textPosition, .markedContent, .compatibility]

def isIn (operator : String) (category : Category) : Bool := Gen.operatorCategories.any fun one =>
  one.category = category && one.operators.contains operator

/-- The box after an operator, or nothing where it can't stand (8.5.2.1, 0xa719a0dc; 9.4.2, 0xd6fa49a0; 9.4.3, 0xb7a2e802; table 105,
0xf924239b). `d0` and `d1` are for the beginning of a glyph (9.6.4, 0xf4d1ca6d). `q` and `Q` can stand in a text object, too, as the
corrections say. An operator that paints a path and has none stands between objects or in a text object, where it is left out (`Machine.paintPath`). -/
def after (level : Level) (operator : String) : Option Level :=
  let isPainting := isIn operator .pathPainting
  match level with
  | page =>
    if operator == "m" || operator == "re" then some path
    else if operator == "BT" then some text
    else if isPainting || ["sh", "Do", "BI", "d0", "d1"].contains operator || page.allowed.any (isIn operator) then some page
    else none
  | path => if isPainting then some page else if isIn operator .clippingPath then some clippingPath
    else if path.allowed.any (isIn operator) then some path else none
  | clippingPath => if isPainting then some page else none
  | text => if operator == "ET" then some page
    else if isPainting || ["q", "Q"].contains operator || text.allowed.any (isIn operator) then some text else none

/-- spec 070 FR12: every operator of the text can stand somewhere, but for `ID` and `EI`, which an image has in it. -/
theorem every_operator_has_a_place :
    (Gen.operatorCategories.flatMap (·.operators)).filter (fun operator => [page, path, clippingPath, text].all fun level =>
      (level.after operator).isNone) = ["ID", "EI"] := by
  decide +kernel

end Level

end Pdf
