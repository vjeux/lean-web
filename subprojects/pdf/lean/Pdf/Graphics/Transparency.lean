import Pdf.Graphics.Page

/-!
# Whether a page has anything transparent (ISO 32000-2, annex Q)
-/

namespace Pdf

open Raster (Point)

namespace Page

/-! ## Annex Q -/

/-- Whether a mark is painted with anything of 11 (Q.1, 0x7a458548; Q.2: 0x464be948, 0x75f2f59c, 0xcc944ddc, 0x8c24719d, 0x0d058b1b; Q.3,
0xb77dd320; Q.4; Q.5: 0x54392f19, 0x723bee1d): a soft mask, less than all of its color, another blend mode, a group, or an image with a mask
of its own that has grays. The marks of forms, of the glyphs of a font of type 3 and of patterns are among these already, so only their own
looks are asked. -/
def isTransparent (context : Context) (depth budget : Nat) : List Mark → Except Stop (Bool × Nat)
  | [] => .ok (false, budget)
  | mark :: rest => do
    let isMixed (look : Look) : Bool := look.softMask.isSome || look.alpha < 1 || look.blend != .normal
    let (own, budget) ← match mark with
      | .object shape paint look => do
        let ofShape := match shape with | .image image _ => image.soft.isSome | _ => false
        if isMixed look || ofShape then pure (true, budget)
        else match paint, depth with
          | .tiling .., 0 => .error (.limit "content streams in each other")
          | .tiling cell first color, depth + 1 => do
            let (marks, budget) ← Layer.cellMarks context context.limits.depth budget cell first color
            isTransparent context depth budget marks
          | _, _ => pure (false, budget)
      -- A group that a text object or a fill with a stroke makes is none of the document (9.3.8, 11.7.4.4).
      | .group _ _ _ marks look => if isMixed look then pure (true, budget) else isTransparent context depth budget marks
      -- What is hidden is not rendered, so nothing of it counts (Q.2, 0x464be948).
      | .part _ false _ => pure (false, budget)
      | .part (.xobject _ entries) true marks => do
        let group := (((context.place.find? entries "Group").map context.place.follow).map Object.entries).getD []
        let isGroup := (context.place.find? group "S").map context.place.follow == some (.name "Transparency")
        -- Only the data of JPEG 2000 can have a mask in them (table 87, `SMaskInData`).
        let isJpx := (← Filter.named context.place entries).any (·.1 == "JPXDecode")
        let hasMask := isJpx && match Gen.Image.get context.place entries Gen.Image.SMaskInData with
          | some (.integer n) => (context.place.find? entries "Subtype").map context.place.follow == some (.name "Image") && 0 < n
          | _ => false
        if isGroup || hasMask then pure (true, budget) else isTransparent context depth budget marks
      | .part _ true marks => isTransparent context depth budget marks
    if own then return (true, budget) else isTransparent context depth budget rest
termination_by marks => (depth, sizeOf marks)

/-- Whether the marks of a page with its annotations are so: their appearances are forms on the page (Q.2, 0x4244a518), and one with a blend
mode of its own is transparent by that alone (0x7dea88cb). `appearances` has for each its entries and the marks of its appearance. -/
def areTransparent (context : Context) (budget : Nat) (marks : List Mark) (appearances : List (Dictionary × List Mark))
    : Except Stop Bool := do
  let (own, left) ← isTransparent context context.limits.depth budget marks
  if own then return true
  go left appearances
where
  go : Nat → List (Dictionary × List Mark) → Except Stop Bool
    | _, [] => .ok false
    | budget, (entries, marks) :: rest => do
      let mode := (context.place.find? entries "BM").map context.place.follow
      if mode.any fun mode => mode != .name "Normal" && mode != .name "Compatible" then return true
      let (own, left) ← isTransparent context context.limits.depth budget marks
      if own then return true else go left rest

/-- The same for a page that nobody has read yet. -/
def hasTransparency (page : Page) (file : File) (reading : Reading) (appearances : List (Dictionary × List Mark)) : Except Stop Bool := do
  let some box := page.shownBox? file | throw (.wrong ⟨0, .node⟩)
  let (_, context, marks, left) ← page.marks file reading {} box
  areTransparent context left marks appearances

end Page

end Pdf
