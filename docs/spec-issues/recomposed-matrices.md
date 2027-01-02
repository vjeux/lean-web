# CSS Transforms 1 and 2: a matrix that is taken apart and put together again is another one

**In:** [CSS Transforms 1, 13.2.3](https://www.w3.org/TR/css-transforms-1/#recomposing-to-a-2d-matrix), "Recomposing to a 2D matrix"; [CSS Transforms 2, 13.1.3](https://www.w3.org/TR/css-transforms-2/#recomposing-to-a-3d-matrix), "Recomposing to a 3D matrix".

## What the texts say

Two matrices are decomposed, the numbers of both are interpolated, and the result is “recomposed back to a matrix in a final step”. Both levels do that in pseudo code.

In Level 1, the translation goes through the rest of the matrix, which decomposing did not undo:

```
// Translate matrix.
matrix[3][0] = translate[0] * m11 + translate[1] * m21
matrix[3][1] = translate[0] * m12 + translate[1] * m22
```

and the rotation stands on the other side than decomposing took it from, `matrix = post-multiply(rotateMatrix, matrix)`, so that the translation is turned as well.

In Level 2, the rotation of a quaternion is written by rows, `rotationMatrix[0][1] = 2 * (x * y - z * w)`. Everywhere else in the two texts “the first index on a matrix entry represents the column and the second index represents the row”, and the quaternion was taken out of a matrix in that order. So it comes back turned the other way.

CSS Values 4 (3) says of every interpolation that “_p_ = 0 produces _VA_ and _p_ = 1 produces _VB_”.

## A program

```html
<div style="width: 1px"></div>
<script>
const moved = document.querySelector("div").animate([{ transform: "matrix(1, 2, 3, 4, 5, 6)" }, { transform: "matrix(2, 0, 1, 1, 7, 8)" }], 1000);
moved.pause();
console.log(getComputedStyle(document.querySelector("div")).transform);
</script>
```

By the pseudo code: `matrix(-1.494, 2.589, 1.683, -1.578, 5.362, -7.682)`. For `matrix3d(0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1)` at the start of an animation, a rotation by 90 degrees, it is the one by -90.

## What browsers do

All three give `matrix(1, 2, 3, 4, 5, 6)`, and the rotation by 90 degrees (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/combining.js`, asked on Jan 2 2027, the cases that begin with “there and back”). Halfway between two rotations about different axes, all three agree with one another and not with the pseudo code of Level 2.

## What we do

The translation stays as it was taken out, the rotation stands behind the matrix, and the rotation of a quaternion is written by columns: `spec-data/css-transforms/20190214/corrections.txt` and `spec-data/css-transforms-2/20211109/corrections.txt`.

## What we suggest

Write `matrix[3][0] = translate[0]` and `matrix[3][1] = translate[1]`, `matrix = post-multiply(matrix, rotateMatrix)`, and swap the two indexes of `rotationMatrix`.
