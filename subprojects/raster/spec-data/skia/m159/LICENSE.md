# Copyright and license of what is taken from Skia

These parts of the repository are ported from [Skia](https://skia.googlesource.com/skia) at
`9512aca3e71f1f5b9d8148e3936b43e7213d3c91` (milestone 159), which is what the Chromium in `external.toml` is built from:

- `lean/Raster/Skia/Fixed.lean`, from `include/private/SkFixed.h`, `include/private/SkSafe32.h`, `src/core/SkFDot6.h` and
  `src/core/SkAnalyticEdge.cpp`;
- `lean/Raster/Skia/Geometry.lean`, from `src/core/SkGeometry.cpp`;
- `lean/Raster/Skia/Cubics.lean`, from `src/core/SkCubics.cpp`, `src/core/SkQuads.cpp`, `src/core/SkBezierCurves.cpp`,
  `src/core/SkGeometry.cpp`, `src/core/SkFloatingPoint.cpp` and `src/core/SkEdgeClipper.cpp`;
- `lean/Raster/Skia/Path.lean`, from `src/core/SkPathPriv.h` and `src/core/SkPathPriv.cpp`;
- `lean/Raster/Skia/Matrix.lean`, from `src/core/SkMatrix.cpp`, `include/core/SkMatrix.h`, `src/core/SkPathData.cpp` and
  `src/core/SkPathPriv.cpp`;
- `lean/Raster/Skia/PathBuilder.lean`, from `src/core/SkPathBuilder.cpp`, `src/core/SkPathRawShapes.cpp`,
  `src/core/SkPathMakers.h`, `src/core/SkGeometry.cpp`, `src/core/SkPoint.cpp` and `include/core/SkScalar.h`;
- `lean/Raster/Skia/RoundRect.lean`, from `src/core/SkRRect.cpp`, `src/core/SkScaleToSides.h`, `src/core/SkPathRawShapes.cpp` and
  `src/core/SkPathMakers.h`;
- `lean/Raster/Skia/Clip.lean`, from `src/core/SkLineClipper.cpp` and `src/core/SkEdgeClipper.cpp`;
- `lean/Raster/Skia/Edge.lean`, from `src/core/SkAnalyticEdge.h` and `src/core/SkAnalyticEdge.cpp`;
- `lean/Raster/Skia/Builder.lean`, from `src/core/SkEdgeBuilder.cpp`, `src/core/SkTSort.h` and `src/core/SkScan_AAAPath.cpp`;
- `lean/Raster/Skia/Blit.lean`, from `src/core/SkScan_AAAPath.cpp` and `src/core/SkBlitter.cpp`;
- `lean/Raster/Skia/Analytic.lean`, from `src/core/SkScan_AAAPath.cpp`;
- `lean/Raster/Skia/Aliased.lean`, from `src/core/SkEdge.h`, `src/core/SkEdge.cpp`, `src/core/SkEdgeBuilder.cpp` and
  `src/core/SkScan_Path.cpp`;
- `lean/Raster/Skia/Scan.lean`, from `src/core/SkScan_AntiPath.cpp`, `src/core/SkScan_AAAPath.cpp`, `src/core/SkDraw.cpp` and
  `src/core/SkPathPriv.h`;
- `lean/Raster/Skia/Curves.lean`, from `src/core/SkGeometry.cpp`;
- `lean/Raster/Skia/Side.lean` and `lean/Raster/Skia/Stroker.lean`, from `src/core/SkStroke.cpp`, `src/core/SkStroke.h`,
  `src/core/SkStrokerPriv.cpp`, `src/core/SkPathPriv.cpp` and `src/core/SkPathBuilder.cpp`;
- `lean/Raster/Skia/Hairline.lean`, from `src/core/SkScan_Antihair.cpp`, `src/core/SkScan_Hairline.cpp` and
  `src/core/SkLineClipper.cpp`;
- `lean/Raster/Skia/Rectangle.lean`, from `src/core/SkScan_Antihair.cpp`, `src/core/SkScan.cpp` and `src/core/SkScan_Hairline.cpp`;
- `lean/Raster/Skia/Dash.lean`, from `src/core/SkContourMeasure.cpp`, `src/utils/SkDashPath.cpp` and
  `src/effects/SkDashPathEffect.cpp`;
- `lean/Raster/Skia/Pen.lean`, from `include/core/SkPaint.h` and `include/core/SkStrokeRec.h`;
- `lean/Raster/Skia/Draw.lean`, from `src/core/SkBitmapDevice.cpp`, `src/core/SkCanvas.cpp`, `src/core/SkDraw.cpp`,
  `src/core/SkStrokeRec.cpp` and `src/core/SkM44.cpp`;
- `lean/Raster/Skia/Device.lean`, from `src/core/SkBlitter_ARGB32.cpp`, `src/core/SkBlitter_A8.cpp` and
  `src/core/SkScalerContext.cpp`;
- `lean/Raster/Color/Skia/Space.lean`, from `src/core/SkColorSpace.cpp`, `src/core/SkColorSpacePriv.h` and `include/core/SkColorSpace.h`, and for
  `skcms_ApproximatelyEqualProfiles` from `modules/skcms/skcms.cc`;
- `lean/Raster/Color/Skia/Steps.lean`, from `src/core/SkColorSpaceXformSteps.cpp` and `src/opts/SkRasterPipeline_opts.h`;
- `lean/Raster/Color/Skia/ToneMap.lean`, from `src/codec/SkHdrAgtm.cpp` and `src/codec/SkHdrAgtmParse.cpp`;
- `lean/Raster/Color/Skcms/Transfer.lean`, `lean/Raster/Color/Skcms/Profile.lean`, `lean/Raster/Color/Skcms/Transform.lean` and
  `lean/Raster/Color/Skcms/Fit.lean`, from `modules/skcms/skcms.cc`, `modules/skcms/src/Transform_inl.h` and `modules/skcms/src/skcms_Transform.h`, and
  for the profiles that Chromium takes from `rust/icc/icc_parse.rs`.

The changes: they are written in Lean, with lists in the place of linked structures, and without what only makes them faster.

They are under the notices and licenses below, and not under the MIT license of the rest of the repository: those in `lean/Raster/Color/Skcms/` under the second one, for
`modules/skcms` has its own.

## Skia

Copyright (c) 2011 Google Inc. All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are
met:

  * Redistributions of source code must retain the above copyright
    notice, this list of conditions and the following disclaimer.

  * Redistributions in binary form must reproduce the above copyright
    notice, this list of conditions and the following disclaimer in
    the documentation and/or other materials provided with the
    distribution.

  * Neither the name of the copyright holder nor the names of its
    contributors may be used to endorse or promote products derived
    from this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
"AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

## skcms

Copyright (c) 2018 Google LLC All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are
met:

   * Redistributions of source code must retain the above copyright
notice, this list of conditions and the following disclaimer.
   * Redistributions in binary form must reproduce the above
copyright notice, this list of conditions and the following disclaimer
in the documentation and/or other materials provided with the
distribution.
   * Neither the name of Google LLC nor the names of its
contributors may be used to endorse or promote products derived from
this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
"AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
