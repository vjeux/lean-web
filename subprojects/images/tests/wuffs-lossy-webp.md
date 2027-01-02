# Sums of Wuffs for lossy WebP files that no browser gives

**Cases**: 14 runs of `images/webp`, those that Wuffs' sums say something of and that fail with "another sum": `libwebp/lossy_q0_f100.webp`, `segment01.webp`, `segment02.webp`, `segment03.webp`, `lossy_alpha1.webp`, `lossy_alpha2.webp`, `lossy_alpha3.webp` and `bryce.webp` of libwebp's suite, and `flip.webp`, `large.webp`, `test2.webp`, `truncated.webp`, `webp-color-profile-crash.webp` and `invalid_vp8_vp8x.webp` of Chromium's tests, with the sums in Wuffs' `test/3pdata/nia-checksums-of-webpsuite.txt` and `nia-checksums-of-blinksuite.txt`.

**What the texts say.** RFC 6386 gives each sample of a lossy picture exactly, its filters too (§15), and RFC 9649 §2.5 leaves to the reader how the samples become red, green and blue.

**What the others do.** For the seven files of libwebp's suite that `libwebp_tests.md5` has a sum for, our pixels are those that libwebp's program `dwebp` writes, byte for byte. For `lossy_q0_f100.webp`, `segment01.webp` to `segment03.webp`, `flip.webp`, `large.webp` and `bryce.webp`, Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 show our pixels in a canvas, each of them; for the others they show our pixels where they are opaque, and take a part of the alpha or the colors of pixels that aren't opaque otherwise than any sum says. Wuffs' own program, `nia` at the revision of the input, gives a picture in which some pixels are by 1 lighter or darker than all of these: 17 of 16,384 in `lossy_q0_f100.webp`, 105 of 25,600 in `segment01.webp`, 848 of 53,900 in `flip.webp`. `invalid_vp8_vp8x.webp`, which has an image chunk that is neither lossy nor lossless where `VP8X` asks for one, is refused by all three browsers, as here, and Wuffs gives it a sum.

**What this library does.** Its lossy pictures are those of `dwebp`. The sums of Wuffs for these files are left as they are, and their runs fail, explained by this page.

**How it was checked.** On Jan 2 2027, with `nia` built from Wuffs at the pinned commit of `wuffs-images`, `dwebp`'s sums, and the three browsers shown each file in a page.
