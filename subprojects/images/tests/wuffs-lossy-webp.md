# Sums of Wuffs for lossy WebP files that no browser gives

**Cases**: the 14 runs of `images/webp` that fail, all with sums of Wuffs, from `test/3pdata/nia-checksums-of-webpsuite.txt` and `nia-checksums-of-blinksuite.txt`:

- of libwebp's suite `lossy_q0_f100.webp`, `segment01.webp`, `segment02.webp`, `segment03.webp`, `lossy_alpha1.webp`, `lossy_alpha2.webp`, `lossy_alpha3.webp` and `bryce.webp`;
- of Chromium's tests `flip.webp`, `large.webp`, `test2.webp`, `truncated.webp`, `webp-color-profile-crash.webp` and `invalid_vp8_vp8x.webp`.

**What the texts say.** RFC 6386 gives each sample of a lossy picture exactly, its filters too (§15), and RFC 9649 §2.5 leaves to the reader how the samples become red, green and blue.

**What the others do.** Seen on Jan 2 2027 in Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413, each file in a page, and with Wuffs' program `nia` at the commit of `wuffs-images`, which gives Wuffs' published sum for each WebP file of the two lists. `dwebp` and the three browsers have libwebp, so together they are one witness and not four.

| Files | `dwebp` | The browsers | Wuffs, where a pixel is opaque |
|---|---|---|---|
| `lossy_q0_f100`, `segment01`, `segment02`, `segment03` | our picture | our picture in all three | 17, 105, 741 and 3,712 pixels are others, by up to 2, 2, 30 and 21 |
| `flip`, `large`, `bryce` | nothing published | our picture in all three | 848, 4,509 and 239,116 pixels are others, by up to 3, 3 and 11 |
| `lossy_alpha1`, `lossy_alpha2`, `lossy_alpha3` | our picture | the same alpha, and the same colors where a pixel is opaque, in all three. Where a pixel is half clear, Firefox has ours as a canvas keeps them, and Chromium and WebKit have other colors for 2,934 of 4,877, 2,706 of 4,639 and 1,181 of 2,557 of them | 453, 2,353 and 2,930 pixels are others, by up to 12, 32 and 7 |
| `test2` | nothing published | as for the three above, with other colors for 1,010 of 1,444 half clear pixels in Chromium and WebKit | none; 4 half clear pixels are others |
| `webp-color-profile-crash` | nothing published | our picture in WebKit, and other colors in Chromium and Firefox. Without its color profile all three show our picture: our profile of a browser doesn't use one of a WebP file yet | 7,635 pixels are others, by up to 4 |
| `truncated` | nothing published. Built from libwebp 1.6.0 it ends with `NOT_ENOUGH_DATA` in the third row of macroblocks, where the coefficients' data end | clear everywhere in all three, where ours has 946 opaque pixels from row 185 on | the same 946 pixels are opaque, with other colors |
| `invalid_vp8_vp8x` | nothing published | refused by all three, and here too: a second `VP8X` chunk stands behind the image | a picture |

**What this library does.** Its lossy pictures are those of `dwebp` for each of the 96 files that have its sum. The sums of Wuffs for these 14 files are left as they are.

**Where the data of `truncated.webp` end.** RFC 6386 has the source of a decoder, which counts where its prose says something else (§1), and its `bool_get` goes on with zeros for bits behind the end of the data. So does this library by the text. libwebp ends with an error there, and the browsers, which have it, show none of what would come. Our profile of a browser goes on with zeros too, which is wrong, and so is that it leaves out the color profile of `webp-color-profile-crash.webp`: `webp_pictures_match_profile` of spec 066, FR4 stands for both.
