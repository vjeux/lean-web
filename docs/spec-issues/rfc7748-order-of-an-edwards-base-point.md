# The base point of an Edwards curve has twice the order that is printed

**Clause**: RFC 7748, 4.2, the Edwards curve "to which Curve448 is birationally equivalent", x^2 + y^2 = 1 + d*x^2*y^2 with d = 611975850744529176160423220965553317543219696871016626328968936415087860042636474891785599283666020414768678979989378147065462815545017.

**What the text says.** The curve has a base point P with its two coordinates, and

> order 2^446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d

which is the prime order n of Curve448's base point, too. The map from there is

> (x, y) = (sqrt(156324)*u/v, (1+u)/(1-u))

**The problem.** P is on the curve, and it is where the map takes Curve448's base point. But [n]P is (0, -1) and not the neutral point (0, 1), so that P has the order 2n. The map takes the point at infinity to (0, -1), which has the order 2: sums come to sums only up to that point, and so a point of odd order comes to one of twice its order. P + (0, -1) = (-x, -y) has the order n.

**What programs do.** Nobody is known to compute on this curve: Ed448 (RFC 8032, 5.2) is on edwards448, the other curve of the same section, whose base point has the order n, and to which the section has a 4-isogeny.

**What the library does.** `Crypto.Ec.toEdwardsOf448` and `ofEdwardsOf448` are the maps as they stand, and the test `maps_of_rfc7748` (`Crypto.Test.Parameters`) shows [n]P = (0, -1), and that P + (0, -1) is a public key. No operation takes the printed order for P's.

**Known elsewhere.** No erratum of the RFC is about it (the list of Dec 28 2026). It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
