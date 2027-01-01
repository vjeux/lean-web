# Two corrections of Curve25519's base point give each other's value

**Clause**: RFC 7748, 4.1, V(P), with its erratum 4730 (verified); SP 800-186, 3.2.2.1, G_v, with the first line of NIST's table of corrections.

**What the texts say.** The base point has u = 9, and its v is one of two numbers, the one the negative of the other:

- RFC 7748 prints 14781619447589544791020593568409986887264606134616475288964881837755586237401, and erratum 4730 puts 43114425171068552920764898935933967039370386198203806730763910166200978582548 in its place, "so that it matches up" with edwards25519.
- SP 800-186 prints 43114425171068552920764898935933967039370386198203806730763910166200978582548, and the correction says that it "should actually be the negative of this point", the other one.

**The problem.** Each correction asks for what the other text has. Which one goes to the base point of edwards25519 depends on the square root of -486664 in the map (sqrt(-486664)*u/v, (u-1)/(u+1)). RFC 7748 doesn't say which root it means; SP 800-186, B.1 has the number, 51042569399160536130206135233146329284152202253034631822681833788666877215207, and with that it is the smaller v, which the correction gives.

**What programs do.** X25519 never uses v, so that no answer of a program depends on it.

**What the library does.** `Crypto.Ec.Sp800186.curve25519` has the corrected number, and the maps take the root as an argument. The test `maps_of_rfc7748` (`Crypto.Test.Parameters`) has both pairs: the smaller v with SP 800-186's root, and the larger one with the other root.

**Known elsewhere.** Both lists of corrections are those of Dec 28 2026, and neither names the other. It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
