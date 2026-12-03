REPORT:

No counterexample. At \((30,2,4)\), all 24 exchanges—eight parity patterns for each of the three layouts—had exact maximum gain **zero**. In each product–packet union, the original product was the **unique** maximizer: no exchange retaining even one packet-only set tied it.

Katona’s formula gave a unique best product split, \(8+22\), of size \(P=93\cdot1{,}097{,}790=102{,}094{,}470\). Its exact pairwise minima were 2 common ones and 4 common zeros. Packets with an even number of odd-parity triples also attained minima \((2,4)\); those with an odd number had the stronger minima \((3,5)\) but were smaller.

**Certificate.** Packet-only weight ranged from \(3{,}387{,}005\) to \(13{,}752{,}123\). In every case, a verified integer flow on the profile conflict graph saturated that entire weight. The largest source side of a minimum cut contained **no** packet-only profile, ruling out nonempty ties. This also covers partial profiles: averaging any deletion cover over permutations of \(L\) and \(R\) gives a fractional profile cover of the same weight. The bipartite cover polytope is integral, so its unique minimum integral cover is also its unique fractional optimum.

Verified flow SHA-256: `9b1b199fa55d8b11c399d85919371ae650d29cffb085353dba1592a838f12904`.

This rules out the specified three-parity exchanges. It does not settle the unrestricted maximum at \(n=30\) or the general conjecture.
