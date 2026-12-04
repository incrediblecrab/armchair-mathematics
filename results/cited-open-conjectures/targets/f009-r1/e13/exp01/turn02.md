REPORT:

**No counterexample occurs in this family.** Of the 10 invariant binary cycle codes, five retain the degree-two reflection-sign multiplicity \(-1\), but each fails the whole-stabilizer condition on two face orbits. The other five pass every required face and have effective \(\varphi[t]\) in every degree. The smallest repair changes the failing multiplicity from \(-1\) to \(6\).

Number the edge \(L_iR_{i+s}\) by \(3i+s\), with rotation \(i\mapsto i+1\) and reflection interchanging \(L_i\) with \(R_{-i}\). For a cycle mask \(p\), let \(q(p)\) be the parity of its shift-1 edge count plus twice the parity of its shift-2 edge count. Closing subspaces under group orbits gave exactly five codes contained in the rotation-fixed space and five codes \(W=q^{-1}(Q)\) in the full cycle space.

**Face test.** Unions of the 13 perfect matchings gave \(20,20,11,3,1\) face orbits in dimensions \(2,3,4,5,6\), respectively. On each representative I tested all 81 distinct sums of two matchings for support containment, code membership, and invariance under the *entire* stabilizer. One square explains why all five rotation-fixed codes fail: its edge-support mask is \(15262\), its matching vertices are \(6284,6290,8972,8978\), and its only possible stabilizer-fixed parity masks are \(15232\) and \(15262\). Neither is rotation-fixed. All five preimage codes passed all 55 orbits.

**Exact multiplicities for the passing codes.** Each entry is \((\mathrm{trivial},\mathrm{reflection\ sign},\mathrm{each\ of\ the\ two\ 2D\ irreducibles})\). In every row \(\varphi_0=1\) and \(\varphi_i=0\) for \(i\ge6\).

| \(Q\) | \(\varphi_1\) | \(\varphi_2\) | \(\varphi_3\) | \(\varphi_4\) | \(\varphi_5\) |
|---|---|---|---|---|---|
| \(\{0\}\) | (6,0,5) | (20,6,25) | (25,10,34) | (11,4,14) | (1,0,1) |
| \(\{0,1\}\) or \(\{0,3\}\) | (9,0,7) | (40,13,51) | (55,22,75) | (21,5,24) | (2,0,1) |
| \(\{0,2\}\) | (11,1,10) | (40,13,51) | (50,19,67) | (23,7,28) | (3,0,2) |
| \(\{0,1,2,3\}\) | (17,1,14) | (80,27,103) | (110,43,149) | (43,9,48) | (5,0,2) |

For the original lattice, the fixed counts \((E_m,R_m,S_m)\) at \(m=1,2\) are \((13,3,5),(81,6,19)\), giving \(\varphi_2\)-traces \((11,1,5)\) and sign multiplicity \((11+4-25)/10=-1\). For the smallest repair \(W=\ker q\), the counts become \((33,3,9),(336,6,40)\), giving traces \((126,1,14)\) and multiplicity \((126+4-70)/10=6\).

The table is not just a finite-degree screen. The rotation-fixed slice is the lattice triangle spanned by the three constant-shift matchings. The reflection-fixed slice has dimension four and denominator dividing two, so its counts through \(m=9\) determine \((1-t^2)^5\sum_m S_mt^m\) exactly. In every passing case this numerator was divisible by \((1+t)^3\), giving the polynomial reflection trace used above. Thus the binary half-lattice repair is exhausted; this does not settle Corollary 7.10 outside the family.
