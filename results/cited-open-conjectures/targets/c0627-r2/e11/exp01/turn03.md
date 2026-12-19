REPORT:
No counterexample. For \(q=9,\ k=r=5\), **all 5,287 affinely spanning ten-column ternary classes passed**: after doubling each column, every target in \(\mathbb F_3^5\) occurs as the sum of exactly ten of the twenty indexed packet labels. The minimum target count across all classes was exactly **1**. Each class’s counts summed to \(\binom{20}{10}=184{,}756\).

For thirteen support points of maximum multiplicity seven and total length 85, the computation gives an **exact criterion for when some twenty-packet allocation covers all 243 targets**. Let \(H\) be the affine span modulo three of the points of multiplicity at least six. Coverage is possible if and only if:

- \(\dim H=5\); or
- \(\dim H=4\) and at least two support points outside \(H\) have multiplicity at least three.

In the second case, reserve two packets at each of nine heavy points spanning \(H\), and one at each of two outsiders. All **142,560** normalized tests passed: 880 nine-column classes times 162 relative outsider placements. Conversely, the total deficit from seven is six, so at most three points are nonheavy, each supplying at most one packet. After translating \(H\) to a linear space, those packets give at most \(2^3=8\) quotient sums, insufficient in codimension at least two. In codimension one, a single usable outsider gives only two of the three quotient values. No reallocation can fix these misses.

Every pass certifies \(N_{45}>0\) for **every lift**. After reserving twenty packets, set aside three remaining equal triples. Among the other sixteen terms, tagging thirteen in \(C_3^6\) gives a projected zero sum of length 3, 6, 9, or 12. If its length is three, repeat on the remaining thirteen and take the union. The resulting length is 6, 9, 12, or 15; the set-aside triples pad it to 15. Ten reserved packets then cancel its lifted sum and supply the remaining 30 terms.

The criterion is sharp **as a screen**, not as a zero-sum obstruction. For example, take multiplicity seven at \(0,\pm e_1,\pm e_2,\pm e_3,\pm e_4,e_1+e_2\) in \(C_9^5\), and five at \(e_1+e_3,e_2+e_3,e_5\). No allocation covered more than **162** targets, yet three zeros and all seven copies of each of \(\pm e_1,\pm e_2,\pm e_3\) give \(\binom73=35\) indexed 45-term zero sums. The packet hypothesis closes exactly the full-coverage cases above; its misses are not counterexamples to Conjecture 1.1.
