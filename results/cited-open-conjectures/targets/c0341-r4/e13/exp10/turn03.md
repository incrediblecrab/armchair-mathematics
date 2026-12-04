REPORT:

**No counterexample: every alignment triple admits an \((11:5)\)-coloring.** This excludes all \(312^3=30{,}371{,}328\) labeled triples, or \(5{,}061{,}992\) up to wheel symmetry. The obstruction to mapping the wheel to \(C_{11}\) does not obstruct the required fractional coloring.

The certificate uses one fixed wheel coloring. In decimal 11-bit masks, its three spokes read outward are `(31,1984,62,1921,124)`, `(31,1888,155,1636,403)`, and `(31,1504,542,481,1550)`. The four interior masks on each successive rim path are `(1922,124,1411,620)`, `(1640,405,1610,433)`, and `(496,1547,372,1667)`. For all \(3\cdot12\cdot26=936\) wheel-face, disk-face, and alignment choices, the computation extended these fixed masks over \(H\) and checked five bits at every vertex and disjoint masks on every edge. Since the three extensions agree on the wheel and have private interiors, they combine independently.

Every resulting graph is simple and planar, with 190 vertices, 222 edges, and **global odd girth 13**. The parity-double-cover distances between disk boundary vertices agree with those on the boundary cycle for both parities. Thus an excursion through a disk cannot shorten an odd closed walk relative to the wheel; both \(H\) and the wheel have odd girth 13.

Weighting each vertex by the number of disks containing it gives \(W=204\). The 6,252 exact conditional prices—521 independent boundary masks on each of 12 faces—gave **\(A=93\) for every triple**. Each disk contributes at most 31, and for every triple nine wheel color classes extend to independent sets attaining all three maxima at once. Hence \(5W-11A=-3\): these weights give the lower bound \(68/31\), not a violation. The hypothesis is ruled out for this entire family; the general conjecture is not settled.
