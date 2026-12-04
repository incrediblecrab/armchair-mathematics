REPORT:
**The planar-witness hypothesis is false. The graph that refutes it is not a counterexample to Conjecture 1.4:** its exact unrestricted deficit is \(D^*=0\), and it has **2,209,961,304** zero-deficit maps to four labeled colors.

**Rebuild the disk.** Take the rim cycle \(0,1,\ldots,21,0\). Starting at 0, split its edges into consecutive runs of lengths \((4,3,4,4,4,3)\). Join every vertex of each run, including both endpoints, to its respective hub in \((22,23,24,22,25,26)\). Add the two hub triangles \((22,23,24)\) and \((22,25,26)\), and no other edges. This gives 27 vertices, 56 edges, a chordless rim, and 30 bounded triangular faces. Coning the rim gives a planar triangulation with exactly 52 triangles, all facial, so the disk has no separating triangle.

**Exact obstruction.** The 16 degree-three rim vertices force their entire neighborhoods as witness triples. Their cliques have 44 distinct edges. The remaining rim vertices, in order \(0,4,7,11,15,19\), each have four possible triples. Starting with the forced edges, I added each possible triple at the next vertex and discarded a branch only when its clique union was nonplanar. The numbers of planar prefixes, including the empty prefix, were
\[
1,\ 4,\ 7,\ 28,\ 4,\ 7,\ \mathbf{0}.
\]
Thus all \(4^6=4096\) assignments fail **before any hub chooses a triple**. This tested abstract planarity, not preservation of the disk embedding. An independent check covered all 4096 assignments with verified \(K_{3,3}\) subdivisions. Omitting any one rim demand admits a planar union for the other 21 rim demands.

**Certificate for the paper’s condition.** In vertex order \(0,\ldots,26\), use `120023001100110011000131332`. Vertices 22 and 25 each see four colors in their original open neighborhoods; every other vertex sees exactly three. This map alone certifies \(D^*=0\).

All 1,500 distinct sampled order-19 no-flip-cover disks admitted planar witnesses. Order 27 was the smallest obstruction found, not a proven global minimum. The evidence favors Conjecture 1.4; what fails is the proposed planar certificate, not the coloring condition.
