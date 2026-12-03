REPORT:

The shifted-octahedral-disk hypothesis is **ruled out**. One fixed \((7:3)\)-coloring of \(H_3\) extends to every eligible choice of disks on all four faces simultaneously. All \(572{,}988^4=107{,}790{,}902{,}163{,}856{,}295{,}444{,}736\) labeled four-face choices have odd girth exactly 9 and \(\chi_f\le 7/3\).

| Cyclic mark gaps | Mark triples per face | Eligible disks out of \(4^9\) | Disk / boundary-orbit extensions verified |
|---|---:|---:|---:|
| \((3,3,3)\) | 3 | 29,902 | \(29{,}902\times5=149{,}510\) |
| \((2,3,4)\), including reflections | 18 | 26,849 | \(26{,}849\times5=134{,}245\) |

**Center certificate.** Put \(S_i=\{1+((3i+j)\bmod 7):j=0,1,2\}\). Orient the two length-7 diagonal paths arbitrarily. At positions \(i=0,\ldots,7\), assign \(S_i\) on the first path and \(S_{i+1}\) on the second. Consecutive sets are disjoint; the square alternates \(S_0,S_1\). The seven color classes therefore give independent sets of unit mass, total mass 7 and marginal 3 at every vertex.

**Disk certificate.** Label the marks \(0,1,2\) and their opposite octahedron vertices \(3,4,5\), respectively. On each nonboundary edge, digit \(r\in\{0,1,2,3\}\) specifies paths of lengths \(8-2r\) and \(1+2r\). For each eligible digit word and **every** rim-compatible boundary orbit, the computation found three interior 3-sets whose endpoint overlaps on each such edge satisfy \(r-1\le |S_u\cap S_v|\le r\). It independently verified both path lengths by Boolean powers of the disjointness matrix on the 35 three-subsets of \([7]\). A witness is reproducible by fixing the center’s three marked sets and taking the first interior triple in bitmask order satisfying those nine inequalities. Using the actual marked sets matches all eight boundary membership masses, not just the vertex marginals. The four witnesses consequently extend the *same* center coloring.

**Full-gluing odd girth.** Exact parity distances in every eligible disk showed that for marks separated by a rim arc of length \(d\), the shortest walks of the two parities have lengths \(d\) and \(9-d\). Thus any excursion through new disk edges in a putative odd cycle shorter than 9 can be replaced by a no-longer rim walk of the same parity. A returning excursion of length below 9 must be even and can be deleted. This would leave an odd closed walk shorter than 9 in \(H_3\), which has none; its original 9-cycles remain.

There is no candidate counterexample in this family: the explicit coloring implies \(3w(V)\le 7\alpha_w\) for every nonnegative weight vector. This exclusion does not settle the conjecture outside the tested family.
