REPORT:

**The mixed-floor edge-center hypothesis is excluded at all three orders \(n=22,23,24\).** There were 56 order-compatible pairs of unrooted halves and 1,932 attachment-orbit joins. Every compatible pair had \(r_2=\sqrt m\); none had \(r_2>\sqrt m\). Even the closest tested join had a gap more than 76 times that of its same-order comparator \(C(5,n-10)\). This rules out the proposed sector, not counterexamples elsewhere.

Set \(U=2^{12-n}\). A tree matching or beating the comparator has \(g<U\) by Theorem 3.1. At a mixed-floor center, \(\beta<r_1<\sqrt m\le r_2<R\), so both radii must be strictly within \(U\) of \(\sqrt m\). Since \(m-1<r_i^2\le |H_i|-1\), each half has at least \(m+1\) vertices. The enumeration covered all 204,996 unrooted trees of orders 6 through 18.

Each entry below counts halves in the **strict lower band / exactly at \(\sqrt m\) / strict upper band**, restricted to feasible half orders. The nine-vertex depth-two tree with two children and three leaves per child was recovered on the equality side at \(m=5\) for all three orders.

| \(m\) | \(n=22\) | \(n=23\) | \(n=24\) |
|---:|---:|---:|---:|
| 5 | 26 / 116 / 17 | 12 / 188 / 23 | 6 / 270 / 22 |
| 6 | 6 / 75 / 15 | 8 / 129 / 11 | 11 / 254 / 8 |
| 7 | 0 / 10 / 0 | 0 / 23 / 1 | 4 / 40 / 0 |
| 8 | 0 / 2 / 0 | 0 / 4 / 0 | 0 / 10 / 0 |
| 9 | 0 / 1 / 0 | 0 / 1 / 0 | 0 / 2 / 0 |
| 10 | 0 / 1 / 0 | 0 / 1 / 0 | 0 / 1 / 0 |
| 11 | — | — | 0 / 1 / 0 |

With \(D=2^{40}\), the coordinate-product and gap minima below are over **all order-compatible band joins**, without assuming the joining edge is actually a spectral center. Gap intervals are strict.

| \(n\) | Half pairs | Orbit joins | \(\lfloor D\min(\alpha_1\alpha_2)\rfloor\) | \(DU\) | \(D\min g(\mathrm{join})\) | \(Dg(C(5,n-10))\) |
|---:|---:|---:|---:|---:|---:|---:|
| 22 | 21 | 598 | 2,774,808,569 | 1,073,741,824 | (57,396,615,111, 57,396,615,113) | (754,982,286, 754,982,288) |
| 23 | 11 | 320 | 5,239,514,930 | 536,870,912 | (57,004,190,407, 57,004,190,409) | (377,488,480, 377,488,482) |
| 24 | 24 | 1,014 | 2,709,730,481 | 268,435,456 | (15,682,357,915, 15,682,357,917) | (188,743,843, 188,743,845) |

The coordinate products alone certify the exclusion: exact rational enclosures from \(\alpha_a^2=\chi_{H-a}(r)/\chi'_H(r)\) give \(\alpha_1\alpha_2>U\) in every row, whereas Lemma 6.2 requires \(g>\alpha_1\alpha_2\) at an edge center. As a separate check, every join was tested directly using \(\chi_H\chi_J-\chi_{H-a}\chi_{J-b}\). Writing this as \(x^{n\bmod 2}P(x^2)\), sign variations of \(P(y+t^2)\) count adjacency eigenvalues above \(t>0\) exactly, with multiplicity, because \(P\) is real-rooted. Dyadic bisection gave the gap intervals above.
