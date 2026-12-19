REPORT:
No counterexample. **Through rank eight, the proposed two-witness search is ruled out without a partition-size cutoff.** If the only base tableaux are \(A-U,A,A+U\), then no independent \(V\) can make both \(MA-V\) and \(MA+V\) feasible at any scale \(M\). This holds for arbitrary integral moves, not just rectangles or sums of two rectangles.

| Rank | Rectangular marks excluded by two-sided test | Nonrectangular pivot classes excluded by two-sided test | Pivot classes excluded by one-sided test, all marks |
|---:|---:|---:|---:|
| 5 | 15/15 | 6/6 | 6/6 |
| 6 | 35/35 | 10/10 | 10/10 |
| 7 | 70/70 | 15/15 | 14/15 |
| 8 | 126/126 | 21/21 | 0/21 |

The computation used LR row-multiplicity arrays. If \(s\) is the midpoint slack vector and \(Dh\) the slack change of a margin-preserving displacement, then \(A+h\) is feasible exactly when \(s+Dh\ge0\). A reversible direction must annihilate every zero slack. A second independent reversible direction would therefore give nullity at least two modulo 2 on those rows. The exact SAT search excluded this necessary condition while requiring every feasible nonzero integral displacement to be \(\pm U\). Slack thresholds stopped at **four or more**, not at an upper bound of four.

Thus the smallest face containing the midpoint is one-dimensional through rank eight. **Through rank six, the entire fiber is a segment:** even a one-sided off-line tangent was excluded, so stretching polynomiality forces \(H(M)=2M+1\). At ranks seven and eight, a two-dimensional fiber would also obey the conjecture: all three base points lie on the same edge, so Ehrhart reciprocity gives \(H(-1)=0\); together with \(H(0)=1\) and \(H(1)=3\), this forces \(H(M)=\binom{M+2}{2}\).

The evidence favors the conjecture for collinear triples. The unresolved route in ranks seven and eight is **one-sided growth in dimension at least three**. The unfinished pivot classes are search cutoffs, not candidate counterexamples.
