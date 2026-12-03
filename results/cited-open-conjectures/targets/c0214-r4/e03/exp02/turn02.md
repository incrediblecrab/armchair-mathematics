REPORT:

**None of the 18 rectangle-bridge shapes is a counterexample.** All 621 positive-degree coefficients across their filling polynomials are strictly positive; all constant terms are zero. Making the bridge cell \(y\) nonmaximal lowers the linear coefficient in seven of the nine pairs, leaves it unchanged at \((3,3)\), and raises it at \((4,3)\). It never changes the sign.

| \(h\) | \(w\) | \([t]P\), \(C=(8,6,4,3,1)\) | \([t]P\), \(C=(8,7,4,3,1)\) |
|---:|---:|---:|---:|
| 2 | 3 | 29/180180 | 283/1763580 |
| 2 | 6 | 183/6466460 | 233/8314020 |
| 2 | 9 | 159/22881320 | 7057/1029659400 |
| 3 | 3 | 623/8314020 | 623/8314020 |
| 3 | 6 | 431/38798760 | 757/68643960 |
| 3 | 9 | 809/343219800 | 10391/4461857400 |
| 4 | 3 | 619/16628040 | 79/2116296 |
| 4 | 6 | 449/95611230 | 4/855855 |
| 4 | 9 | 1451/1673196525 | 1567/1825305300 |

For each \(n\)-cell shape, I counted **allowed** fillings by summing \(\#A(x=s)\,\#B(y\ge s)\) over \(s\), using ideal chains for both marked-cell counts. From \(c_k=\Delta^kP(0)\), I expanded \(P(t)=\sum_{k=0}^n c_k\binom tk\) in the monomial basis using exact integer arithmetic after scaling by \(n!\). The rectangle totals matched MacMahon’s product, and the glued counts at \(t=2,3\) matched an independent count by nested strict partitions.

For either core, increasing either rectangle dimension with the other fixed lowered the linear coefficient throughout the grid. The proposed sign-change mechanism is ruled out on this grid; the result supports, but does not prove, the conjecture.
