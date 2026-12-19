REPORT: No counterexample exists in the tested region of \(AG(3,2)\): for integral combinatorially nef heights with every plane height at most \(a-3\), the computation excludes \(V\ge1\) and \(P=-\chi_M([L_D^{-1}])\le-1\) **at all heights**, not just through a cutoff. This packing obstruction is exhausted for that region; it does not settle the conjecture for other matroids.

There were **322 affine orbits of packing vertices**, of which 275 had positive point slack. They gave 837 possible integral offset slices. Ordering the orbits and requiring all earlier packings to pass their floor inequalities reduced this to **17 slices in nine orbits**, using exactly checked rational LP duals. Here a flat is encoded by the mask \(\sum_{p\in F}2^p\), with points numbered \(0,\ldots,7\) in binary.

| Denominator \(q\) | Positive packing support | Remaining \(k\) |
|---:|---|---|
| 1 | empty | 4, 5 |
| 1 | 192 | 3, 4 |
| 1 | 40, 192 | 0, 1, 2 |
| 1 | 12, 240 | 0, 1 |
| 1 | 20, 72, 160 | 0, 1 |
| 2 | 40, 204, 240 | 3, 4 |
| 2 | 60, 204, 240 | 2 |
| 2 | 24, 96, 160, 192 | 3, 4 |
| 3 | 105, 170, 204, 240 | 5 |

The numerators are one except for mask 24, whose numerator is two. The denominator-three slice had the certified bound \(7\le a\le15\): 31 sorted plane quadruples reduced to 200 edge profiles, all with \(P\ge0\). For the two-skew-line first obstruction at \(k=2\), there were 1,693 integer-parameter intervals allowing \(P<0\) after the volume bound; **all 1,693** had rational infeasibility certificates.

The hardest slice was \(a=b_{12}+c_{240}+1\). Its fixed-height searches timed out and are **not** counted as exclusions. The all-height exclusion instead used deletion of points 0 and 1. The 13 lost line coefficients and three extra fiber coefficients are all \(0\) or \(1\), so omitting such blowups preserves the inverse Euler characteristic. They cannot simply all be omitted: a diagonal on the deletion can have degree \(-1\). Testing which fibers and diagonals must be retained ruled out **every incompatible choice**, with 101 exact dual exclusions. The retained centers lift over \(\mathbb Z_{(2)}\); the incidence and degree checks ensure that the resulting divisor stays big and nef. Characteristic-zero vanishing then gives \(P\ge0\) without bounding \(a\).

**Sharp boundary check.** Let \(Y_T=\alpha-\sum_{T\subseteq F\subsetneq E}x_F\), summing over flats, and take \(D_k=5Y_{\{3,5\}}+5Y_{\{6,7\}}+k\alpha\). All 297 strict intervals have nef witnesses, and the maximum plane height is 5. The rank-four formulas and an independent computation on the graph of the two skew-line pencils agree:

| \(k\) | \(a\) | \(V\) | \(P\) |
|---:|---:|---:|---:|
| 0 | 10 | 0 | \(-16\) |
| 1 | 11 | 181 | 0 |
| 2 | 12 | 428 | 25 |

Thus the negative score is genuine, but it occurs at zero volume. Adding one \(\alpha\) makes the divisor big and brings the signed Euler characteristic exactly to zero.
