REPORT:

No counterexample found. For two compatible diagonals \(U,V\) that cross at least two common seed diagonals and each have a private tail, the evidence favors seed independence. **Internal support gaps are ruled out for this family in ranks \(5\)–\(11\), at arbitrary powers.** Log-concavity passed the finite searches below, but is not proved in that generality.

| Rank | Exhaustive coverage for \(U^dV^e\), \(d,e\ge1\) | Nonempty slices | Positive consecutive triples |
|---|---|---:|---:|
| \(A_5\) | All 448 labelled seed–pair cases, \(d+e\le12\) | 11,377,784 | 3,183,356 |
| \(A_7\) | All 34,990 cases through degree 3; all 4,900 with kernel supported on the crossed diagonals through degree 6 | 52,855,879 | 8,908,799 |
| \(A_9\) | All 62,496 cases with kernel supported on the crossed diagonals, through degree 4 | 346,292,158 | 27,221,352 |

Slice and triple counts are for symmetry-reduced products. Every listed slice had interval support, and every positive triple satisfied \(C^2>LR\). In \(A_9\), **476,301** triples had multiple total crossing-count vectors contributing to *each* of \(L,C,R\); their largest \(LR/C^2\) was \(1/2\). Higher-power sampling across \(A_5\)–\(A_{11}\) checked another 6,420 complete slices, including 4,493 sampled at a private-tail count bound. Forcing opposite allocations at the two ends of the overlap, with powers up to \((32,32)\), also produced no failure.

**Rebuildable multifiber case.** In the ordered octagon seed \((p_{02},p_{06},p_{25},p_{26},p_{35})\), take \(M=p_{14}^4p_{47}^{13}\) and fix the exponent vector to \((-4,-9,q,-4,-17)\). At \(q=-3,-2,-1\), the coefficients are
\[
(43\,758\,000,\ 54\,116\,712,\ 54\,943\,694).
\]
Each coefficient sums five distinct total-height contributions. Independent Ptolemy expansion gives the same triple and \(C^2-LR=524\,392\,355\,638\,944>0\). In fact this particular seed and pair pass **for all** \(d,e\): writing \(m=d+e\), the third-coordinate row at \((A-d,B-e,q,W+t-m,t-m)\), where \(A+B+W=m\), has generating polynomial
\[
z^{B-m}\binom{m-W}{B}(1+z)^{m-t}
\sum_i\binom di\binom e{W-i}\binom{A+W-i}{t}z^i .
\]
The summand’s positive successive ratio is nonincreasing, its support is an interval, and convolution with the binomial coefficients preserves both properties. The alternating grading makes every other coordinate slice a singleton or empty.

The broader **gaplessness** certificate is separate from the coefficient tests. Eliminating the \(U/V\) split along the common path gives integer difference constraints. Across all **60,792,497** eligible labelled seed–pair cases in ranks \(5\)–\(11\), the transverse exchange-matrix minor was unimodular, and in odd rank every resulting bound had kernel-parameter coefficient \(0\) or \(\pm1\). Eliminating that parameter therefore introduces no rounding holes in the slice index. This rules out gaps, **not** a dip among positive coefficients. Such a dip remains possible outside the certified cases, but the tested overlap-and-tail mechanism looks unpromising as a route to disproving the conjecture.
