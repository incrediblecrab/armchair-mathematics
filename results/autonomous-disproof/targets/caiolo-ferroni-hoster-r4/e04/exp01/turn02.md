REPORT:

**No counterexample exists in the proposed mixed-circuit family in ranks 9–16.** The exact computation covers every ground-set size and every realizable histogram in those ranks. It also covers some unrealizable histograms, because the certificate uses only a necessary packing inequality. The hypothesis is therefore ruled out in the starting rank range; higher ranks and Conjecture 7.3 in general remain open.

Let \(d=\lfloor(r-1)/2\rfloor\). For each rank, the following rational numbers separate the roots of **every** gamma polynomial \(G\) in the family. Together with \(-\infty\) and \(0\), they define \(d\) intervals, each containing exactly one root.

| Rank | Common separators, in increasing order | Nonzero Newton coefficients checked |
|---:|---|---:|
| 9 | \(-2,-1/4,-1/32\) | 109 |
| 10 | \(-1,-1/8,-1/61\) | 136 |
| 11 | \(-3,-1/2,-1/14,-1/64\) | 166 |
| 12 | \(-1,-1/4,-1/16,-1/128\) | 199 |
| 13 | \(-5,-1/2,-1/7,-1/32,-1/256\) | 235 |
| 14 | \(-1,-1/3,-1/8,-1/32,-1/256\) | 274 |
| 15 | \(-6,-1,-1/4,-1/16,-1/64,-1/652\) | 316 |
| 16 | \(-2,-1/2,-1/7,-1/16,-1/64,-1/1015\) | 361 |

**Why the certificate covers all histograms.** Write \(G=G_0+\sum_c m_c\Delta_c\), where \(G_0\) is uniform and \(\Delta_c\) is the single-circuit correction. These corrections were computed from Propositions 4.6–4.7 by grouping proper flats by their lower intervals. A proper flat containing an exceptional circuit \(C\) and \(j\) other elements has lower interval \(\mathrm L(U_{c-1,c}\oplus U_{j,j})\). The union bound prevents a second circuit from affecting that interval. Thus the corrections add, and \(\deg_n\Delta_c\le r-c\).

Put \(B=\binom n{r-1}\). A circuit of size \(c\) has at most one element missing from exactly
\[
w_c=\binom{n-c}{r-1-c}+c\binom{n-c}{r-c}
\]
of the \((r-1)\)-sets. No such set can count for two circuits: their union would have size at most \(r+1\). Hence \(\sum_c m_cw_c\le B\), so \(G\) is a convex combination of \(G_0\) and the polynomials \(V_c/w_c\), where \(V_c=w_cG_0+B\Delta_c\).

For each rank, \(G_0\) and all \(V_c\) were expanded in the basis \(\binom{n-r-2}{i}\) by exact forward differences at \(n=r+2\). The degree bounds are \(r-1\) and \(2r-1-c\), respectively. Every nonzero coefficient polynomial in the table had positive leading and constant coefficients and strictly alternating signs at the listed separators, starting with \((-1)^{d-1}\). The order-zero terms were nonzero. These integer sign checks persist for every \(n\ge r+2\), since the binomial weights are nonnegative. For \(n<r+2\), two exceptional circuits cannot satisfy the union bound at all.

The sample search screened 2,913 distinct rank/ground-size/histogram cases; all 377 selected for direct square-free Sturm counting had variations \((d,0)\) at \((-\infty,0)\). The separator certificate is stronger: throughout the stated family, each of the \(d\) negative gamma roots lifts to two distinct negative reciprocal roots of \(H^*\), with one additional root at \(-1\) exactly when \(r\) is even.
