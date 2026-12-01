REPORT:

**No counterexample exists in the H1 window.** For every simple rank-three matroid \(N\) on \(17\le n\le24\) points with a line of size \(n-s\), \(3\le s\le6\), the dual Chow polynomial \(H^*_{N^*}\) has **\(n-4\) distinct, strictly negative zeros**. This rules out H1 as a source of counterexamples and supports Conjecture 7.3 without settling it.

The outside-pair packing DP gave exactly **5, 12, 30, and 74** realizable line-size histograms for \(s=3,4,5,6\), respectively. These are abstract matroids, not pair-budget relaxations: intersecting marked cliques can be assigned different long-line points because each meets at most nine others and at least eleven anchors are available. Filling uncovered pairs with two-point lines completes the construction. I computed the single-line corrections by exact flat recursion and combined them by rank-sequence additivity. The 121 histograms gave 121 distinct gamma polynomials at each \(n\), **968 in total**.

**Exact root certificate.** Write \(H^*_{N^*}(x)=(1+x)^{n-4}G(x/(1+x)^2)\) and \(d=\lfloor(n-4)/2\rfloor\). For each row below, \(G(-y)\) starts positive at \(y=0\), then alternates strictly in sign at the listed \(y=2^e\) and at \(+\infty\). The same cuts work for **all four** values of \(s\).

| \(n\) | Interior cut exponents \(e\), in order |
|---:|:---|
| 17 | −11, −6, −4, −2, 0 |
| 18 | −12, −7, −4, −3, −1, 2 |
| 19 | −12, −7, −5, −3, −1, 1 |
| 20 | −13, −8, −5, −3, −2, 0, 2 |
| 21 | −14, −9, −6, −4, −2, −1, 1 |
| 22 | −15, −9, −6, −4, −3, −2, 0, 3 |
| 23 | −16, −10, −7, −5, −3, −2, −1, 1 |
| 24 | −16, −10, −7, −5, −4, −2, −1, 0, 3 |

All **8,712** sign checks, including constant and leading coefficients, were strict. The \(d\) sign changes exhaust the degree of \(G\). Each negative gamma root gives two distinct negative reciprocal zeros of \(H^*\); for odd \(n\), the remaining zero is \(-1\).

Several shorter lines did **not** come closest to breaking separation. At every \(n\), the largest proportional loss against the corresponding single-long-line polynomial occurred for \(s=6\) with **one additional seven-point line**. Even the worst case, at \(n=17\) in the leading gamma coefficient, retained exactly \(64878140636/77326015941>5/6\) of the baseline margin.
