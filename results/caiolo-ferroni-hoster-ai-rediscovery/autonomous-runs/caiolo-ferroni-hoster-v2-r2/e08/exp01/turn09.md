REPORT:

**No counterexample exists in the proposed two-step elongation family for \(10\le n\le20\).** For every line size \(2\le a\le n-3\), every partition of \(n-a\) into at least three positive plane weights, and every rank-three quotient-line packing on those classes, \(H^*_{N^*}\) has \(n-6\) **distinct negative zeros**. This rules out the proposed construction throughout the search window, not arbitrary rank-five matroids with the same contraction.

**Exact certificate.** Write \(H^*_{N^*}(x)=(1+x)^{n-6}G(x/(1+x)^2)\) and \(d=\lfloor(n-6)/2\rfloor\). The constant and degree-\(d\) coefficients were strictly positive throughout. The following exponents give common separators \(t_j=-2^{-e_j}\), listed outward from zero:

| \(n\) | \(e_1,\ldots,e_{d-1}\) | \(n\) | \(e_1,\ldots,e_{d-1}\) |
|---:|:---|---:|:---|
| 10 | 0 | 16 | 6, 4, 1, 0 |
| 11 | 2 | 17 | 7, 4, 2, 0 |
| 12 | 3, 0 | 18 | 8, 5, 3, 1, 0 |
| 13 | 4, 1 | 19 | 8, 5, 3, 2, 0 |
| 14 | 5, 2, 0 | 20 | 9, 6, 4, 2, 0, −1 |
| 15 | 5, 3, 0 | | |

At **all 36 separators**, the exact minimum of \((-1)^jG(t_j)\) was positive and attained by the same construction: \(a=n-3\), three unit-weight quotient points, and no large quotient line. Its dual simplifies to \(U_{n-5,n-3}\). For example, at \(n=12\) its \(G\) is \(28+2563t+13725t^2+4529t^3\), giving sharp minima \(44425/512\) at \(-1/8\) and \(6661\) at \(-1\). Together with the endpoint signs, the separators force \(d\) distinct negative gamma roots. Each lifts to two negative reciprocal Chow roots, with one additional root at \(-1\) when \(n-6\) is odd.

The optimization used the **full polynomial**, not just flags through \(A\). At fixed \(n,a\), it has the form \(\sum_{i\in B}W_{a,u_i,\sum_{j\in B}u_j}\), summed over quotient point–line incidences. Indeed, the sizes along a quotient flag determine its permutation rank-word contributions; elongation changes the first two zero increments to ones, and duality reverse-complements the word. I calibrated the weights by exact incidence inversion on nested examples with one distinguished parallel class on one distinguished line. Starting from all pairs, replacing the pairs inside a block gives an additive score change. Exact partition bounds and branching on pair-disjoint blocks gave the minima above. Optimizing only the through-\(A\) contribution would have been misleading: at \(n=10,t=-1\) its sharp signed minimum was \(-241/42\), whereas the sharp signed minimum for the full \(G\) was \(86\).

**Placement matters, but did not destroy real-rootedness.** A reproducible comparison takes \(a=3\) and class weights \((2,2,2,1,1,1)\), indexed from zero. Give \(Q\) three loops on \(A\), use the indicated parallel classes, and set \(r_N(S)=\min(|S|,2+r_Q(S))\). Direct labeled-flat inversion on \(N^*\) gave:

| Quotient lines of size \(>2\) | Dual flats | \(G\), constant coefficient first |
|:---|---:|:---|
| None | 2,116 | \((371,27958,132227,39570)\) |
| \(\{0,1,2\}\): three heavy planes together | 1,764 | \((305,22901,108265,32399)\) |
| \(\{3,4,5\}\): three light planes together | 2,096 | \((368,27631,130349,38937)\) |

A stricter \(n=19\) comparison even preserved the quotient-line size histogram, each plane’s incidence degree, and the dual subset-size/rank histogram. With \(a=3\) and weights \((1,1,2,2,3,3,4)\), replace the large blocks \(014,025,136\) by \(023,016,145\); unlisted pairs remain lines. Labeled inversion gave **486,079 versus 486,094 flats**, and \([t]G\) changed from **89,748,053 to 89,748,875**. Both square-free gamma polynomials had degree six and exact Sturm variations \((V(-\infty),V(0))=(6,0)\).

The joint flag statistic therefore detects the proposed regrouping even when those margins agree. The evidence favors Conjecture 7.3; it does not settle it beyond the certified family.
