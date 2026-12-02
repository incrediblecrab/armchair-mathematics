REPORT:

**No counterexample.** For every admissible mixture of blocks in ranks \(9\le r\le16\), the dual Chow polynomial has \(r-1\) distinct negative zeros. The exclusion covers **every positive corank**, not just the requested \(8\le n-r\le24\). The mixed-cap hypothesis is therefore ruled out in these ranks; Conjecture 7.3 remains open in general.

**Exact certificate.** Write \(U\) for the uniform gamma polynomial, \(D_i=G_{\mathrm{single}(i)}-U\), and \(N=\binom n{r-1}\). Let \(W_i\) count the \((r-1)\)-sets containing at least \(d_i\) elements of \(H_i\). No such set can be counted twice: it would contain at least \(d_i+d_j-|H_i\cap H_j|\ge r\) elements. Consequently the mixed gamma polynomial is a convex combination
\[
G=\left(1-\sum_i W_i/N\right)U+
   \sum_i (W_i/N)\left(U+ND_i/W_i\right).
\]
This eliminates all realizable multiplicities at once; no block-packing or candidate Sturm test was needed.

The table gives increasing magnitudes \(t_j\) for which **every term in that convex combination** satisfies \((-1)^jG_{\rm term}(-t_j)>0\), starting with \(j=1\).

| Rank | Exact cut magnitudes \(t_j\) |
|---:|:---|
| 9 | \(1/64,\ 3/16,\ 1\) |
| 10 | \(1/128,\ 1/8,\ 1/2\) |
| 11 | \(1/256,\ 1/16,\ 1/4,\ 2\) |
| 12 | \(1/512,\ 1/32,\ 3/16,\ 1\) |
| 13 | \(1/1024,\ 3/128,\ 1/8,\ 1/2,\ 2\) |
| 14 | \(1/2048,\ 1/64,\ 3/32,\ 1/4,\ 1\) |
| 15 | \(1/4096,\ 1/128,\ 1/16,\ 3/16,\ 3/4,\ 3\) |
| 16 | \(1/8192,\ 3/512,\ 1/32,\ 1/8,\ 1/2,\ 2\) |

To reproduce the all-corank check, put \(h=|H|=d+1+A\) and \(n-h=r-d+B\). Compute \(D\) by Propositions 4.6–4.7: remove each uniform proper flat with at least \(d\) points inside \(H\), then insert \(H\) together with \(b<r-d\) outside points. Each inserted flat has lower interval \(L(U_{d,h})\times\mathrm{Boolean}(b)\) and multiplicity \(\binom{n-h}{b}\). These corrections add because a chain encounters at most one cap. At each listed cut, the signed evaluation of \(WU+ND\) is a polynomial in \(A,B\) of total degree at most \(2r-2\). Its mixed forward differences at \((0,0)\) through that degree were all nonnegative, with strictly positive value at the origin. The univariate check for \(U\) also passed. The binomial-basis expansion therefore certifies the signs for all integers \(A,B\ge0\), without extrapolation.

For \(m=\lfloor(r-1)/2\rfloor\), the actual matroid has \(g_0,g_m>0\): ordering a basis first realizes every basis permutation as the label sequence of a maximal flag, including the descent sets needed in Theorem 4.9. Thus the \(m-1\) cuts, together with zero and the sign at \(-\infty\), separate \(m\) negative gamma roots. Each gives two distinct negative reciprocal roots of \(H^*\); in even rank the remaining root is \(-1\).

**Independent defining-recurrence check.** On \([17]\), take rank \(9\), cap \(\{1,\ldots,7\}\) at \(4\), and cap \(\{8,\ldots,16\}\) at \(6\). Möbius recursion followed by the reduced sign-twisted reverse-kernel inverse gave \(H^*\) with ascending coefficients
\[
(8106,2545755,57552885,304790235,517712919,
304790235,57552885,2545755,8106).
\]
Its square-free Sturm variations at \((-\infty,0,+\infty)\) are exactly \((8,0,0)\), confirming eight distinct negative roots.
