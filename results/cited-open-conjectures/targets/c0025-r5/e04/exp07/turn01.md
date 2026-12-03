REPORT:

**No counterexample occurs for \(A_{2m}\) on unordered complementary halves, for any \(m\ge3\).** An exact count gives \(\delta>1/3\), exceeding \(89/325\) by more than \(58/975\). This settles the proposed family, not Question 2.24 in general.

If a permutation fixes an unordered pair of halves, it either preserves both halves or exchanges them. In the first case each cycle fits inside one half; in the second each cycle alternates between halves and has even length. Thus an odd cycle of length \(j>m\) certifies a derangement. Two such cycles cannot coexist.

For each odd \(j>m\), there are \(\binom{2m}{j}(j-1)!\) choices of the cycle. The cycle is even, so exactly half the permutations of the remaining letters are admissible, except at \(j=2m-1\), where the sole completion is even. Dividing by \(|A_{2m}|=(2m)!/2\) gives the exact proportion certified by these disjoint events:
\[
L_m=\sum_{\substack{m<j<2m\\j\ {\rm odd}}}\frac1j+\frac1{2m-1}.
\]
For \(m=3,4,5\), this gives \(2/5,\ 17/35,\ 23/63\), respectively. As \(m\to\infty\), \(L_m\to(\log 2)/2\); this is the limit of the certified proportion, not necessarily of \(\delta\).

For the uniform bound, put \(r=\lceil m/2\rceil\). If \(m=2r\), the sum contains every denominator \(2r+1,2r+3,\ldots,4r-1\). If \(m=2r-1\), only \(4r-1\) is missing, and the extra \(1/(4r-3)\) exceeds its reciprocal. Those \(r\) distinct denominators have mean \(3r\), so Cauchy–Schwarz gives
\[
\delta\ \ge L_m\ \ge\sum_{i=1}^{r}\frac1{2r+2i-1}
\ >\ \frac{r^2}{3r^2}=\frac13.
\]
