REPORT:

No counterexample exists in the nine tested dimensions: **\(\Delta(n)\le 3\) for \(n=8194,8196,8206,8207,8226,8227,8228,8229,8246\).** In each dimension, the only Boolean profiles satisfying all four integer moment equations were \(F\equiv0\) and \(F\equiv1\). This supports the conjecture but does not settle it for all \(n\).

The end-prefix/center-window join worked in all nine cases. On the independent half \(0\le k<n/2\), it forced \(D(k)=F(k)-F(n-k)=0\) for every \(k\ge3299\). To exhaust the rest, let \(t\) be the largest index with \(D(t)\ne0\), \(j=1-(n\bmod2)\), \(x_k=n-2k\), and \(w_k=\binom nk x_k^j\). For every \(t<t_0\) in the table, the computation found \(c=(x_t+2a)^2\), \(1\le a\le9\), satisfying the strict integer inequality
\[
w_t|c-x_t^2|>\sum_{k<t}w_k|c-x_k^2|.
\]
Thus the term at \(t\) cannot be cancelled in the corresponding linear combination of the two centered moments. For \(t_0\le t\le3298\), exact branching on the remaining ternary signs, with integer moment bounds and prime congruences, exhausted **all 568 possible largest-index cases in 11,173 search nodes**.

| \(n\), in join-test order | \(t_0\) | Largest-index cases branched | Search nodes |
|---:|---:|---:|---:|
| 8226 | 3238 | 61 | 1,207 |
| 8227 | 3241 | 58 | 985 |
| 8228 | 3239 | 60 | 1,167 |
| 8194 | 3226 | 73 | 1,747 |
| 8229 | 3242 | 57 | 903 |
| 8196 | 3227 | 72 | 1,671 |
| 8206 | 3231 | 68 | 1,415 |
| 8207 | 3233 | 66 | 1,422 |
| 8246 | 3246 | 53 | 656 |

The \(D=0\) case was checked independently. After normalizing \(F(\lfloor n/2\rfloor)=0\) by complementation, binary end/center joins using the other two moments forced a central block of zeros. An exact integer dominance test then ruled out every possible largest occupied index below that block. Only the normalized zero profile remained. No timeout or unfinished branch was counted as an exclusion.
