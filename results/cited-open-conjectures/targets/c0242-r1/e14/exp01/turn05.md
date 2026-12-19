REPORT:

**No counterexample exists for \(n=8276,8277,8278,8279\).** On each row, the only binary profiles satisfying all four integer difference equations are the two constants. Thus \(\Delta(n)\le 3\) for these four sizes; the computation does not settle the conjecture for other \(n\).

I normalized only \(F(0)=0\), by complementation. Neither reflection symmetry nor constant ends were assumed. With \(m=n-3\), each prime join tested all four residues of \(W_s=\sum_{i=0}^m(-1)^i\binom miF(s+i)\), \(0\le s\le3\), retaining every matching extension with its parent. The spaced quintuple equalities were enforced on all rows, and the triple equalities on the last two. Only zero ends survived through 8147. At 4133, 4129, 4127 and 4111, exactly one extension survived per row, on respectively 10, 8, 4 and 32 newly exposed bits.

| \(n\) | Survivors at 3989 | At 7963 | At 3889 | At 7759 | At 3499, before exact closure |
|---:|---:|---:|---:|---:|---:|
| 8276 | 89 | 1 | 1406 | 4 | 1 |
| 8277 | 78 | 1 | 1278 | 2 | 1 |
| 8278 | 79 | 1 | 1314 | 1 | 1 |
| 8279 | 76 | 1 | 1349 | 1 | 1 |

**Why the last survivor forces a constant:** On every row it was zero throughout \([3501,n-3501]\). If a completion contained a one, let \(t\) be the largest \(\min(k,n-k)\) at a one, and reflect if necessary so \(F(t)=1\). Put \(u=n-2t\). The cubic test
\[
P(k)=(n-t-k)\big((n-2k)^2-(u+12)^2\big)
\]
kills the partner at \(n-t\). Its alternating binomial pairing with \(F\) must vanish if \(\deg q_F\le n-4\), since then \(\deg(Pq_F)<n\).

In fact the two tails cannot cancel the term at \(t\). For reproducibility, put \(T=3500\), \(U=n-2T\), \(q=T/(n-T+1)\), and \(e_j=\mathbf1_{(-1)^j(6-j)<0}\). Relative to the term at \(t\), the cancellable fraction is at most
\[
\sum_{j=1}^{128}q^j|1-j/6|\left(1+\frac j{U+6}\right)
 \left[e_j\left(1+\frac jU\right)+\frac jU\right]
+\frac{2(130)^3q^{129}}{1-q(131/130)^3}.
\]
Here \(q^j\) bounds the binomial ratio; \(e_j\) counts only adverse signs on the left, while the right tail is bounded in absolute value. Evaluated rationally and rounded **up** to millionths, the four bounds were respectively \(980713,980060,979407,978757\) millionths, all strictly below one. This excludes every nonzero completion, not just those seen by the modular sieve.
