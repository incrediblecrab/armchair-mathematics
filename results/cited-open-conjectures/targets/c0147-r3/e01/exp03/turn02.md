REPORT:
No counterexample occurs in any of the **3,368 tested windows**. For both shapes, every coefficient at \(d=jk+r\) is nonnegative for every integer \(k>A\), every \(t\)-degree \(j\) present in \(B=[s_\lambda]J_\mu\), and every \(0\le r\le A=\deg_q B\).

| \(\mu\) | Dominated \(\lambda\) | \(A\) | \(k\) covered | Nonzero window polynomials | Identically zero | Negative at any covered integer |
|---|---:|---:|---:|---:|---:|---:|
| \((4,3,1)\) | 14 | 9 | \(k\ge10\) | 1,786 | 174 | 0 |
| \((4,2,1,1)\) | 11 | 7 | \(k\ge8\) | 1,295 | 113 | 0 |

The exact certificate is stronger than the root test. I computed \(B\) from the filling formula (2.3), applied (2.4) in power sums, and converted to Schur coefficients. For each window, its coefficient \(F(k)\) has degree at most seven. With \(L=A+1\), **every** forward difference \(\Delta^iF(L)\), \(0\le i\le7\), was nonnegative. Thus
\[
F(L+u)=\sum_{i=0}^7\Delta^iF(L)\binom{u}{i}\ge0
\qquad\text{for every integer }u\ge0.
\]
For example, for \(\mu=(4,3,1)\), \(\lambda=(3,2,2,1)\), and \(d=7k+4\), the eight differences at \(L=10\) were exactly
\[
(261896509,\ 256718973,\ 190730211,\ 105754632,\ 42449804,\ 11664514,\ 1964639,\ 153070).
\]

The proposed band-start mechanism is ruled out for these two shapes. This supports the conjecture within the tested windows; it does not settle the gaps between bands, smaller \(k\), or other shapes.
