REPORT:
No counterexample. All **296 coefficients** in the three prescribed bands were strictly positive. In every case the determinant-to-diagonal coefficient ratio had its unique minimum at \(k=9\) and increased strictly at every subsequent \(k\) through \(K\). There was no dip near \(5\log s\).

| \(L\) | Columns \(J\), in order | Degree \(S\) | Band tested | \(\lfloor 10^{35}R_{\min}\rfloor\) |
|---:|---|---:|---:|---:|
| 24 | 576, 577, 600, 602, 627 | 2992 | 9–100 | 17129721685436920368 |
| 32 | 1024, 1025, 1056, 1058, 1091 | 5264 | 9–100 | 582969327231827876 |
| 48 | 2304, 2305, 2352, 2354, 2403 | 11728 | 9–120 | 4795825437620150 |

The **exact rational minima** have the following compact integer form. For each table row set \(B=4096^S\). For a permutation \(\pi\) of \(\{0,1,2,3,4\}\), put \(n_i=i+j_{\pi(i)}\) and define
\[
u_\pi=\left\lfloor
\frac{\displaystyle
 \left(\prod_{i=0}^4\prod_{h=1}^{n_i}
 [h+(n_i+1-h)B]\right)\bmod B^{10}}{B^9}
\right\rfloor .
\qquad
R_{\min}=\frac{\sum_\pi\operatorname{sgn}(\pi)\,u_\pi}{u_{\rm id}} .
\]
This needs no polynomial arithmetic to rebuild: each permutation product has nonnegative coefficients summing to \(\prod_i(n_i+1)^{n_i}<4096^S\), so its ninth base-\(B\) digit is exactly its degree-nine coefficient, without carries.

The band test used the rising-factorial recurrence and signed subset expansion modulo \(t^{K+1}\), comparing ratios by integer cross-multiplication. Independent multiplication of the original factors through degree nine and a Laplace expansion agreed on all three displayed floors. The minima shrink as the shift grows, but remain positive. By \(a,b\) symmetry the 296 reflected coefficients are positive too. This rules out the proposed counterexamples in those bands; it supports, but does not prove, the joint positivity conjecture.
