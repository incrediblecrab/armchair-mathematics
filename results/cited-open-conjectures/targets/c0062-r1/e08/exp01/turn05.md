REPORT:

**The hypothesis holds at sizes 11 and 12.** For all 3,911 strictly dominated pairs at these sizes, the normalized coefficient \(A_{\lambda,\mu}(k)=[P_\mu(t)]J_\lambda(t^k,t)/(1-t)^n\) is a polynomial with nonnegative integer coefficients for every \(k\ge1\). Together with the supplied certificate through size 10, this raises the minimum possible counterexample size to **13**. The general conjecture remains open.

| Size \(n\) | Strict pairs | Exact quotients for \(1\le k\le L\) | Chambers for \(k>L\) | Newton coefficients checked | Negative entries |
|---:|---:|---:|---:|---:|---:|
| 11 | 1,370 | 44,737 | 972,185 | 12,401,070 | 0 |
| 12 | 2,541 | 94,009 | 2,336,874 | 32,402,316 | 0 |

For each pair, vertical-strip Pieri recursion gave \(B(q,t)=[P_\mu(t)]J_\lambda(q,t)\) and \(L=\deg_t B\). For \(k\le L\), exact division by \((1-t)^n\) gave 38,721,499 positive coefficients and no negatives; every quotient was gapless on its positive support. For \(k>L\), writing \(d=hk+r\), the Newton expansion used \(k-L-1\) for each fixed \(r<L\), and \((r-L,k-1-r)\) for \(r\ge L\). Every chamber had either a positive constant and nonnegative higher differences, or was identically zero. The fully activated tail vanished for every pair, so no degree or parameter cutoff remains at either size.

**Reproducible boundary check.** For \(\lambda=(5,4,2,1)\), \(\mu=(4,3,2,2,1)\), one has \(L=29\). For every \(k\ge30\),
\[
[t^{5k}]A_{\lambda,\mu}(k)=\sum_{j=0}^{6}c_j\binom{k-30}{j},
\quad
(c_0,\ldots,c_6)=(1817606264,368448517,60183211,7612629,699787,41594,1200).
\]
An independent extraction of \([z^\mu]\Delta_t(z)J_\lambda(z;q,t)\) using (4.2) reproduced this vector and the value **\(1,781,417,460,459,503,681\)** at \(k=1009,\ d=5045\).
