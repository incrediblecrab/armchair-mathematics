REPORT:
The mixed-difference hypothesis holds for both shapes. All **13,392** mixed forward differences were nonnegative. Together with the band-start and small-\(k\) checks, this certifies Schur positivity for \(\mu=(4,3,1)\) and \((4,2,1,1)\) for **every** integer \(k\ge1\). Neither shape gives a counterexample; the general conjecture remains unresolved.

| \(\mu\) | Dominated \(\lambda\) | Bands \(j\) checked | Gap polynomials (identically zero) | Mixed differences: positive / zero / negative |
|---|---:|---|---:|---:|
| \((4,3,1)\) | 14 | \(0,\ldots,13\) | 196 (14) | 5,750 / 1,306 / 0 |
| \((4,2,1,1)\) | 11 | \(0,\ldots,15\) | 176 (11) | 5,299 / 1,037 / 0 |

I computed the bivariate Schur numerators using (2.3)–(2.4) and independently checked their defining conditions: dominance triangularity, the leading cell product (1.1), and orthogonality to every strictly lower Schur function under (2.1). For each gap, the 36 computed differences are the exact coefficients in
\[
F_j(u,v)=\sum_{p+s\le7}\Delta_u^p\Delta_v^sF_j(0,0)\binom up\binom vs .
\]
Their signs therefore certify the entire integer quadrant, not just the evaluation grid. For example, with \(\mu=(4,3,1)\), \(\lambda=(3,2,2,1)\), and \(j=3\), the gap origin is \(k=11,d=43\); its exact normalized coefficient is \(143{,}747{,}824\).

No band start was missing: every checked \(j\) occurred in the numerator’s \(t\)-support for every dominated \(\lambda\). All **26,944** univariate Newton coefficients across the 3,368 band starts were nonnegative. For \(1\le k\le A\), with \(A=9,7\) respectively, direct exact division by \((1-q)^8\) gave **11,573 positive coefficients, 1,489 zeros, and no negatives**.
