REPORT:

**No counterexample in the specified band.** Across all 4,543 tested coefficients, 4,358 were positive and 185 were zero. The linear correction \(B_{d-k}\) was negative in 3,169 cases, but every one of those sums remained strictly positive. The smallest was **\(12-1=11\)**.

| \(r\) | Nonhook targets | Positive | Zero | Cases with \(B_{d-k}<0\) | Minimum \(A_d+B_{d-k}\) among those cases |
|---:|---:|---:|---:|---:|---:|
| 2 | 11 | 842 | 5 | 716 | \(12-1=11\) |
| 3 | 19 | 1,423 | 40 | 1,071 | \(15-1=14\) |
| 4 | 29 | 2,093 | 140 | 1,382 | \(18-1=17\) |

Each row minimum is attained at \(k=d=2\), with source \(\mu=(3^r,2^2,1^2)\) and target \(\lambda=(3^{r-1},2^4,1)\). Thus the smallest corrected coefficient **increased** with \(r\), rather than approaching zero.

For the exact computation, I solved Schur orthogonality on each dominance ideal modulo \((q^{24},t^2)\), using (2.1) with power-sum weight \(\prod_i(1-q^{\rho_i})(1+m_1(\rho)t)\). For these sources the cell product (1.1) is \(1-3t\bmod t^2\). After multiplying by it and dividing by \((1-q)^{|\mu|}\), the two layers give exactly \(A_d+B_{d-k}\), since \(d<2k\). The entire computed \(t=0\) layer agreed independently with the Kostka–Foulkes charge calculation. All 185 zeros had **both summands zero**. This rules out the proposed counterexample mechanism in the tested range, not in general.
