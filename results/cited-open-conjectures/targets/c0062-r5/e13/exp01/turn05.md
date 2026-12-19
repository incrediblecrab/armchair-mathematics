REPORT:

**No counterexample in the prescribed family.** Exact vertical Pieri inversion covered all 21,138 dominated \((\lambda,\mu,k)\) triples. After multiplication by \(H_\lambda=\prod_{x\in\lambda}[k\,\mathrm{arm}(x)+\mathrm{leg}(x)+1]_t\), every polynomial had gapless support and leading coefficient \(1\) at degree \(k\,n(\lambda')+n(\mu)\).

| Size | \(k\) | Polynomials | Positive coefficients | Negative coefficients |
|---:|---:|---:|---:|---:|
| 32 | 2 | 3,346 | 941,926 | 0 |
| 32 | 3 | 3,346 | 1,010,930 | 0 |
| 36 | 2 | 7,223 | 2,560,370 | 0 |
| 36 | 3 | 7,223 | 2,726,928 | 0 |

For an interior example, take \(\lambda=(4^7,3,2^2,1)\), \(\mu=(3^2,2^2,1^{26})\), and \(k=3\). The normalized \(P_\mu(t)\) coefficient has support \([93,583]\), both endpoints have coefficient \(1\), and its midpoint coefficient is
\[
[t^{338}]C_{\lambda\mu}(t)=26172328059137060973094223137136958579.
\]

The inversion retained all required width-at-most-four intermediates. To certify the entire polynomials, not just numerical evaluations, I decoded centered coefficients at radix \(B=2^{320}\). Every denominator-cleared Pieri residual vanished at \(B\), and every residual coefficient had absolute value below \(2^{308}<B\). Successive reduction modulo \(B\) therefore forces every residual coefficient to be zero.

The proposed small-\(k\) interior failure is ruled out on this grid: all **7,240,154** coefficients in the observed supports were positive. This favors the displayed conjecture without proving it; the separate dashed-arrow dual was not tested.
