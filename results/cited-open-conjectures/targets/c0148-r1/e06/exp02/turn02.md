REPORT:
**No counterexample for \(h=4,5,6\).** With \(\mu=(3h,2h,h)\), \(\lambda=(3h-2,2h,h,2)\), and \(k=-h\), I computed the full polynomial
\[
C_h(q)=[s_\lambda]\,\frac{q^{10h^2}J_\mu(x;q,q^{-h})}{(q-1)^{6h}}.
\]
Every coefficient in each support interval is strictly positive; all coefficients outside it vanish.

| \(h\) | Degree support | Positive coefficients | Negative coefficients | \(C_h(1)\) |
|---:|:---|---:|---:|---:|
| 4 | \(80\)–\(156\) | 77 | 0 | 5,916,169,753,067,520 |
| 5 | \(134\)–\(246\) | 113 | 0 | 1,231,954,889,932,800,000,000 |
| 6 | \(202\)–\(356\) | 155 | 0 | 481,573,052,976,424,550,400,000,000 |

The computation used the four-variable Macdonald eigenvalue recurrence on all 27 partitions in each dominance interval. In (1.1), the exponents \(\operatorname{arm}-h(\operatorname{leg}+1)\) are \(-1,\ldots,-h\), each occurring six times, so the integral prefactor never vanishes. Vandermonde extraction at \(x^{\lambda+(3,2,1,0)}\) followed by exact division by \((q-1)^{6h}\) gave the table. All three polynomials are palindromic on their support, with coefficient \(1\) at both endpoints.

These three targets are ruled out as witnesses. They support Wilson’s conjecture but do not settle it for other \(h\) or other Schur coefficients.
