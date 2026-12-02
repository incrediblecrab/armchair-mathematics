REPORT:

**No negative ordered-gap coefficient occurred in any of the nine cases.** For \(n=5\), \(\lambda=(a,3,2,1,0)\), and \(\mu=(a,2,2,2,0)\), the exact scan covered 9,243 coefficients: 7,341 positive, 1,902 zero, and none negative.

For each \(a\), the sign counts and the exponent attaining the smallest positive coefficient were the same at all three parameters. The last three columns give that coefficient.

| \(a\) | Positive / zero per \(\tau\) | Gap exponent | \(\tau=1/3\) | \(\tau=3/2\) | \(\tau=5/2\) |
|---:|---:|---|---:|---:|---:|
| 3 | 522 / 193 | \((0,6,2,1,0)\) | \(15/2464\) | \(104/33915\) | \(38/14355\) |
| 4 | 790 / 211 | \((4,3,2,1,0)\) | \(585/275968\) | \(676/870485\) | \(4693/7565085\) |
| 5 | 1135 / 230 | \((5,3,2,1,0)\) | \(12/9163\) | \(3250/12012693\) | \(45619/249647805\) |

I computed the monomial coefficients by the triangular Jack eigenoperator recurrence with \(\tau=1/\alpha\), checked each \(P_\rho(\mathbf1_5;\tau)\) against the principal-specialization formula in Proposition 3.12, and expanded \(x_i=y_i+\cdots+y_5\) by the binomial theorem in exact arithmetic.

This rules out a negative ordered-gap coefficient as a certificate for **these nine differences**. It does not establish their membership in \(JS^0(\mathbb R_{\ge0})\): coefficientwise nonnegativity in the gaps is necessary for membership, not shown sufficient.
