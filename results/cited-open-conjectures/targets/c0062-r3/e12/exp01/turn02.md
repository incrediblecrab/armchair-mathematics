REPORT:
**No counterexample in the proposed scan.** All 264 normalized complement coordinates—22 source–target pairs at each even \(k=2,4,\ldots,24\)—had strictly positive integer coefficients throughout their support, with no gaps.

| Rectangle \((w,r)\) | Complement source \(\sigma^c\) | Targets | Exact quotients | Positive coefficients | Negative coefficients |
|---|---|---:|---:|---:|---:|
| \((6,5)\) | \((6,5,5)\) | 11 | 132 | 55,752 | 0 |
| \((5,7)\) | \((5,4,4,4,4)\) | 8 | 96 | 41,484 | 0 |
| \((4,9)\) | \((4,3,3,3,3,3,3)\) | 3 | 36 | 12,396 | 0 |

I computed the size-14 seed coordinates by horizontal-strip branching and triangular inversion of the Hall–Littlewood monomial expansion. I then multiplied each normalized seed by \(H_{\sigma^c}/H_\sigma\), checking that every polynomial division had zero remainder. In the \((6,5)\) rectangle, all 132 seeds were divisible by \((1+t)^2\): the predicted cancellation at \(t=-1\) occurred, but it produced no negative coefficient.

For the specified pair \((6,5,5)\to(4,4,3,3,2)\), the \(k=2\) quotient had support \([12,97]\) and \([t^{54}]C_2=12{,}056{,}927{,}165\). At \(k=24\) it had support \([144,867]\) and \([t^{505}]C_{24}=576{,}144{,}771{,}705{,}362{,}066\). Both had endpoint coefficients \(2\) and \(1\), respectively. This excludes every proposed complement pair at the tested parameters; it does not settle other \(k\) or Conjecture 1.5 in general.
