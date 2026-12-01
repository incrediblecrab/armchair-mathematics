REPORT:

**No counterexample exists in H2.** All 3,724 parameter profiles—630 for \(q=5\) and 3,094 for \(q=7\)—have dual Chow polynomials with **only simple, strictly negative zeros**. This covers every placement of the selected traces, not just one representative per profile. H2 is exhausted for the specified parameters; the result supports Conjecture 7.3 without proving it in general.

I computed the uniform and single-line gamma polynomials by exact subflat recursion, grouping flats by their counts on and off the line. The uniform results agreed with Proposition 6.9. At fixed \((q,s)\), the gamma polynomial \(g_{i,j}\) is affine in the two trace counts: along a nested chain of primal complements, all rank deviations from uniform must belong to the same long line. Adding either kind of trace strictly decreased every gamma coefficient, but never destroyed root separation.

**Exact certificates.** Each entry below lists exponents \(e_k\), in order outward from zero. At all four corners of the corresponding parameter rectangle, the integer sign tests gave \((-1)^k g(-2^{-e_k})>0\), starting with \(k=1\). These strict inequalities hold throughout the rectangle by affinity. With positive constant and leading coefficients, the \(d-1\) cuts isolate \(d=\lfloor(n-4)/2\rfloor\) distinct negative gamma roots. Each lifts to a negative reciprocal pair of Chow roots; the remaining root, when \(n\) is odd, is \(-1\).

| \(s\) | \(q=5\): cut exponents | \(q=7\): cut exponents |
|---:|---|---|
| 0 | 16, 9, 6, 4, 2, 1, −1 | 24, 14, 9, 7, 5, 4, 3, 2, 1, −1, −2 |
| 1 | 15, 8, 5, 3, 2, 0 | 23, 13, 9, 6, 5, 3, 2, 1, 0, −1 |
| 2 | 14, 8, 5, 3, 1, −1 | 22, 13, 9, 6, 4, 3, 2, 1, 0, −2 |
| 3 | 13, 7, 4, 2, 1 | 21, 12, 8, 6, 4, 3, 2, 1, −1 |
| 4 | 12, 6, 4, 2, 0 | 20, 11, 8, 5, 4, 2, 1, 0, −2 |
| 5 | — | 19, 11, 7, 5, 3, 2, 1, −1 |
| 6 | — | 18, 10, 7, 5, 3, 2, 0, −1 |

**Independent checkpoint.** For \(q=5,s=4\), I rebuilt the flats from the dual rank oracle and applied the Möbius chain formula at all four corners and at two different placements of \((i,j)=(3,11)\). All agreed with the affine computation. With all 25 traces selected, the dual has 63,822 flats and
\[
H^*(x)=(1+x)^{12}g\!\left(\frac{x}{(1+x)^2}\right),\qquad
g(z)=385+2502106z+351259101z^2+7199463456z^3
+32634899000z^4+31519370409z^5+3118641171z^6.
\]
