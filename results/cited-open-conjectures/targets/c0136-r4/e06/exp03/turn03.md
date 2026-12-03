REPORT:
No counterexample was found in the seven tested members of this family. At the first unresolved pair, \((g,p)=(12,5)\), the proposed denominator contains **exactly one factor of 5**, not the seven needed for a counterexample.

The tuple \((5,5,5,5,5,5,5,6)\) has degree \(41=3\cdot12-3+8\). Labeled DVV recursion, counting each split of \(k\) identical remaining marks with multiplicity \(\binom{k}{j}\), gives the reduced value
\[
\left\langle\tau_5^7\tau_6\right\rangle_{12}
=\frac{12326907346048018047181}{652420790133719040}.
\]
The numerator is \(1\bmod 5\), and the denominator divided by \(5\) is \(130484158026743808\), a unit modulo \(5\). An independent KdV computation reproduced the fraction.

For \(s=(p-1)/2\), \(g=sq\), \(b=s(q-2)-2\), and \(I=\langle\tau_p^{q+1}\tau_b\rangle_g\), the exact results were:

| \(p\) | \(q\) | \(g\) | \(b\) | \(\nu_p(\operatorname{denom} I)\) | \(\nu_p(T_{2g}I)\) | Excess requires last valuation below |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 5 | 10 | 4 | 0 | 6 | 1 |
| 5 | 6 | 12 | 6 | 1 | 6 | 1 |
| 5 | 7 | 14 | 8 | 2 | 6 | 1 |
| 5 | 8 | 16 | 10 | 2 | 7 | 1 |
| 5 | 25 | 50 | 44 | 6 | 25 | 6 |
| 7 | 7 | 21 | 13 | 2 | 6 | 1 |
| 11 | 11 | 55 | 43 | 4 | 8 | 1 |

Crossing the proposed marking threshold did not produce an excess. Even at \(q=5^2\), the reduced denominator exponent was \(6\), versus the conjectured \(25\) for the lcm. This family looks unpromising as a source of counterexamples; the computations give no upper bound for \(D_g\) and do not establish the conjecture.
