REPORT:

No counterexample: **\(\nu_7(D_{22})=\nu_7(D_{23})=7\)**. Exact labelled DVV evaluated all 70,664 tuples allowed by the minimum-mark and \(\tau_2\) reductions. None had a reduced denominator divisible by \(7^8\).

Each tuple was obtained by partitioning \(3g-3\) into \(n\) parts \(k_i\ge2\) and setting \(a_i=k_i+1\). The maximum below is the exponent of 7 in the **reduced** denominator.

| \(g\) | \(n\) | Tuples checked | Maximum | Tuples attaining 7 |
|---:|---:|---:|---:|---:|
| 22 | 6 | 9,975 | 6 | 0 |
| 22 | 13 | 15,988 | 7 | 3,698 |
| 22 | 20 | 1,251 | 4 | 0 |
| 22 | 27 | 30 | 0 | 0 |
| 23 | 4 | 1,735 | 5 | 0 |
| 23 | 11 | 36,043 | 7 | 5,398 |
| 23 | 18 | 5,409 | 7 | 42 |
| 23 | 25 | 231 | 2 | 0 |
| 23 | 32 | 2 | 0 | 0 |

**Why the scan certifies the upper bounds.** Suppose an excess first occurs at \(n\) marks in genus \(g\). String and dilaton exclude exponents 0 and 1 at that minimum. A \(\tau_2\) pivot in DVV also excludes exponent 2: its divisors 2 and 15 are 7-adic units, and its terms are bounded by fewer marks or lower genera. In first KdV, the left side is \((2g+n-1)S F_{g,n}\), with \(S=\sum_i x_i\). The genus drop and positive-genus products are bounded; a genus-\(g\) factor paired with genus zero has fewer original marks after string removes its two \(\tau_0\)'s. Multiplication by \(S\) preserves the minimum coefficient valuation, since its reduction is nonzero in \(\mathbb F_7[x_1,\ldots,x_n]\). Thus a first excess requires \(7\mid 2g+n-1\). The table exhausts exactly those lengths, using the established genus-21 bound first and the resulting genus-22 bound second.

Explicit lower-bound witnesses, both in lowest terms with denominator divisible by \(7^7\) but not \(7^8\), are
\[
\begin{aligned}
\langle\tau_3^5\tau_8\tau_{24}^2\rangle_{22}
&=\frac{329627370185487712242438905713848231843437389}
{63831333448105862902265847556429945546274242560000000},\\
\langle\tau_3^4\tau_4^2\tau_7\tau_{24}^2\rangle_{23}
&=\frac{2546506136580083214388540613355260154320869131649}
{275350850168299800754872283576756627846673203200000000}.
\end{aligned}
\]

The minimum-mark hypothesis succeeds as an exclusion criterion: it settles these two cases in favor of Liu–Xu, not the general conjecture.
