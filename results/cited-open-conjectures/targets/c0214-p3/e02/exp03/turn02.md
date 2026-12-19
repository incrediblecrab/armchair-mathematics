REPORT:

None of the six rank bands is a counterexample. Across their six order polynomials \(\Omega(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\), all **228 nonconstant monomial coefficients are strictly positive**, and all six constant terms are zero.

| \(m\) | \(w\) | Cells \(d\) | \(\Omega(2)\) | \([t]\Omega(t)\) |
|---:|---:|---:|---:|---:|
| 5 | 5 | 29 | 2,704 | \(1/12012\) |
| 5 | 6 | 36 | 5,525 | \(1/24024\) |
| 6 | 5 | 34 | 9,232 | \(1/51480\) |
| 6 | 6 | 42 | 19,551 | \(1/102960\) |
| 7 | 5 | 39 | 31,520 | \(1/218790\) |
| 7 | 6 | 48 | 69,142 | \(1/437580\) |

For each band \(1\le i\le j\), \(2m\le i+j\le 2m+w-1\), the row sweep counted weak fillings in \(\{1,\ldots,k\}\) by enforcing column inequalities exactly on the overlap of consecutive rows. Rank reciprocity gives
\[
\Omega(t)=\left(\prod_{a=0}^{w-1}(t+a)\right)(2t+w-1)^{(d-w)\bmod 2}\,R\bigl(t(t+w-1)\bigr).
\]
Exact rational interpolation determined \(R\) from \(k=1,\ldots,\lfloor(d-w)/2\rfloor+1\). Each reconstructed polynomial matched a further filling count not used in interpolation. All 103 monomial coefficients of the six \(R\)'s were themselves strictly positive.

For each tested \(m\), widening the band from five ranks to six **exactly halved** the linear coefficient without changing its sign. The counterexample hypothesis is ruled out for these six bands; the general conjecture remains unsettled.
