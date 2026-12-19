REPORT:

**None of the five actions is a counterexample.** For \(\mathrm{PSU}_{q+1}(q)\) acting on nonsingular lines, the exact derangement proportions decrease across the tested values of \(q\), but even the minimum, at \(q=8\), exceeds \(39/100>89/325\).

| \(q\) | \(d\) | Exact derangement proportion | Approx. |
|---:|---:|---|---:|
| 3 | 4 | 9103/19440 | 0.468261 |
| 4 | 5 | 10873087/26198016 | 0.415035 |
| 5 | 6 | 2090139709769039/5126625000000000 | 0.407703 |
| 7 | 8 | 21329829853726244649172214340174860179/53901729445425377735657186076746880000 | 0.395717 |
| 8 | 9 | 71362852715929845707379177228320690377242898687249/181985959017427686822071958960656309356761427476480 | 0.392134 |

I computed \(r[u^d x^0]\,T\prod_{k=0}^{r-1}(B/A)(ux^k)\) by exact rational arithmetic modulo \(x^r-1\), with \(r=q+1\). The restriction excludes a size-one Jordan block for each norm-one eigenvalue, precisely the condition for having no fixed nonsingular line. The determinant filter mattered: conditioning on determinant one lowered the proportion at \(q=4\) and raised it in the other four cases.

Replacing \(B\) by \(A\) returned \(1\) in every case. Central scalars fix every line, so the determinant-one proportion passes unchanged to the projective quotient; each \(|\mathrm{PSU}_d(q)|\delta\) was integral. This excludes the five proposed parameters without settling Question 2.24.
