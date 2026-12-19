REPORT:
No counterexample was found. The height-complete search rules out a witness satisfying \(\min(p^s,kq^s)^2>P^3\) for **every \(c\le 10^{12}\)**, with no separate cap on \(s\) or \(k\). The evidence favors the bound in this range; it does not prove it globally.

Only two coprime triples up to that height have both \(c^2>\operatorname{rad}(abc)^3\) and a term \(b\) or \(c\) that is an \(s\)-th power for some \(s\ge4\). Both also pass the stricter \(b^2>\operatorname{rad}(abc)^3\) filter. They give three maximal-\(q\) tests:

| Triple | \((s,p,q,k)\) | \(P=a p k q\) | Exact \(b^2/P^3\) |
|---|---|---:|---:|
| \(2+109\cdot9^5=23^5\) | \((5,23,9,109)\) | 45,126 | \(4,782,969/10,609,624\) |
| \(343+3^{10}=59,392\) | \((10,3,2,58)\) | 119,364 | \(129,140,163/62,987,783,751,872\) |
| \(343+9^5=59,392\) | \((5,9,4,58)\) | 716,184 | \(4,782,969/503,902,270,014,976\) |

Reyssat’s control is the closest miss. Its radical is \(N=15,042\), and the exact comparison is \(N^3=3,403,429,454,088 < b^2=41,426,485,468,281 < P^3=91,892,595,260,376\). A smaller admissible \(q\) cannot improve any row: for fixed \(T=p^s\) and opposite term \(U\), \(P=apU/q^{s-1}\).

**Catalogue coverage:** All six rows of the supplied Table 1 passed the radical filter, but only the control had a qualifying power orientation. None of the ten Table 3 rows passed. A separate complete catalogue for \(N\le100,000\) and \(c\le10^{30}\) contained four triples of quality above \(3/2\) and yielded the same three tests. The full external de Smit catalogue was not available, so the catalogue hypothesis remains open outside the reported coverage.
