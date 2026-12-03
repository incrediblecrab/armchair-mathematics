REPORT:

**No counterexample.** Across 40,090 triangle-free five-port placement records from connected simple planar cubic cores through order 16, the exact minimum of \(\mathbb E[2-a(I)]\) was **zero in 40,088 cases** and **\(1/8\) in two**. None exceeded \(1/8\). Every joined graph also had eight independent sets covering each vertex at least three times, directly certifying \(\chi_f\le 8/3\). Repeated subdivisions were allowed; no graph was filtered by \(\alpha\).

| Core order | Exact minimum \(0\) | Exact minimum \(1/8\) |
|---:|---:|---:|
| 4 | 2 | 0 |
| 6 | 7 | 1 |
| 8 | 31 | 0 |
| 10 | 168 | 0 |
| 12 | 936 | 0 |
| 14 | 5,510 | 1 |
| 16 | 33,434 | 0 |

**Rebuildable threshold example.** Start with disjoint cycles \((0,1,3,4,2)\) and \((5,6,9,10,8,7)\). Add vertices \(11,12,13\) and edges
\[
(0,13),(1,12),(2,8),(3,9),(4,10),(5,11),(6,12),(7,13),(11,12),(11,13).
\]
Subdivide \((5,6),(6,9),(9,10),(10,8),(7,5)\) once each, with vertices \(14,\ldots,18\) respectively. Add the cycle \((19,20,21,22,23)\) and match \(14+i\) to \(19+i\) for \(0\le i<5\).

The joined graph is simple, planar, triangle-free and cubic. Independent enumeration found **33,327 independent sets, with maximum size 9**. Thus every patch independent set satisfies \(|I|+a(I)\le9\). The 19 patch marginals give \(\mathbb E|I|\ge57/8\), so
\[
\mathbb E[2-a(I)]\ge \mathbb E|I|-7\ge 1/8.
\]
For the matching upper bound, these eight hexadecimal independent-set masks (bit \(v\) denotes vertex \(v\)) cover every joined vertex exactly three times:

`2a90b1 554909 554911 a22272 a0f508 4c2646 900ec6 0b90ac`

Their mean pentagon occupancy is \(15/8\), so their patch restrictions attain loss at most \(2-15/8=1/8\). Consequently the loss is exactly \(1/8\) and \(\chi_f=24/9=8/3\). Unit weights give \(8\alpha_w=72=3w(V)\), **equality rather than strict separation**.

The five-port obstruction reaches the threshold but looks unpromising on these cores: in all but two records, a distribution could leave an independent pentagon pair available on every draw. This supports the fractional conjecture in the tested range; it neither proves the conjecture nor tests its historical attribution.
