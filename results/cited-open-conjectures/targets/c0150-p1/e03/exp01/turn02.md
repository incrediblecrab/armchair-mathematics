REPORT:
No counterexample occurs for \(r=11,12,13\). All **91,013,505** unordered pairs of rooted trees, including repeated types, gave distinct residues within their respective orders.

| Vertices \(2r\) | Rooted types \(R_r\) | Pairs \(R_r(R_r+1)/2\) | Distinct residues | Minimum gap between sorted residues |
|---:|---:|---:|---:|---:|
| 22 | 1,842 | 1,697,403 | 1,697,403 | 1,945,549 |
| 24 | 4,766 | 11,359,761 | 11,359,761 | 6,094 |
| 26 | 12,486 | 77,956,341 | 77,956,341 | 1,031 |

The residues evaluate the stable specialization \(F=\operatorname{ps}(X)\) at \(q=2\) modulo \(2^{61}-1\). For each join I computed \(F(A)F(B)-L(P_A P_B)\): the subtracted term counts exactly the colorings in which the roots have the same color. Every denominator \(1-2^k\) for \(1\le k\le26\) is invertible, so unequal residues prove unequal stable specializations. There were no ties requiring a cleared-polynomial comparison.

The joining edge is the unique edge whose deletion gives two equal halves, so cutting it recovers the unordered rooted pair. This rules out the hypothesis **within the balanced-edge class at these three orders**. It does not compare these trees against trees lacking a balanced edge or settle Conjecture 2.11 in general.
