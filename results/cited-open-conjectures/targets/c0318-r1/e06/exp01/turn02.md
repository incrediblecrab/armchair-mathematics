REPORT: The exact maximum for a **fan-free intersecting family of 11-gon triangulations is 1,428**. Orbit peeling succeeded without using the two bins of slack. No counterexample exists in this class.

The computation peeled all 4,851 nonfans in 227 dihedral orbits. At each step, the certificate partitions every surviving triangulation sharing a chord with the representative, including the representative itself, into bins of pairwise chord-disjoint masks. An intersecting family can use at most one mask per bin. Taking the first orbit met by the family and mapping one of its members to the representative makes that step’s bound apply to the whole family.

| Anchor ears | Orbits peeled | Largest bin count |
|---:|---:|---:|
| 2 | 35 | 1,428 |
| 3 | 112 | 1,369 |
| 4 | 73 | 757 |
| 5 | 7 | 70 |

The first anchor attained the largest bound: 429 masks contained both ears, 999 contained each ear alone, and 996 contained neither. The two exclusive sides matched perfectly, and all 996 neither-ear masks entered distinct compatible bins, leaving exactly \(429+999=1,428\) bins. Every orbit passed on its first ear pair without a retry. The saved orbit order and bin masks were replayed, verifying exact coverage and pairwise disjointness in every bin; the residual pool was empty. Certificate: `/tmp/kalai11-rxhrgxwo.json.gz`, uncompressed SHA-256 `6aacaa695647da333581238654703c123c9fa585c881cc475d4b66938d2ebf1a`.

The bound is attained by taking all triangulations containing \(v_0v_2\) and deleting the fans at \(v_0\) and \(v_2\). Those are the only two fans containing that chord, so exactly \(C_8-2=1,428\) members remain, all sharing \(v_0v_2\). This settles the fan-free hypothesis, not the unrestricted conjecture.
