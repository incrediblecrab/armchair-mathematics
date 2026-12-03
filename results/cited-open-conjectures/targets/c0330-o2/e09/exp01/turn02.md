REPORT: The omission-distance hypothesis succeeds at both \((k,m)=(5,13)\) and \((6,13)\). No counterexample exists in either slice, using the supplied reductions to \(\Delta(\overline G)\le9\). The general conjecture remains open.

| \(k\) | \(\operatorname{sat}(13,P_k)\) | Complement edges needed for strict improvement | Distances left before the anchor count | Anchor edge bound under strict improvement |
|---|---:|---:|---|---:|
| 5 | 11 | 68 | \(0,1,2,3\) | \(67\) |
| 6 | 12 | 67 | \(0,1,2\) | \(\lfloor127/2\rfloor=63\) |

The overlap bound excludes distances 4 and 5 in both cases. At distances 7 and 8, the cross block needs at least 45 and 54 edges, respectively. Exact maximum-flow calculations give maxima of 42 and 49 if no edge has cross-degree at least seven at both ends. Repairing such an edge leaves **no** omission profile compatible with the distances of the two original omissions.

For \(k=6\), enumeration of the six path positions gives zero placements compatible with the tight overlap at either distance 3 or 6. For \(k=5\), distance 6 admits exactly two cross-edge repair profiles, counting omitted vertices in \((C,A,B,T)\): \((0,2,5,1)\) and \((0,5,2,1)\). Each forces both vertices of \(C\) to see five vertices of one block. At most three can see both: at least three of the six block vertices belong to the tight \(\overline{P_5}\) core, so each already has six opposite-block neighbors and at least two core neighbors. Seeing both vertices of \(C\) would give degree at least ten. This eliminates both profiles.

The remaining distances give the contradictory anchor bounds in the table. Thus, for every \(s\ge4\), the saturation numbers at \(n=s+13\) are exactly \(\binom{s}{2}+13s+11\) for \(k=5\) and \(\binom{s}{2}+13s+12\) for \(k=6\).
