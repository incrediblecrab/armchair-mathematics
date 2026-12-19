REPORT: No counterexample exists at any depth of the specified two-port grammar. Edge restoration was feasible unrestrictedly if and only if it was feasible with four colours. This rules out the hypothesis, not a counterexample outside the grammar.

The 3,840 oriented seed deletions gave exactly ten signature pairs. Across all cubic templates through order 10, I computed the joint boundary relations for 558 two-edge-cut-set orbits and 1,977 three-edge-cut-set orbits. Applying all 86 unary and 789 binary operators to the seed signatures, with both attachment orientations, produced **no new signature**. Thus the same ten pairs cover every depth by induction.

The exact fixed point is below. Bits 0–6 encode `0011, 0012, 0110, 0112, 0120, 0122, 0123`, respectively, in tuple order `(u,v,x,y)`.

| Four-colour mask | Unrestricted mask | Smallest order |
|---:|---:|---:|
| 0 | 0 | 12 |
| 3 | 3 | 4 |
| 63 | 127 | 10 |
| 92 | 92 | 6 |
| 99 | 99 | 10 |
| 107 | 107 | 10 |
| 115 | 115 | 10 |
| 123 | 123 | 10 |
| 124 | 124 | 8 |
| 127 | 127 | 6 |

The only palette gap is real but cannot obstruct restoration: `(63,127)` loses only the all-distinct state `0123` at four colours. Restoring \(uv\) requires \(x=v\) and \(y=u\), hence state `0110` (mask bit of value 4). That bit agrees in every row.
