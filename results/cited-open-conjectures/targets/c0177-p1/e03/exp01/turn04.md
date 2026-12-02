REPORT:
**No counterexample exists in the proposed family.** Every connected graph formed from four or six disjoint pentagons by adding a perfect matching between different pentagons admits a \((1,1,2,3)\)-packing colouring.

| Pentagons | Vertices | Connected quotient types exhausted | Labelled matchings covered |
|---:|---:|---:|---:|
| 4 | 20 | 4 | 66,960,000 |
| 6 | 30 | 49 | 699,539,328,000,000 |

The counts are for matchings on fixed labelled pentagons, not graph isomorphism classes. For every quotient type, the **matching solver returned UNSAT** after blocking layouts covered by valid colourings. Full-graph witnesses were checked against shortest-path distances. For six pentagons, the search also combined colourings of two three-pentagon halves, checking every possible forbidden path across one or two joining edges. A path of length at most three cannot use three matching edges.

For four pentagons, the worst-case minimum of \(|C|+|D|\) was **exactly five**: the blockers covered every matching using at most five high-colour vertices, and some matchings admitted no colouring with four. Thus one high-colour vertex per pentagon does not always suffice, but that conflict never prevents a colouring in either tested family. The hypothesis is ruled out for both proposed parameters; the general question remains unresolved.
