REPORT:

**No counterexample at \((8,5)\) in the specified flip neighbourhood.** Exactly 6,006 distinct 79-blue-edge cores avoided both forbidden patterns. None extended to 30 vertices at any insertion rank: all 180,180 core–gap 2-SAT instances were unsatisfiable.

| Flips from the 29-vertex seed | Colourings tested | Red \(\mathrm{MC}_8\)-free | Avoid both patterns | Satisfiable gaps / tested |
|---|---:|---:|---:|---:|
| Delete two blue edges | 3,240 | 55 | 55 | 0 / 1,650 |
| Delete three blue edges, add one seed-red edge to blue | 27,729,000 | 65,440 | 5,951 | 0 / 178,530 |

The 81-blue-edge seed itself had **0 red cycles among 4,292,145 eight-subsets** and **0 standard blue paths among 118,755 five-subsets**, using only the traversal \(a,e,b,d,c\) for \(a<b<c<d<e\). This certifies \(R_{\mathrm{ord}}(\mathrm{MC}_8,\mathrm{AP}_5)\ge 30\), the conjectured lower bound.

Allowing one repair produced 5,951 additional avoiding cores but no viable insertion. The link tests imposed no degree restriction, so the exclusion holds for every colouring of the new incident edges. This neighbourhood is exhausted; the result is consistent with equality at 30 but does not prove it.
