REPORT:
**The boundary-edge hypothesis is ruled out for all three tested values of \(q\).** At \(N=7q+1\), the minimum blue independence number among all \(\mathrm{AP}_4\)-free graphs in the 49-bit periodic family is exactly \(2q+1\), one above the counterexample target.

| \(q\) | \(N\) | Minimum \(\alpha\) | Target \(\alpha\le\) | Independent-set clauses | Verified RUP additions |
|---:|---:|---:|---:|---:|---:|
| 3 | 22 | 7 | 6 | 336 | 9,862 |
| 4 | 29 | 9 | 8 | 394 | 10,875 |
| 5 | 36 | 11 | 10 | 254 | 7,982 |

For each \(N\), the 245 distinct path clauses forbid precisely the blue triples \(ad,bd,bc\) with \(a<b<c<d\) and \(d-a\le7\); larger spans have red \(ad\). Each independent-set clause requires a blue pair in a verified \((2q+1)\)-vertex set. The resulting formula was UNSAT in each case, with every proof addition independently checked by unit propagation. Thus every path-free table leaves a red \(K_{2q+1}\).

The minima are attained by taking \(q\) consecutive seven-vertex blocks and a final singleton. In each block, label vertices \(1,\ldots,7\) in order; color triangles \(236\) and \(457\), edge \(67\), and edges \(12,13,14,15\) blue. All other edges are red. Direct enumeration found zero blue ordered \(\mathrm{AP}_4\) copies in each case. This eliminates the proposed family at these parameters, not Conjecture 4.22 in general.
