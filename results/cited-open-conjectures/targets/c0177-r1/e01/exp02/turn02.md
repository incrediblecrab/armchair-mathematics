REPORT:
**No counterexample occurs among the connected cyclic two- or three-sheeted covers of Petersen.** All 63 nonzero shift vectors for \(p=2\) and all 728 for \(p=3\) yielded a \((1,1,2,3)\)-packing colouring. Each SAT witness was independently checked against distances in the cover itself. The controls behaved as expected: Petersen was UNSAT (108 checked RUP additions ending in the empty clause), and its bipartite double cover needed only the two 1-colours.

Preserving the most pentagons did not produce an obstruction. All 15 double-cover vectors attaining 16 pentagons and all 30 triple-cover vectors attaining 24 pentagons were colourable. For an explicit maximum example at each order, use outer edges \(a_i a_{i+1}\), inner edges \(b_i b_{i+2}\), and spokes \(a_i b_i\), with indices modulo five. Give only \(b_4\to b_1\) shift \(+1\); all other edges preserve the sheet. The following certificates list colours in increasing sheet order within each vertex, with blocks ordered \(a_0,\ldots,a_4,b_0,\ldots,b_4\). `A` and `B` are the two 1-colours.

| Sheets | Verified colouring |
|---|---|
| 2 | `AA BB A3 BA 3B B2 2A 2B AB BA` |
| 3 | `B3B ABA 323 BAA AB2 2AA BA2 ABB ABB BAA` |

This exhausts the proposed family. It does not settle the general subcubic question.
