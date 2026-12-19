REPORT:

**No counterexample found.** At \(k=3\), the best matching left **8 dispensable edges outside the matching at \(n=11\)** and **9 at \(n=12\)**. Both contractions had no \((3,3)\) vertex and exactly one vertex high in both directions. They failed on arc-minimality, not connectivity.

| \(n\) | Best gap after 5,000 random thinnings | Best gap after local search | Dispensable edges covered by best matching | Strongly connected after deletions of size 0, 1, 2 | Critical arcs / total |
|---|---:|---:|---:|---|---:|
| 11 | 11 | 8 | 1 of 9 | 1, 11, 55 | 31 / 39 |
| 12 | 13 | 9 | 1 of 10 | 1, 12, 66 | 34 / 43 |

One closest order-11 example is reproducible from bipartite row masks `(527,59,29,30,1047,1824,1632,1488,484,1696,968)` and matching columns `(2,1,4,3,0,5,9,7,6,10,8)`. Bit \(j\) denotes column \(j\); vertex \(i\) is row \(i\) contracted with its matched column. An explicit witness **against** minimality is the arc \(0\to3\). After removing it, three internally disjoint alternatives remain:
\[
0\to1\to3,\qquad 0\to4\to2\to3,\qquad 0\to6\to8\to10\to3.
\]
Thus any two vertex deletions that spare the endpoints leave a replacement for the arc.

The exact search also excluded every admissible thinning of **55 of 462** labeled cyclic six-shift parents at order 11 and **72 of 924** at order 12 (including two nonexpanding parents). The other parents were not resolved. Independent local searches reached the same positive gaps, so this search strategy looks unpromising at these orders. The evidence is consistent with the \(k=3\) analogue, but does not prove it even at either order.
