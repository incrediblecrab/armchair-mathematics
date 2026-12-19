REPORT:

**No counterexample exists in the signed-cover family at \((k,\nu)=(5,18)\).** The enumeration covered all 16 unlabeled connected 4-regular bases on nine vertices, with 1,024 switching-normalized signings per base. Their labeled base count was independently checked as 1,024,380.

| First decisive outcome | Signings |
|---|---:|
| Failed diameter test | 0 |
| Failed pool test | 16,376 |
| Passed both filters but had an unmatchable 8-set | 0 |
| Passed both filters and had a dispensable edge | 8 |
| Minimally 5-extendable | 0 |

The pool rejection is a necessary-condition test, not a heuristic. For a distance-three pair \(x,y\) in the complement \(H\), a residual perfect matching forced to use \(xy\) must place its other three edges entirely within the two disjoint neighborhoods \(N_H(x),N_H(y)\); otherwise a two-edge switch avoids \(xy\). Since each neighborhood has size five, the six vertices split \(2+4\). Every cross-pool pair must be an \(H\)-edge, or a three-edge switch avoids \(xy\).

**All 108 edges were dispensable in each of the eight survivors.** Exact subset DP gave \(\min_{|S|=8}p(S)=12\) in each graph. Across all 43,758 residual 8-sets per graph, no edge \(xy\) satisfied the deletion-witness condition \(p(S)=p(S\setminus\{x,y\})>0\) with \(p(V\setminus S)>0\).

For a reproducible deletion check, take parallel base edges `01 02 03 04 15 17 18 26 28 58 67` and crossed edges `27 34 35 36 47 48 56`, where `ij` denotes \(\{i,j\}\). Label the copies of \(i\) by \(2i,2i+1\), add all rungs to \(H\), and set \(G=\overline H\). After deleting edge \(\{0,3\}\) from \(G\), the exact minimum perfect-matching count over **all** residual 8-sets was **8**, attained on \(\{0,1,2,3,4,11,15,17\}\). Thus the deletion still lets every 5-matching extend. This excludes the proposed family, not the conjecture in general.
