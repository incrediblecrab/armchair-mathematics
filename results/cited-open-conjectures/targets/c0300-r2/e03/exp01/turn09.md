REPORT:

No counterexample. For every eligible edge deletion from a simple planar cubic core through order 22, I found eight independent sets covering each vertex exactly three times, with the two ports together in either one or two sets. Thus the same patch distribution satisfies both extension tests: \(1/8\le x\le1/4\). Neither path length produces a fractional counterexample in this range.

The five listed tight patches have **no eligible port pair**. In patches 1–3, \((12,13)\) and \((14,15)\) are adjacent; the other four pairs are noncofacial. Patch 4’s only pair, \((14,15)\), is noncofacial. Patch 5 has no degree-two vertices. Cofaciality was tested by adding the port edge and checking planarity.

| Cubic-core search through order 22 | Certified deletion records |
|---|---:|
| 3-connected cores | 36,513 |
| Other connected bridgeless cores | 13,918 |
| Deleted edge was a bridge | 21 |
| Core had a bridge, but a different edge was deleted | 1,466 |
| Disconnected cores | 400 |
| **Total** | **52,318** |

These are search records, not distinct isomorphism classes. The search used dual triangulations for 3-connected cores, two-terminal decompositions for other bridgeless cores, and separately enumerated bridge lobes and disconnected components. No independence-number filter was used. All 36,513 records from 3-connected cores admitted \(x=1/8\). For the prisms \(C_k\square K_2\), \(4\le k\le11\), the exact interval was \([0,1/4]\) for both rim and rung deletions.

**The length-three threshold is sharp.** Take the 14-vertex core with graph6 `M}GWOGA?WC?H?I?D_` and delete edge \((0,1)\). Its exact port interval is \([1/4,3/8]\). All 526 independent sets satisfy
\[
\mathbf1_{\{0,1\}\subseteq I}\ \ge\ |I\cap\{0,1,2,3,4,5\}|-2,
\]
so the demands force \(x\ge6(3/8)-2=1/4\). The tickets below, restricted to the patch, attain \(1/4\). Copying vertex 0’s membership onto vertex 1 attains \(3/8\), since the ports have identical neighborhoods.

Add the path \(0-14-15-1\). Eight hexadecimal independent-set masks, with bit \(v\) denoting vertex \(v\), are `2593 2593 a521 5a62 5a4c 5a4c 8098 8024`. Every vertex occurs three times. For indicator weights on \(\{0,1,2,3,4,5,14,15\}\), enumeration of all 1,218 independent sets gives \(\alpha_w=3\). Hence \(8\alpha_w=24=3w(V)\): **\(\chi_f=8/3\) exactly**, even though \(\alpha=7>3n/8=6\).

The hypothesis is ruled out for the tested families. The evidence supports sharpness of the conjectured fractional bound, not a proof for larger graphs or a test of the historical attribution.
