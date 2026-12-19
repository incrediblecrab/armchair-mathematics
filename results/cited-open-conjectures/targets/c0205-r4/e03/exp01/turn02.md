REPORT:
**The fixed-point-free involution class is excluded at \((k,n)=(4,12)\).** All 1,392,400 degree-compatible completions were strongly 4-connected, but none had even one critical heavy arc orbit. In every completion, all ten heavy arcs were individually dispensable; the other 44 arcs were critical because deleting one lowers an indegree or outdegree from four to three.

Under the cited degree and forest bounds, the enumeration covers all 81 labeled heavy quotient trees, all four light-arc sheet choices per tree, and every compatible internal adjacency on \(P\) and \(Q\). The count is of normalized completions, not isomorphism classes.

The exact test considered partitions \(V=X\sqcup S\sqcup Y\) with \(X,Y\ne\varnothing\) and \(|S|=3\). No completion had a cut with **zero** arcs from \(X\) to \(Y\), or with **one heavy arc as its sole crossing**. The first would witness failure of strong 4-connectivity; the second would witness failure after deleting that arc. Three deletions suffice: any smaller failing deletion set can be padded to three while preserving an unreachable ordered pair.

As a direct check, the completion with out-neighbor masks `(86,169,312,564,45,30,1173,2154,3649,3458,2881,1922)` (bit \(j\) denotes head \(j\)) passed all \(1+12+66+220=299\) deletion tests. Separate single-arc tests confirmed all ten heavy arcs were dispensable. This rules out the proposed symmetry class, not asymmetric examples or the general \(k\ge3\) analogue.
