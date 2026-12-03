REPORT:
No counterexample. For every inequivalent shift tested at \(q=3,4,5,7\), the exact maximum is \(2^{2q+1}\) members, giving density \(2^{-|B|}\). In the first case, \(q=3,d=1\), the maximum is **128**, so 129 is impossible.

| \(q\) | Singer line \(L\) | Inequivalent shifts tested | Upper bound if every hole has multiple placements | Exact maximum |
|---:|---|---:|---:|---:|
| 3 | 0,1,3,9 | 2 | 124 | 128 |
| 4 | 0,1,4,14,16 | 3 | 312 | 512 |
| 5 | 0,1,3,8,12,18 | 5 | 638 | 2,048 |
| 7 | 0,1,3,13,32,36,43,52 | 10 | 2,386 | 32,768 |

The certificate uses the paper’s intersection condition directly. For a hole \(H=G\setminus S\), let \(P(H)=\{i:H\subseteq D+i\}\). Two members are compatible exactly when their placement sets intersect. If any hole has \(P(H)=\{i\}\), every hole must lie in \(D+i\). This gives at most \(2^{2q+1}\) members, attained by taking **all** subsets of \(D+i\) as holes.

For the other case, I enumerated all subsets of pairwise intersections of distinct \(D\)-translates, deduplicated the holes, and counted the weight of each exact placement set. Fixing a selected placement set \(P\) of minimum cardinality leaves only classes \(Q\) with \(Q\cap P\ne\varnothing\) and \(|Q|\ge |P|\). Summing their weights sufficed for \(q\ge4\). For \(q=3\), grouping pairwise disjoint placement sets and counting only the largest weight per group gave bounds **124** for \(d=1\) and **114** for \(d=2\). Thus every tested extremizer is canonical, not merely tied in size.

This route is also ruled out for \(q\ge8\): the \(v=q^2+q+1\) pairs of translates sharing a line intersect in at most \(q+2\) points, and every other pair intersects in at most four. The total number of multiply placed holes is therefore at most \(v2^{q+2}+8v^2\). At \(q=8\) this is \(117384<131072\); its ratio to \(2^{2q+1}\) decreases thereafter because \(v/2^q\) decreases. The two-line construction supports the conjectured bound but does not settle it for general \(B\).
