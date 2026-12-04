REPORT:

**No counterexample exists at \((n,p,q)=(14,2,2)\).** The rank-gate search gives an unrestricted upper bound of **2,046 sets**, attained by taking at least four of the first six coordinates and at most three of the last eight. Any two members intersect in at least \(4+4-6=2\) of the first six and jointly omit at least \(8-3-3=2\) of the last eight. The family has \(22\cdot93=2,046\) members, so \(w(14,2,2)=1023/8192\).

The gate claim was checked on all \(2^{14}\) masks: for every split and outsider rank, the proposed gate was itself an outsider and dominated every outsider of that rank in every prefix count. Thus a shifted family containing such an outsider must contain the gate. Branching first on split 2 gave these **upper bounds**, not estimates:

| First outsider rank | None | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Branch bound | 2046 | 1844 | 1961 | 1983 | 2046 | 2026 | 2037 | 2042 | 2015 | 1959 | 1643 | 925 |

**Certificate replay.** Generate conflicts from the literal tests \(|x\cap y|<2\) or \(|x\cup y|>12\), propagating a conflict to any pair that can reach it by adjacent left shifts in either argument. Discard self-conflicting masks. Group the remaining 4,944 masks by \((u,W,c)\) as in the log, with coordinate 3 the low bit of \(W\). Conflict was verified constant on every type pair, giving 2,990 types and 1,137,372 unordered conflict edges. Give each type its mask count as weight.

Start with all types available. Stop if their total weight is at most 2,046. Otherwise take the first split in order \(2,3,1,4,0,5\) not escaped by a forced gate. Scan ranks 2 through 12: if the gate is available, recurse after removing its conflict neighbors and marking every split it escapes; before advancing to the next rank, remove **all outsiders of the current rank**. After the scan, the remaining branch is contained in the split product.

When all splits are escaped, order available types by increasing **global weighted conflict degree**, then decreasing type weight, then lexicographic \((u,W,c)\). Greedily build a conflict clique by repeatedly taking the first positive-residual-weight type conflicting with every type already chosen. Charge the minimum residual weight in the clique, subtract it from each member, and repeat until all weights are zero. A valid family can use at most one type per conflict clique, so the sum of charges is an integer upper bound.

There were **135 split nodes, 554 raw-weight stops, and 383 residual covers**. Every cover succeeded on the first ordering; their costs ranged from **1,045 to 2,005**. No further weighted clique search was needed. The turn-4 DFS cover-ledger SHA-256 was `53706da69579c32e9668293ee604cdd7b4d5a7014144a4ec08900758a3852517`. The rank-gate hypothesis therefore succeeds as an exclusion method at this parameter; it does not settle the conjecture for other parameters.
