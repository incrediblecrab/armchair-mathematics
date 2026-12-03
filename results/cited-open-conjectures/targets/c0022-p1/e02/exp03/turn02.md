REPORT:

**No counterexample: all 93 proposed Cayley graphs fail distance-regularity in shell 2.** For each \(n=11,12,13\), the same 31 nonempty inverse-closed generator unions give the same exact exclusions.

For a generator set \(S\), I computed the coefficient of each target \(g\) in \((\sum_{s\in S}s)^2\) by exact character-table multiplication in \(2.S_n\). This counts ordered factorizations \(g=st\) with \(s,t\in S\). Every target below projects to neither the identity nor a generator type, so a positive coefficient puts it in shell 2 and equals its number of neighbors in shell 1.

| Generator choice | Unions per \(n\) | First target: counts on its two lifts | Second target: counts on its two lifts |
|---|---:|---|---|
| One 5-cycle lift class; other types arbitrary | 16 | \((5,5): (2,0)\) | \((9): (9,0)\) |
| Both 5-cycle lift classes; other types arbitrary | 8 | \((5,5): (4,4)\) | \((9): (18,18)\) |
| One 3-cycle lift class only | 2 | \((3,3): (2,0)\) | \((5): (5,0)\) |
| Both 3-cycle lift classes only | 1 | \((3,3): (4,4)\) | \((5): (10,10)\) |
| Double transpositions only | 1 | \((2,2,2,2): (12,12)\) | \((5): (10,10)\) |
| Double transpositions and one 3-cycle lift class only | 2 | \((2,2,2,2): (12,12)\) | \((3,2,2): (14,14)\) |
| Double transpositions and both 3-cycle lift classes only | 1 | \((2,2,2,2): (12,12)\) | \((3,2,2): (16,16)\) |

Target types denote disjoint cycles on consecutive letters, fixing the rest; their two lift counts are listed larger first. **Each row compares two unequal positive counts**—no exclusion relies on treating a zero-count lift as a shell-2 vertex.

The enumeration is exhaustive: each projected generator type is one \(A_n\)-class. Above an \(r\)-cycle for \(r=3,5\), the lifts of orders \(r\) and \(2r\) give two separately selectable classes. Above a double transposition the two lifts are inverses, so both or neither must be selected. These choices are also \(2.S_n\)-invariant, justifying the ambient character-table calculation. There are thus \(4\cdot4\cdot2-1=31\) choices per \(n\). None reaches the cosine-score test; this rules out the proposed family, not the endpoint conjecture.
