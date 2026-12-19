REPORT:
**Petersen is the only connected simple cubic graph of diameter at most three that is not \((1,1,2,3)\)-packing colourable.** The exhaustive search found 108 isomorphism classes; the other 107 each had a colouring verified against distances in the original graph.

| Order | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Isomorphism classes | 1 | 2 | 5 | 16 | 34 | 34 | 14 | 1 | 1 | 0 |
| Noncolourable | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| Colourable with the 3-packing empty | 0 | 1 | 3 | 9 | 20 | 19 | 10 | 1 | 1 | 0 |

The enumeration used breadth-first labellings, trying all choices of previously discovered neighbours and assigning consecutive labels to new neighbours. It removed isomorphic duplicates using all breadth-first labellings of each accepted graph. The orders are exhaustive: a cubic graph has even order, and a radius-three ball contains at most \(1+3+6+12=22\) vertices.

For each choice of the 3-packing (empty or a singleton \(z\)), I tested maximal 2-packings \(A\) avoiding it until the remainder was bipartite or all choices failed. Maximality loses no colouring: enlarging \(A\) only deletes vertices from the remainder. Petersen (`IsP@PGXD_`) failed all **100** maximal cases, with a residual odd cycle verified in each. The pentagonal prism passed for all ten singleton choices of \(z\), but not for the empty choice.

The proposed small-diameter cubic route is **exhausted**, not merely negative through order 18. It gives no counterexample to the general statement and does not settle it for other connected subcubic graphs.
