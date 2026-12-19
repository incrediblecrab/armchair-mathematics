REPORT:

**No counterexample survived.** At \(k=3,n=15\), the exact search excludes all four one-remainder profiles allowed by the research log’s structural reductions, up to reversing all arcs. The single high–high diagonal hypothesis is therefore ruled out in this regime. The zero-remainder case at \(n=15\) and the general \(k\ge3\) question remain open in this search.

| Profile \((p,q,\ell,h)\) | Marked forest classes after preliminary bounds | Exact outcome |
|---|---:|---|
| \((7,7,2,13)\) | 12,187 | 11 lacked a cut for some heavy arc; 11,945 failed shore-size packing. For each of the remaining 231, none of the 882 labeled light matchings supported compatible shores. |
| \((7,7,3,14)\) | 887 | All 887 failed shore-size packing for each of the four light patterns of cover number at least two. |
| \((7,7,2,14)\) | 887 | All failed shore-size packing, allowing the surplus high degree wherever feasible. |
| \((6,8,2,14)\) | 506 | All failed the same test, again without fixing the surplus degrees. |

The decisive obstruction was **simultaneous criticality**, not failure to find individual cuts. A heavy arc needs to be the sole entry from \(X\) to \(Y\), with \(|X|+|Y|=13\). At a common head of heavy degree \(d\), the \(X\) shores must be disjoint and avoid both the head and its at least \(4-d\) other in-neighbors, so their sizes sum to at most \(10+d\). The dual bound holds for \(Y\) shores at a common tail. For the opened six-cycle with two five-vertex paths, all 13 heavy arcs had locally completable cuts. Yet only eight of 882 light placements survived the initial disjointness test; they formed two symmetry classes, and both joint cut systems were UNSAT.

No digraph reached the 121 vertex-deletion checks. These exclusions support the \((3,3)\)-vertex conclusion in the tested regime; they do not prove it in general or challenge the \(k=2\) theorem.
