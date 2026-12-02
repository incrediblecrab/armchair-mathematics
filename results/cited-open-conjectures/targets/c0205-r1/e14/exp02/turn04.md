REPORT:
**No counterexample exists in the \((k,n,h)=(4,16,12)\) layer.** All **69** colored four-path shapes, representing **29,652,134,400** labelled heavy forests, failed to admit a covering join. No candidate reached the interface-bijection test.

The obstruction is simultaneous criticality. On 68 shapes, at most eight of the twelve heavy arcs could have a pure witness even when each arc was allowed its own degree-feasible interior. The sole exception had path orders \(3,3,5,5\), with opposite endpoint colors for the two paths of each order. All twelve arcs were individually supportable there, but a single pair of interiors could support only four. Across all shapes, imposing the necessary boundary condition \(|N^\pm(U)|\ge4\) on the pure subsets made even five simultaneous marks infeasible.

**Four is sharp on the four-path shapes.** An attaining digraph has \(X=0,\ldots,7\), \(Y=8,\ldots,15\), and successor masks (bit \(j\) denotes an arc to \(j\)):
```
[32818, 141, 201, 4292, 2083, 275, 156, 108, 59393, 29698, 29186, 34060, 26128, 5680, 35168, 3008]
```
Its \((d^+,d^-)\) pairs are \((4,5)\) on \(X\) and \((5,4)\) on \(Y\). It passed all **697** deletions of at most three vertices. Its four critical heavy arcs, with separators after arc deletion, are \(12\to4:\{1,13,14\}\), \(13\to5:\{1,4,14\}\), \(14\to6:\{1,11,15\}\), and \(15\to7:\{1,6,11\}\). Deleting **any one of the other eight** heavy arcs still passed all 697 checks, so this graph is not minimal.

This closes the proposed layer, not the general \(k\ge3\) question.
