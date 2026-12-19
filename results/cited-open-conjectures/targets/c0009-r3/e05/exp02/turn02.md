REPORT:
**None of the 500 prescribed rank words admits an avoiding coloring of \(K_{28}\).** This rules out both batches as counterexamples to Conjecture 4.7 at \((4,10)\).

| Obstruction | Batch 1 (100 words) | Batch 2 (400 words) |
|---|---:|---:|
| Fixed red edges already contain a reflective \(P_4^{\mathrm{alt}}\) | 96 | 396 |
| Avoiding red paths forces all ten edges of a blue perimeter | 0 | 4 |
| Remaining cases independently checked UNSAT by exhaustive branching | 4 | 0 |

For each \(i<j<k<l\), the red test checked both paths \(i,l,j,k\) and \(l,i,k,j\). Every increasing blue path on ten vertices must visit ranks \(1,\ldots,10\) in order, so its perimeter requires exactly its nine path edges and its closing edge. Other rank-skipping edges can safely be fixed blue: they cannot create a blue ten-perimeter, and recoloring them blue cannot create a red path. For the four branch-checked words, 292 perimeter clauses in total sufficed; the independent checks closed all branches in nine conflict leaves altogether.

The result is consistent with the conjectured value \(28\), but does not prove it: other height-ten rank words and colorings of greater height remain untested.
