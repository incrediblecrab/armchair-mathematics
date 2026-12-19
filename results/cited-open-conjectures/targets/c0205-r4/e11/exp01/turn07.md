REPORT:
**No counterexample at \((k,n)=(4,15)\) under the stated structural reductions.** Across all three surviving profiles, zero packed heavy-forest types admit the required rectangles jointly, even before choosing a diagonal.

| Profile \((p,q,\ell,h)\) | Forest types | Forest/light-pattern cases | Some heavy arc has no rectangle | Jointly UNSAT |
|---|---:|---:|---:|---:|
| \((7,8,4,12)\) | 169 | 169 | 82 | 87 |
| \((7,8,4,13)\) | 4 | 4 | 0 | 4 |
| \((7,8,5,13)\) | 4 | 16 | 0 | 16 |

The test follows from the deletion definition: a critical heavy arc must be the sole crossing from \(X\) to \(Y\) after deleting three vertices, so \(|X|+|Y|=12\). In the adjacency matrix with the diagonal added, this gives a rectangle whose only entry equal to one is that arc. The search allowed every admissible mixed-block margin and required a rectangle for **every** heavy arc in the same matrix. All six planted three-tree types failed: three locally and three jointly. Across all profiles, the 107 joint UNSAT results were checked by replaying **31,930 RUP additions**; no case timed out or remained unresolved.

An independent packing and max-flow check isolates the obstruction in the last forest to survive the coarse sieve. Its high-row masks are `(1,1,2,2,14,16,16,112)`, with columns numbered from zero. For four of the seven placements of the degree-seven matrix column, at least one of the arcs \((4,2),(4,3)\) has no rectangle. For the other three placements, their head shores are forced to be \(\{2,5,6\}\) and \(\{3,5,6\}\). They overlap, contrary to the disjointness required for heavy arcs with a common tail.

This rules out the proposed order-15 search space for \(k=4\). It is consistent with the \((k,k)\)-vertex conclusion, but does not settle it for \(k\ge3\) or challenge the \(k=2\) theorem.
