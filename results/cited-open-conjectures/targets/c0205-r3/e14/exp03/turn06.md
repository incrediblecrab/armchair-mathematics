REPORT:

**All four Boolean-lattice cases are excluded at \(k=3\).** No strongly 3-connected completion with the prescribed degree types makes all 12 fixed heavy covers critical. Each exclusion has a checked SAT refutation, not a timeout. This rules out the proposed family; it neither challenges the \(k=2\) theorem nor settles the general \(k\ge3\) question.

| Extras | Rank-2 shape | Bounds on maximum simultaneously critical fixed covers, out of 12 | Fewest removable heavy arcs observed / total heavy |
|---:|---|---:|---:|
| 6 | Star | 3–8 | 17/17 |
| 6 | Path | 4–8 | 17/17 |
| 8 | Star | 7–8 | 15/15 |
| 8 | Path | 5–10 | 15/15 |

The lower endpoints are attained; the upper endpoints are proved. The last column is an observed score, not a proved minimum. Each scored graph passed all 254 vertex-deletion checks at order 22 or all 301 at order 24.

**A local obstruction suffices.** Label each core subset by its four-bit mask. For the star, the four covers \(1\to3,\ 1\to5,\ 2\to3,\ 4\to5\) cannot all be critical. For the six-extra path, an incompatible set is \(1\to3,\ 2\to3,\ 2\to6,\ 4\to6\); for the eight-extra path, add \(4\to12\). Each test required a sole-crossing partition for every listed cover **in the same graph**, with at most two separator vertices drawn from anywhere in the graph and the shared-endpoint shore disjointness of Lemma 2.1. A second solver’s refutations were checked by reverse unit propagation: respectively 363 and 11,926 proof additions for the six- and eight-extra stars, and 564 and 14,732 for the paths. Requiring all 12 witnesses remained UNSAT in every case even after dropping the extra-vertex types and relaxing the core degree equalities to lower bounds.

For a concrete check on the score, the best observed eight-extra path graph had 84 arcs, 69 critical and 15 removable. Its outgoing-neighbor masks in vertex order \(0,\ldots,23\), with bit \(v\) denoting head \(v\), are:

```text
278, 8389160, 8389704, 67712, 4198496, 3154048, 278656, 688128,
1054208, 8529920, 6309888, 2195456, 155648, 819200, 622592, 458752,
4161, 4210696, 526344, 262336, 263, 1328, 4628, 1056771
```

After deleting \(1\to3\), three bypasses have interiors \((5,13,18)\), \((23,0,2)\), and \((9,17)\). They are pairwise disjoint, so no deletion of two other vertices destroys all three. This graph is therefore **not** a counterexample.
