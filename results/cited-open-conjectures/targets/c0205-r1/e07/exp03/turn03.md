REPORT:

**The three-gateway hypothesis is ruled out.** For each of \(\pi=\mathrm{id},(01),(012),(021)\), the exact maximum was **4 of 21 heavy arcs simultaneously critical** in a strongly 3-connected completion with the required degrees. Thus every such completion has at least 17 arcs that can individually be deleted while preserving strong 3-connectivity. These four cases cover all permutations: rotating the group indices identifies the three transpositions, but not the two 3-cycles.

The obstruction appears even for individual arcs. None of the six arcs \(g_i\to x_{i0}\) and \(y_{i0}\to g_i\) admitted a two-vertex separator witness. All four SAT instances requiring 21 witnesses closed by unit propagation. The separate simultaneous-witness computation excluded even five witnesses for each permutation.

**Exact attainment of four:** For \(\pi=\mathrm{id}\), take the planted arcs and the following internal adjacency row masks. Rows are in \(3i+j\) order; bit \(3i+j\) denotes the column with that index within the same block.

```text
X: 38 36 42 400 9 22 385 320 208
Y:  6 304 448 33 41 25 10 324 196
```

Forward and reverse reachability passed for all **232** deletion sets: 1 empty set, 21 singletons, and 210 pairs. Numbering \(X,Y,G\) consecutively from 0, the four critical heavy arcs and their witnessing separators were \(19\to5:\{0,18\}\), \(11\to18:\{15,20\}\), \(12\to3:\{9,19\}\), and \(15\to6:\{3,20\}\). In each case, deleting the arc and its separator makes the head unreachable from the tail. None of the other 17 heavy arcs had such a witness.

This excludes the specified construction, not a counterexample elsewhere for \(k\ge3\).
