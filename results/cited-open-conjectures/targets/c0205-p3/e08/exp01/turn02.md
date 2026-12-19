REPORT:

**The \((n,k,p,d,q)=(14,4,0,7,4)\) profile is exhausted: no joint-free counterexample exists in it.** There were 632 color-preserving heavy-forest orbits and 2,325,622 orbits after allocating unused zeros. Only four survived the first two leaf tests; none survived the third. No mixed-block completion, diagonal matching, or digraph deletion check was needed. This excludes the specified profile, not the general \(k\ge3\) analogue.

**Decisive obstruction.** Every leaf of the heavy forest would need at least three unused zeros. To see why, orient the matrix so the leaf is a slack row, transposing if necessary. Its six ones are the heavy pivot and five tight-column entries. If the leaf has \(u\) unused zeros, its sole-entry witness has \(9-u\) columns and \(2+u\) rows. The columns outside the witness are the five tight columns just named and \(u\) additional columns. Every other witness row must place all its ones outside. For \(u\le2\), these other rows must be slack: a tight row needs at least four slack-column ones, but at most two slack columns are outside.

- **\(u=0\):** The other slack row needs six ones in five columns.
- **\(u=1\):** The two other rows must both use all six outside columns. If all six are tight, both rows are isolates; two isolates would leave a third tree of order 12, exceeding the bound of 9. Otherwise the rows are identical and share a heavy one. In a sole-entry witness for that one, the twin row is outside the witness. Adding the twin and removing the pivot column gives a forbidden zero rectangle of side sum 11. Its column side is nonempty because a slack pivot column has only eight zeros and cannot support a width-one witness.
- **\(u=2\):** All four witness rows are slack. A tight column has at most three slack-row zeros: it needs five ones, at most one from the tight–tight matching. Thus none of the seven witness columns can be tight. They are exactly the seven slack columns, forcing the three other witness rows to be isolates.

There are only \(14\cdot8-11\cdot9=13\) unused zeros. With no isolate, the three trees have at least six leaves and need at least 18. With one isolate, it consumes eight zeros, leaving five for at least four leaves. Thus the local obstruction also gives a direct check on the exhaustive result.

**Orbit counts.** “Allocated” counts all weak compositions of \(9-v\) unused zeros on each order-\(v\) tree, modulo color-preserving isomorphism. The next column requires heavy degree at most five, reserving a mixed one for the diagonal on each slack line. The final columns successively impose the indicated minimum \(u\) on every leaf.

| Component orders | Bare | Allocated | Degree \(\le5\) | \(u\ge1\) | \(u\ge2\) | \(u\ge3\) |
|---|---:|---:|---:|---:|---:|---:|
| 1+4+9 | 140 | 4,480 | 4,416 | 0 | 0 | 0 |
| 1+5+8 | 122 | 25,680 | 25,584 | 0 | 0 | 0 |
| 1+6+7 | 104 | 57,782 | 57,726 | 18 | 0 | 0 |
| 2+3+9 | 56 | 7,168 | 7,168 | 0 | 0 | 0 |
| 2+4+8 | 34 | 53,504 | 53,504 | 0 | 0 | 0 |
| 2+5+7 | 34 | 172,416 | 172,416 | 156 | 0 | 0 |
| 2+6+6 | 15 | 122,400 | 122,400 | 222 | 0 | 0 |
| 3+3+8 | 34 | 37,488 | 37,488 | 0 | 0 | 0 |
| 3+4+7 | 34 | 302,336 | 302,336 | 432 | 0 | 0 |
| 3+5+6 | 30 | 600,192 | 600,192 | 2,124 | 0 | 0 |
| 4+4+6 | 14 | 392,480 | 392,480 | 1,968 | 0 | 0 |
| 4+5+5 | 15 | 549,696 | 549,696 | 4,232 | 4 | 0 |
| **Total** | **632** | **2,325,622** | **2,325,406** | **9,152** | **4** | **0** |

To reproduce the counts, take both bipartite colorings of every unlabelled tree of orders 1–9, including the singleton. Canonicalize each weighted tree by its least center-rooted encoding, retaining colors and sorting child encodings. Form unordered triples with exactly seven lines of each color. The last four orbits are all \(P_4+P_5+P_5\): each leaf has two unused zeros, and the one remaining zero can occupy any of the four color-distinguished positions on \(P_4\). Every one of these orbits therefore fails the \(u=2\) witness test.
