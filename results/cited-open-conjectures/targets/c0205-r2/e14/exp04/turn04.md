REPORT:

**No counterexample.** None of the 448 unrestricted two-deletion block pairs admits an expanding filling with a mixed perfect diagonal and all 13 heavy cells critical. Every pair admitted an expanding filling with such a diagonal; the obstruction is **simultaneous criticality**, not connectivity.

The exact certificate is **130 required zero incidences versus 126 available**. Contract a mixed perfect diagonal. If all 13 heavy arcs were critical, the digraph would be minimal: every other arc is already critical by degree. For each heavy arc \(i\to j\), the paper’s two-vertex separator gives shores \(L,R\) with \(|L|+|R|=12\) and only \(i\to j\) crossing. Thus \(L\setminus\{i\}\) requires zeros in column \(j\), and \(R\setminus\{j\}\) requires zeros in row \(i\): **10 incidences per arc**. By Lemma 2.1, the \(L\)-shores are disjoint at a common head, and the \(R\)-shores are disjoint at a common tail. Each of the seven heavy columns and seven heavy rows has exactly \(14-5=9\) zeros in the diagonal-augmented matrix. Even counting row and column incidences separately, \(13\cdot10>2\cdot7\cdot9\). This excludes all 448 pairs regardless of the mixed-block filling.

The fixed-diagonal switch enumeration also found no survivor:

| Switches | Distinct matrices | Passed forest and matching filters | Strong among those | Max critical heavy arcs / required |
|---:|---:|---:|---:|---:|
| 2 | 1,796 | 324 | 160 | 2 / 13 |
| 3 | 23,934 | 9,584 | 3,724 | 2 / 12 |
| 4 | 174,766 | 94,564 | 27,206 | 2 / 11 |
| 5 | 708,823 | 285,684 | 67,088 | 1 / 10 |

A maximizer at each depth passed all 106 vertex-deletion checks directly. The closest switched matrices still had **nine removable arcs out of 49**. The proposed seed repair is therefore ruled out in both searches; this does not settle the general \(k\ge3\) question.
