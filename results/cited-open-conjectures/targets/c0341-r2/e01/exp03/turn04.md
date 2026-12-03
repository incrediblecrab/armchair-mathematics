REPORT:

**No counterexample exists in the specified disk family.** Every admissible gluing has an exact \((7:3)\)-coloring, so \(\chi_f\le 7/3\) directly from the definition. This rules out the proposed obstruction within the search limits; it does not settle Conjecture 1 in general.

| Disk family | Disk classes | Gluings with odd girth \(\ge 9\) | Rejected for odd girth \(<9\) |
|---|---:|---:|---:|
| Boundary \(C_8\) remains chordless | 1,071 | 18,251,984 | 100,672 |
| Also allowing added boundary chords | 1,123 | 19,496,102 | 681,962 |

The second row includes the first. Counts use ordered disk representatives and all 16 boundary rotations and reflections, not isomorphism classes of unions.

**One boundary distribution works for every oriented chordless disk.** Label the boundary \(0,\ldots,7\) cyclically. The seven equiprobable color classes meet it in the following multiset:
\[
\{0,3\},\quad \{1,4,6\},\quad
\{0,2,4,6\}\ \text{twice},\quad
\{2,5,7\},\quad \{1,3,5,7\}\ \text{twice}.
\]
Exact enumeration checked extensions on the original disk edges: every vertex receives three colors and adjacent vertices receive disjoint triples. Using this distribution on both sides matches all 47 boundary probabilities, including the zeros. When chords are allowed, no single signature works for the entire census, but **every admissible gluing still shares at least 32 of the 79 seven-color boundary signatures**.

The antipodal statistic also shows why the proposed separation fails. With marginals normalized to \(3/7\), the exact attainable intervals were \([1/7,2/7]\) for 572 disk–antipode pairs, \([1/7,3/7]\) for 3,794, and \([2/7,3/7]\) for 126. All contain \(2/7\). The conclusion rests on the full boundary matches, not merely on that interval overlap.
