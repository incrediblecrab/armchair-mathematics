REPORT:

**A first collision at 18, 19, or 20 vertices is ruled out.** The exhaustive search found no modular tie at any of the three orders.

| Vertices | Unlabeled trees tested | Distinct residues | Tied buckets |
|---:|---:|---:|---:|
| 18 | 123,867 | 123,867 | 0 |
| 19 | 317,955 | 317,955 | 0 |
| 20 | 823,065 | 823,065 | 0 |

Each tree was enumerated once, using either the multiset of branches at its unique centroid or the unordered pair of rooted halves at its centroid edge. The rooted proper-coloring recurrence evaluated the **stable** specialization as a rational function at \(q=2\) modulo \(2^{61}-1\). This evaluation is defined: \(2\) has order \(61\), so no denominator \(1-2^k\) vanishes for \(1\le k\le20\). Equal stable specializations must therefore give equal residues. Since every bucket was a singleton, no full numerator comparison was needed.

Different orders cannot collide either: in edge inclusion–exclusion, the empty edge subset contributes \((1-q)^{-n}\), while every nonempty subset has fewer than \(n\) components and hence lower pole order at \(q=1\). Together with the paper’s reported check through 17, this verifies Conjecture 2.11 **through 20 vertices**, not in general.
