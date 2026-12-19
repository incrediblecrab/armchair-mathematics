REPORT:

**There is no 29-vertex counterexample.** The exhaustive search enumerated all **5,469,566,585** nonisomorphic trees by their unique centroid and pooled them across all branch-size profiles. At \(q=3\) modulo \(p=2^{61}-1\), it found **5,469,566,578 distinct residues**. Exactly seven pairs tied, all seven had different centroid branch-size profiles, and all seven separated at \(q=2\) modulo the same prime.

Each tie also has a small exact witness from the coloring definition. The last column gives the two counts of proper colorings at the **first** weight where they differ.

| Shared residue at \(q=3\bmod p\) | First unequal weight | Exact counts |
|---:|---:|---:|
| 6616591489752640 | 12 | 1 vs. 0 |
| 84824027463650804 | 12 | 0 vs. 2 |
| 147196362556767733 | 13 | 3 vs. 4 |
| 401622380125344478 | 12 | 1 vs. 0 |
| 478480507019765293 | 10 | 1 vs. 0 |
| 905670712553047220 | 10 | 1 vs. 0 |
| 1282812924105287282 | 11 | 1 vs. 0 |

The modular separations are exact: writing \(S_T=\operatorname{ps}(X_T)\), conditioning on root color \(c\) gives \(F_T(q^c)\), where \(F_T(z)=z\prod_U(S_U-F_U(z))\) over child branches \(U\). Summing over \(c\ge0\) replaces each \(z^j\) by \(1/(1-q^j)\). These denominators are nonzero modulo \(p\) at both evaluation points for \(1\le j\le29\), so unequal residues imply unequal stable specializations. No pair survived to require the weight-406 equality test.

Together with the reported exhaustive results through order 28, this establishes **separation through order 29**, not a proof of Conjecture 2.11. Any counterexample must have at least 30 vertices in each tree.
