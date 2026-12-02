REPORT:

The tight-triple hypothesis succeeds. **The unrestricted maximum for the 15-gon is exactly 208,012.** A verified partition covers all 742,900 triangulations, and the family containing the ear \((0,2)\) attains the bound. There is no counterexample at \(n=15\); this extends the reported \(n=10\)–\(14\) results but does not settle the conjecture for larger polygons.

| Block type | Blocks | Orbits covered | Sum of verified clique numbers |
|---|---:|---:|---:|
| Singleton | 7,206 | 7,206 | 24,320 |
| Pair | 21,162 | 42,324 | 183,666 |
| Triple | 2 | 6 | 26 |
| **Total** | **28,370** | **49,536** | **208,012** |

The two tight triples are **\((9598,22858,1311)\)** and **\((20455,27845,9245)\)**. In each, the last two orbits form a tight pair of clique number 9. For selections of 5, 6, or 7 mutually intersecting masks from the first orbit, the largest compatible clique in that pair has size 8, 7, or 6, respectively, maximizing over all 26, 10, or 1 rotation classes. Thus neither triple exceeds 13, and the fixed ear attains 13 in both.

**Partition replay.** Number chords lexicographically by endpoint pair starting at bit 0, and index rotation orbits from 0 by increasing least integer mask. Let \(q_i\) count masks in orbit \(i\) containing \((0,2)\), and let \(d_i=\omega(i)-q_i\), with adjacency defined by nonzero mask AND. Call a pair tight when \(\omega(i\cup j)=q_i+q_j\).

1. Score each orbit \(i\) by its number of tight partners among \(j=(137+1217k)\bmod 49536\), \(0\le k<64\), excluding \(j=i\). Sort all indices ascending by \((\mathbf1_{d_i=0},\mathrm{score}_i,-d_i,q_i,i)\).
2. Reserve only the first triple. Visit free positive-defect orbits in the sorted order, taking the first distinct free tight partner in that same order. Set aside any failure. This gives 21,163 pairs and exactly one failure, orbit 20455.
3. Replace the selected pair \((27845,9245)\) by the second triple, absorbing 20455. Leave the remaining free orbits as singletons.

An independent check rebuilt every block graph directly from chord intersections and ruled out a clique of size \(1+\sum_{i\in B}q_i\) in every block \(B\). Any intersecting family restricts to a clique in each block, **without any rotation-invariance assumption**. Sorting each block internally, sorting the blocks lexicographically, and encoding each as a one-byte length followed by little-endian uint16 indices gives 127,442 bytes with SHA-256 `a58fb179403ecca901ab7e349b32b9d6c94983ca6abe990ba1a654036690f474`.
