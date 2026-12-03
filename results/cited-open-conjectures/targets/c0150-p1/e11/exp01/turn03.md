REPORT:

No two nonisomorphic 28-vertex trees have the same stable principal specialization. The exhaustive search screened all **2,023,443,032** trees and found **zero modular ties within any batch**. This rules out the proposed counterexample at order 28; it supports Conjecture 2.11 without proving it for larger trees.

| Centroid class | Trees screened | Nonempty \((\ell,b)\) batches | Within-batch ties |
|---|---:|---:|---:|
| Balanced edge: unordered pairs of rooted 14-vertex halves | 543,625,851 | 189 | 0 |
| Unique centroid: rooted branch multisets totaling 27, each branch of size at most 13 | 1,479,817,181 | 201 | 0 |

The comparison used the exact residue \(F_T(2)\bmod (2^{61}-1)\), where \(F_T=\operatorname{ps}(X_T)\) is evaluated as a rational function, not by summing its series at \(2\). Every denominator \(1-2^j\), \(1\le j\le28\), is invertible because \(2\) has order \(61\) modulo this prime.

Equal stable specializations must fall in the same batch: the double pole at a primitive 14th root detects a balanced edge, and the residues at primitive 27th and 26th roots determine the leaf count \(\ell\) and the number \(b\) of leaves adjacent to degree-two vertices. Different branch-size profiles were compared within each batch. Since no residues tied, no pair required a cleared-polynomial comparison.
