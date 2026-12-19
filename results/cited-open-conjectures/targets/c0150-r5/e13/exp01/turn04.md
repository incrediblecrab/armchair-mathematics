REPORT:
**No two nonisomorphic 28-vertex trees have identical stable principal specializations.** The exhaustive search covered 1,479,817,181 unique-centroid trees and 543,625,851 bicentroid trees. Pooling both classes separated all 2,047,160,850,862,954,996 unordered pairs.

At \(q=3\) modulo \(p=2^{61}-1\), the 2,023,443,032 trees produced **2,023,443,031 distinct residues**. Exactly one pair tied, at residue `1983158808474854596`. Its \(q=2\) residues were `1568806442313488946` and `745476830198368379`. This proves the two specializations differ: every denominator \(1-q^j\) in the rooted coloring recurrence is nonzero modulo \(p\) at both evaluations for \(1\le j\le28\). No pair survived to require the weight-378 equality certificate.

SHA-256 of all sorted \(q=3\) residues, including the duplicate, encoded as little-endian uint64: `2fcdf5c75afa31146edc049ac1ebab4177544f8836e14317ab83884b75cbe517`.

Together with the reported results through order 27 and the pole-order distinction between different orders, this raises the minimum possible counterexample to **29 vertices**. It supports Conjecture 2.11 without proving it in general.
