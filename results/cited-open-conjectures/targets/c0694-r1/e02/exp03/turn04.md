REPORT:

**No counterexample. The order-112 local seed has exactly zero admissible 18-orbit covers.** The obstruction occurs before the extension test.

The \(90\times576\) orbit incidence matrix had row sums 32 and column sums 5, counting multiplicities. Exactly 48 columns covered a row twice; these were also exactly the columns containing two distinct centers at Hamming distance below five. Across distinct columns, 40,095 pairs had a distance conflict.

To exhaust the 528 remaining columns, I grouped them by their 24 support orbits. A cover needs six columns whose supports split \(4+1\) between the two layers, because each such column covers one of the six pure-layer row orbits and no \(3+2\) column covers any. The other twelve columns must split \(3+2\). The unoriented incidence equations and within-support compatibility left **987 support-count profiles**, or **363 up to Frobenius**. For each profile, the exact SAT test required every oriented row to be covered once and excluded every distance conflict. CaDiCaL proved 357 profiles infeasible; Glucose proved the remaining six infeasible. The symmetry reductions identified equivalent choices without requiring a seed to be Frobenius- or inversion-invariant.

There is therefore no seed to extend to the remaining length-three permutations. This rules out the prescribed local orbit construction, not an affine-basis selection without the order-112 symmetry or a transposition tiling of \(S_{16}\) by another construction.
