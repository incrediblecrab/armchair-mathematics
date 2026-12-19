REPORT:

No counterexample was found. The rank-eight tangent-cone hypothesis survived every completed test. **A rank-eight counterexample would need all three partition spreads to be at least 3, and at least one to be at least 6.** Here spread means largest minus smallest part after padding to eight rows.

The exhaustive bounded search gave these symmetry-weighted counts of ordered, determinant-compatible triples:

| Rank-eight search | Triples tested | Base count 3, dimension 1 | Base count 3, dimension 2 | Triggered base-three fibers |
|---|---:|---:|---:|---:|
| All three spreads ≤5, complete | 62,099,136 | 13,600 | 3,337,205 | 0 |
| Maximum spread 6, 4 of 48 shards | 52,511,456 | 25,167 | 2,124,048 | 0 |

These are **all-scale conclusions for the tested fibers**, not just agreements at small stretches. Every dimension-two base-three fiber tested had zero relative-interior lattice points. Thus \(H(0)=1\), \(H(1)=3\), and reciprocity gives \(H(-1)=0\), forcing \(H(M)=\binom{M+2}{2}\). Dimension one forces \(H(M)=2M+1\).

The exclusion when **one spread is ≤2** has no size cutoff on the other two partitions. Place the small-spread weight in the \(\mu\) position by invariant-triple symmetry and write \(d_i=\nu_i-\lambda_i\). Clipping the gap \(\lambda_i-\lambda_{i+1}\) to \(d_{i+1}\) when it exceeds that value preserves every stretched tableau count: the two adjacent skew rows remain disjoint at every scale. All 28 normalized spread-two shapes were exhausted. Exactly **38,762** reduced gap profiles had base count three; all had dimension two and no integral interior point. Spread one gave no base-three profiles.

The unrestricted slack search also produced **4,642 symmetry classes of fourth-hive certificates**, but did not exhaust rank eight. In particular, the unit-edge search left **15,996** projected-indicator shape records unresolved after balance cuts. Three offsets at a *formal* minimum slack vector do not establish an actual boundary. Only 42 of 84 spread-three shapes were completed directly; the attempted extension did not compile.

Two reproducible checks, with trailing zeros omitted: \(((2,2,1,1),(2,2,1,1),(3,3,2,2,1,1))\) gave exact counts **\(3,6,10\)** at scales \(1,2,3\); \(((6,4,4,3,3,3),(6,6,3,3,3,1,1),(9,7,7,7,7,3,3,3))\) gave **\(3,5,7\)**. The evidence favors the hypothesis and KTT, but neither a general proof nor a certified counterexample emerged.
