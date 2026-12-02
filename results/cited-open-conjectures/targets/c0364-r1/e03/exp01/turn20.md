REPORT: No counterexample was found. The minimal-generator computation rules one out for all LR triples with at most six parts per partition, without a size cutoff. At rank seven, any counterexample would need hive-fiber dimension at least 10. The unrestricted conjecture remains open.

For rank six, the completed enumerations gave the following sharp minima on faces with no tight Horn inequality. Face counts are up to permutation of the three tensor factors; \(d\) is the **fiber** dimension.

| \(d\) | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Faces completed | 404 | 351 | 240 | 142 | 70 | 21 | 5 | 1 |
| Minimum \(c^\nu_{\lambda,\mu}\) | 4 | 5 | 6 | 7 | 8 | 9 | 12 | 16 |

These are minima over entire relative interiors, not just small partitions. I enumerated the minimal integral boundaries in the size-compatible lattice and counted their fibers by LR tableaux. Every other integral boundary in the same relative interior is a generator plus a feasible integral boundary. By saturation, the difference has an integral hive; adding it preserves distinct tableaux in hive coordinates.

The dimension-three minimum is attained at
\[
(\lambda,\mu,\nu)=((2,2,1,1,0,0),(3,2,1,1,0,0),(4,3,2,2,1,1)).
\]
Its tableau count is directly checkable: the reading word starts \(112\), and the four remaining cells form two strictly increasing vertical pairs. The ballot condition leaves exactly \(12|34,\ 13|24,\ 23|14,\ 34|12\). Thus the first dimension that could violate both stretching branches misses the required coefficient by one.

**Dimension two required a different test.** On all 437 rank-six Horn-strict faces of fiber dimension two, the relative-interior *hive* generator enumeration finished. The smallest coefficient at a boundary admitting an interior integer hive was **6**, attained at \(((6,6,0,0,0,0),(9,7,5,3,0,0),(11,9,7,5,3,1))\). Hence a base-three fiber there has no interior lattice point. Stretching polynomiality and Ehrhart reciprocity then give \(F(M)=\binom{M+2}{2}\); in dimension one, \(F(0)=1\) and \(F(1)=3\) give \(F(M)=2M+1\). The lower-rank enumerations also finished. A tight factorizing Horn inequality reduces to lower rank: the two base coefficients are 1 and 3, and the factor 1 stays 1 under stretching.

At rank seven, all **2,302** Horn-strict dimension-two faces again had interior-witness minimum at least 6. All **16,870** Horn-strict faces of dimensions 3 through 9 were completed; the attained minimum in each dimension was \(d+1\). Only two dimension-ten face patterns were completed, both with minimum 11. The remaining higher-dimensional faces are **not** excluded. The reduction to minimal generators was effective; the evidence favors the conjecture, not a counterexample.
