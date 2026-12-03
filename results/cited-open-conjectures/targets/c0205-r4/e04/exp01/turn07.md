REPORT:

**None of the five \((3,11)\) profiles admits a counterexample.** The exact computation excluded all 5,366 profile/forest classes up to part-preserving isomorphism and arc reversal.

| Profile \((r,p,q,\ell,h)\) | Forest classes | Labeled forests | No cut for some heavy arc | Incompatible cuts at one endpoint | Incompatible cuts across tree |
|---|---:|---:|---:|---:|---:|
| \((0,4,7,3,10)\) | 73 | 1,404,928 | 15 | 58 | 0 |
| \((0,5,6,3,9)\) | 194 | 5,400,000 | 157 | 37 | 0 |
| \((0,5,6,3,10)\) | 132 | 4,050,000 | 91 | 41 | 0 |
| \((0,5,6,4,10)\) | 132 | 4,050,000 | 11 | 120 | 1 |
| \((1,5,5,2,11)\) | 4,835 | 41,990,400 | 4,350 | 484 | 1 |
| **Total** | **5,366** | **56,895,328** | **4,624** | **740** | **2** |

The obstruction was usually local. In 4,624 classes, some heavy arc had no degree-compatible partition \((X,S,Y)\) with \(|S|=2\) in which it could be the sole arc from \(X\) to \(Y\). In another 740, each arc individually had a candidate cut, but the cuts at a common head or tail could not satisfy the paper’s fragment-disjointness condition. Only two classes needed compatibility checked across the tree. For \(r=1\), the enumeration distinguished the tail and head copies of the exceptional vertex and forbade the edge representing its loop. Orbit sizes summed to independently computed labeled forest counts in every profile.

A separate direct SAT encoding **did not use fragment disjointness**. It excluded all 742 classes with nonempty individual cut domains by checked UNSAT proofs. Lazy strong-connectivity enforcement added 55 sink-cut clauses, all in profile \((0,5,6,4,10)\). Turn 6 also gives a regenerable certificate for every class: each generated obstruction CNF was refuted by unit propagation alone. Combined certificate-manifest SHA-256: `12a1b3d7c47187518e2b84fd5db6e7e502625a3537b9378cc04b3da5f192b717`.

The order-11 hypothesis is **ruled out**, not merely unsupported by sampling. Together with the logged smaller-order exclusions, this raises the lower bound for a \(k=3\) counterexample to **\(n\ge12\)**. It does not settle the general question or challenge the \(k=2\) theorem.
