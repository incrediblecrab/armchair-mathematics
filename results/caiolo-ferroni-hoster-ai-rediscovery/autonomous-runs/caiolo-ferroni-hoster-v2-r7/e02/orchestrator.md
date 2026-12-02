{
  "action": "extremes",
  "reason": "The previous searches found common root separators even with very unequal block sizes. A different stress test is to pack as many overlapping dependencies of *different ranks* as possible into one matroid. For elementary split matroids, the effect of those dependencies can be computed additively, making an extremal search practical.",
  "hypothesis": {
    "idea": "In rank 9 or higher, a dense mixture of subset caps of different ranks may destroy real-rootedness even when each cap alone preserves it. Use the independent sets |I| ≤ r and |I ∩ H_i| ≤ k_i, with |H_i ∩ H_j| ≤ k_i+k_j−r for i ≠ j.",
    "why": "For any permutation of the ground set, if a cap lowers the rank of any prefix relative to U(r,n), then the first r elements contain more than k_i elements of H_i. The intersection bound prevents that r-set from overfilling two caps. Thus the greedy rank-sequence distribution is the uniform distribution plus the sum of its one-cap corrections, with counts taken over permutations. Flag-chain counts are a linear transform of this distribution, and H* is linear in flag-chain counts by the defining chain expansion.",
    "compute": "Cache the exact one-cap polynomial corrections by (n,r,|H|,k), first checking additivity against direct flat inversion on a small mixed-cap example. Starting at r=9, search explicit cap packings with at least two cap ranks; vary their multiplicities up to the packing boundary. Adding or removing a cap then costs one polynomial update. Use square-free factorization and exact Sturm counts on the gamma polynomial, not discriminant sign alone. For any failure, retain the actual subsets H_i and independently recompute H* from their matroid's flats; an unrealizable multiplicity vector is not a witness."
  }
}
