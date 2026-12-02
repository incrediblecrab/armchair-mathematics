{
  "action": "deepen",
  "reason": "Test the rank-five flag inequality on every simple binary rank-five matroid, not just selected constructions. The same enumeration also tests duals up to rank 26, where the rank-five inequality does not apply.",
  "hypothesis": {
    "idea": "A restriction N of PG(4,2) with overlapping line and plane dependencies may violate W₁W₃ ≥ A W₁₃, or its dual may have a nonreal zero. Every simple binary matroid of rank at most five occurs among these restrictions.",
    "why": "The ambient geometry has only 31 points and 374 subspaces. Its linear symmetries compress the search, and the number of subsets represented can be checked exactly at each size.",
    "compute": "Enumerate point subsets S up to GL(5,2) by single-point augmentation, canonically labeling the point–hyperplane incidence graph with the two sides distinguished and S marked. Check that orbit sizes at level k sum to binom(31,k). For each rank-five S, deduplicate its intersections with ambient subspaces to obtain the flats; compute W₁W₃−A W₁₃ and B²−4AC separately. For duals, build subset-containment counts from single-deletion multiplicities: divide path counts across j deletions by j! before filtering to cyclic subsets. For cyclic S, the dual flat lattice is the reverse inclusion poset of cyclic T⊆S, with rank gap ν(S)−ν(T), where ν(T)=|T|−rk(T). Solve DH*=U on these orbits and count real roots exactly by square-free factorization and Sturm sequences. For any failure, give S as five-bit vectors, specify primal or dual, and recompute H* directly on that object's lattice. A negative flag margin alone is not a counterexample."
  }
}
