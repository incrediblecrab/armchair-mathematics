{
  "action": "deepen",
  "reason": "Test elementary split matroids with cyclic flats of different ranks. Unlike sparse paving, this allows several distinct changes to the gamma polynomial at once. The changes add exactly, so one can search for a root collision before constructing a large lattice of flats.",
  "hypothesis": {
    "idea": "On n points choose blocks H_i with rank caps d_i, where 2 ≤ d_i < min(r,|H_i|), n−|H_i| ≥ r−d_i, and |H_i∩H_j| ≤ d_i+d_j−r for i≠j. Use rank(X)=min(r,|X|,min_i(d_i+|X∖H_i|)). Search for a mixture of cap ranks that destroys real-rootedness even though each single-cap matroid passes.",
    "why": "Cap i can change the uniform rank or flat status of X only if |X∩H_i| ≥ d_i and |X∖H_i| < r−d_i. For every Y containing such an X and every j≠i, |Y∖H_j| ≥ d_i−|H_i∩H_j| ≥ r−d_j. Thus a nested chain encounters at most one relevant cap. Counting chains gives G=G_uniform+Σ_i(G_single(i)−G_uniform), with each summand determined by just (r,n,|H_i|,d_i).",
    "compute": "Start with ranks 9–16 and coranks 8–24. Tabulate single-cap flag counts by the two cardinalities inside and outside the block. Search integer multiplicities of block types, pruning with the exact packing bound Σ_i #{r-sets B: |B∩H_i|>d_i} ≤ binom(n,r), since the forbidden families are disjoint. At fixed (r,n), use linear optimization at rational cuts to exclude whole count ranges. For survivors, run exact Sturm tests before solving the block-packing problem. Report a counterexample only with explicit blocks and an independent defining-recurrence computation of H* certifying the root-count failure; neither a failed cut nor an unrealizable count vector qualifies."
  }
}
