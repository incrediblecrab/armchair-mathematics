{
  "action": "team",
  "reason": "The reported bound through n=16 rules out every construction there. Run three independent tests above that cutoff: one for unrestricted upper bounds, one for counterexamples witnessed by a few translates, and one exact search for sparse complements.",
  "hypothesis": {
    "idea": "Test whether the binary certificates persist at n=17,18; whether five to seven heavily overlapping translates can support an excess; and whether a sparse complement admits an excess without a fixed translate.",
    "why": "The few-translate test can reach large n without enumerating all subsets. The sparse-complement test remains exact: close the hole family downward and translate a selected singleton to {0}. Every selected hole must then lie in one of the |D| translates of D containing 0.",
    "compute": "1. Sweep affine/complement representatives at n=17,18 for normalized binary matrices; save each matrix and distinguish timeout from infeasibility. 2. For high-overlap shift sets T of size 5–7 at n=19–64, compute exact witness-set weights by Möbius inversion of N(I)=2^(n−|⋃_{t∈I}(B+t)|). Maximize the weight of pairwise-intersecting witness sets. 3. For 17≤n≤31 and 2≤|D|≤7, enumerate submasks of the anchored translates D−d, d∈D. Compute C(H) using all n shifts, discard singleton shift sets, and solve the weighted clique problem. Replay any excess from explicit n, B and selected groups before claiming it."
  }
}
