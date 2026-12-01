{
  "action": "deepen",
  "reason": "The four-block Vámos tests varied class sizes but used only three dependency patterns. Varying the dependencies themselves gives a broader search while preserving the symmetry that makes exact certificates inexpensive.",
  "hypothesis": {
    "idea": "Search matroids constructed from integral polymatroids on four classes. For a normalized, monotone, submodular rank table p on [4], take disjoint classes E_i of sizes n_i ≥ p({i}) and define rk(X) = min_{S⊆[4]} (p(S) + Σ_{i∉S}|X∩E_i|). The 16 entries of p and four class sizes specify an explicit matroid.",
    "why": "Changing p can tighten a dependency on one pair or triple without tightening the others. This tests overlapping dependencies that changing class sizes alone cannot reach. Start near Ingleton-violating tables, since projective constructions do not explore that region.",
    "compute": "Start with the four-pair Vámos rank table and small integer multiples. Explore neighboring tables by unit changes that preserve normalization, monotonicity and submodularity; vary class sizes independently. Enumerate flats by occupancy: a vector u is flat exactly when adding one element in each nonsaturated class separately raises rank. Between fixed nested flats u≤v, an intermediate flat type w has multiplicity ∏ᵢ binom(vᵢ−uᵢ,wᵢ−uᵢ). Use these counts for the Möbius and defining-kernel recurrences. Prioritize near-collisions, but report a failure only with p, the class sizes, the exact H*, and a square-free Sturm count proving fewer nonpositive roots than its square-free degree."
  }
}
