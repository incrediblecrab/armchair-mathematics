[
  {
    "idea": "Test whether three competing translates can jointly improve a star in Z/32. Let D contain two points in each row r+8{0,1,2,3}, for r in {0,1,2,4,5}. Use opposite heights in two rows and adjacent heights modulo 4 in the other three.",
    "why": "The shift by 16 preserves the opposite pairs but not the adjacent pairs. This gives competing placements with different overlaps. Unlike a two-star trade, the added holes need not share any one translate.",
    "compute": "Enumerate the 2,560 shapes. For each, take triples T from the six nonzero shifts s with largest |D ∩ (D+s)|, breaking ties by residue. Form O from holes not contained in D that lie in at least two blocks D+t with t in T. Any two such holes share a block. Discard reservoirs with a common placement; test the 16 remaining (D,T) with largest |O|. Build a bipartite graph from O to the 1,024 subsets of D, joining incompatible holes using all 32 shifts. If its maximum matching has size m, the exact best trade has size 1,024+|O|−m.",
    "progress_signal": "A matching with m<|O| yields a Hall-deficient set X. Output X together with all star holes outside its neighborhood: the gain is exactly |X|−|N(X)|. A matching saturating O rules out every trade from that reservoir."
  },
  {
    "idea": "Look for a difference between two nine-point complements with identical pair-overlap counts: D₊=A+C and D₋=A−C in Z/32 or Z/35, where A={0,1,a}, 3≤a≤9, and C={0,b,c}, 0<b<c<n.",
    "why": "When the nine sums are distinct, both shapes have the same difference multiplicities: replacing C by −C merely reverses its differences. Thus every two-block overlap has the same size for both shapes, while three-block overlaps can differ. This isolates a source of gain that a repeated-difference screen cannot distinguish.",
    "compute": "Keep nine-point pairs not related by translation and multiplication by a unit. Rank them by the largest discrepancy in |D ∩ (D+s) ∩ (D+t)| over s,t, and test both members of the top six pairs. For each D, enumerate at most 35×512 block submasks, deduplicate holes, and group by placement mask. Drop singleton-placement classes. Repeatedly remove any class whose weight plus the weights of all its compatible neighbors is below 513, then search the surviving graph for a clique of weight 513.",
    "progress_signal": "A weight-513 clique on either side suffices: expand its classes into distinct holes and check every pair, including self-pairs, against the listed translates. Different triple overlaps or different subthreshold clique weights are not counterexamples."
  },
  {
    "idea": "Search for a family invariant under multiplication by 5, but not necessarily under translation, in Z/31. Take D to be three distinct cosets of M={1,5,25} in the nonzero residues, optionally adjoining 0.",
    "why": "Multiplication by 5 has order three. Three holes in one orbit can have three different pairwise witnesses, cyclically permuted by 5, without a common witness. Imposing this symmetry allows many such triples to coexist without requiring a hole to be compatible with every additive shift of itself.",
    "compute": "Deduplicate D up to nonzero scaling. Enumerate holes from the 31 blocks and group them by exact placement mask P. Since P(5H)=5P(H), combine the classes P,5P,25P into one vertex weighted by their total number of distinct holes. Remove orbits containing singleton placements or internally disjoint masks. Join two orbits only if every cross-pair of masks intersects. Search this weighted graph, starting with the six shapes having the largest surviving total weight.",
    "progress_signal": "The targets are 513 holes without 0 in D and 1,025 with 0. A winning orbit list expands directly to an exact certificate. An upper bound below target excludes only multiplier-invariant counterexamples for that D; the evidence so far favors the conjecture, not a general proof."
  }
]
