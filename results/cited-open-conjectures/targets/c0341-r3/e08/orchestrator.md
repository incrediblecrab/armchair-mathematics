{
  "action": "deepen",
  "reason": "The searches through nine terminals concentrated on k=2,3. There is a finite way to test every k on a fixed planar core: if the core has m edges, its first failing paired-path profile must have k≤m−1.",
  "hypothesis": {
    "idea": "Search for a counterexample among cut-irreducible profiles, starting with the octahedron and pentagonal bipyramid at k≥4.",
    "why": "Put t=k+3/2. Odd-girth eligibility gives p(F)−p(C\\F)≤(|F|−1)t for each cycle C and odd-cardinality F⊆C. By the planar cut-polytope theorem, p is a nonnegative combination of at most m+1 cut vectors with coefficients totaling t. If t>m+1, some cut δ has coefficient >1. Subtracting δ from p and 1 from k preserves the cycle inequalities and the label bounds: a cut edge had p≥2 and an uncut edge had p≤k. A fractional coloring of the reduced profile lifts by adding a two-color palette split across the cut, scaled by the coloring denominator. Hence a first failure cannot be reducible.",
    "compute": "For 4≤k≤m−1, generate eligible profiles up to core symmetry, requiring that every cut subtraction violate a label bound or cycle inequality. For each survivor solve the exact terminal-mask LP: total mass 2k+1, each terminal marginal k, and separation mass in [2p_e−2,2p_e] on each edge. If infeasible, expand paths of lengths 2p_e and 2k+3−2p_e, extract rational vertex weights, and verify odd girth and kW>(2k+1)A with an exact maximum-weight independent set."
  }
}
