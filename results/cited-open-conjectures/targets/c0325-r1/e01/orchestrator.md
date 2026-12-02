{
  "action": "team",
  "reason": "Search first for a nice arrangement whose rank polynomial fails for every base. That alone would disprove the proposed extension. A single bad base would not.",
  "hypothesis": {
    "idea": "Test three sources in parallel: published real nice arrangements not known to be inductively factored; rank-three subarrangements of the 13 hyperplanes with nonzero normals in {-1,0,1}³ modulo sign; and rank-four subarrangements of B₄, up to symmetry.",
    "why": "The published examples target the gap between the hypotheses. The two finite searches test it independently with integer arithmetic. In rank three, choosing the singleton part as the line at infinity gives a useful exact filter: the remaining affine lines have two colors, no mixed pair is parallel, and at every finite crossing exactly one line of at least one color passes through the point.",
    "compute": "Verify independence by transversal ranks and the singleton condition on every nontrivial flat. Enumerate feasible chamber sign vectors exactly. Only bases with as many walls as partition parts can match the coefficient of t; for those bases compare the full Hamming-distance histogram with the proposed product. For any base matching the product, test the lattice condition by searching for two regions with two distinct minimal common upper bounds. Retain the normals, partition, and a certificate covering every base up to verified symmetry."
  }
}
