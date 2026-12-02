{
  "action": "team",
  "reason": "The projective tests cover large parameter ranges but leave open what happens when flats of the same rank have very different upper intervals. Ranks 5–8 are the cheapest place to test that distinction: a negative gamma discriminant is already an exact counterexample certificate.",
  "hypothesis": {
    "idea": "Test three sources of unequal upper intervals in parallel: binary restrictions with overlapping dense flats; nested truncations with unequal rank caps; and principal coextensions of the Vámos matroid.",
    "why": "These vary different features of the flag counts: which points connect two dense flats, where rank constraints first become active, and which flats are affected when the rank of a nonrepresentable example increases. None requires extrapolating from a field-size limit.",
    "compute": "1. In F₂^r for r=5–8, start with the nonzero vectors of two proper subspaces spanning the ambient space and meeting in dimension 1 or 2. Delete points asymmetrically and toggle individual vectors outside their union, retaining full rank. 2. On disjoint Boolean blocks A,B,C,D, truncate A⊕B and C⊕D separately, add the results, then truncate to rank 5–8. Sweep unequal block sizes and caps; group flats by surviving block counts. 3. Starting from Vámos, take one to four principal coextensions, each time extending the dual freely on a rank-2 or rank-3 flat and dualizing back; branch on inequivalent flats. Compute each gamma discriminant exactly. For quadratic Γ=a+bt+ct², prioritize neighbors maximizing 4ac/b²: crossing 1 certifies failure. For any negative discriminant, retain the exact construction and independently recompute H* by interval Möbius inversion and the signed reversed kernel before reporting it."
  }
}
