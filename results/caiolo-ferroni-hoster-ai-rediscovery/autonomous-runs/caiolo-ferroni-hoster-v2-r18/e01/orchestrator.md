{
  "action": "swarm",
  "reason": "Search independently for failures caused by small exceptional matroids, large parameters, and asymmetric flat lattices. Ranks 5 and 6 are cheap first targets: their gamma polynomials are at most quadratic, so a negative discriminant is already an exact certificate.",
  "hypothesis": {
    "idea": "Truncations of direct sums and graphic matroids with unequal block sizes may fail real-rootedness even when their symmetric specializations do not.",
    "why": "Unequal block sizes vary the numbers of flats and chains at different ranks. Compare these families with small catalogued matroids, sparse paving matroids, and finite geometries rather than relying on one construction.",
    "compute": "For each top flat t, set H_tt=1 and process lower flats s in descending rank. With d=rk(t)-rk(s) and j=rk(w)-rk(s), use H_st=(-x)^d-sum_{s<w<=t}(-1)^j(1+x+...+x^j)H_wt, obtained by clearing the zeta factor in the defining inverse. Use exact discriminants in gamma degree two and square-free factorization with Sturm root counts in higher degrees. For any hit, retain the explicit matroid and parameters and recompute H independently from the Möbius kernel before reporting it."
  }
}
