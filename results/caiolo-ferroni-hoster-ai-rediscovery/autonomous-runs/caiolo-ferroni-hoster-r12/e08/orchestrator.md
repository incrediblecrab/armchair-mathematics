{
  "action": "deepen",
  "reason": "The paving search varies constraints at one rank. Elementary split matroids allow constraints at several ranks, yet their exact dual Chow polynomials can be assembled from single-constraint computations. This gives both a targeted counterexample search and a way to exclude whole parameter ranges.",
  "hypothesis": {
    "idea": "Test whether combining restrictions |I ∩ S_i| ≤ k_i at different ranks destroys real-rootedness. Impose |I| ≤ r, 0 < k_i < min(r,|S_i|), n−|S_i| > r−k_i, and |S_i ∩ S_j| ≤ k_i+k_j−r; these conditions define an elementary split matroid.",
    "why": "For any permutation, a cap can lower the uniform rank of some prefix only if its first r elements violate that cap. Those r elements cannot violate two caps. Thus the permutation rank-sequence counts equal the uniform counts plus the sum of the single-cap corrections. Flag counts are linear in rank-sequence counts, and the A⁻¹Z chain expansion is linear in flag counts, so the same additive formula holds for the gamma polynomial.",
    "compute": "Start at r=9,11,13. Compute uniform G₀ and each single-cap Gᵢ by flat-type inversion. Let pᵢ be the exact fraction of r-subsets violating cap i. Since Σpᵢ≤1, every realizable G is a convex combination of G₀ and controls G₀+(Gᵢ−G₀)/pᵢ. Test common strict negative separators for these controls at each (n,r). Where separation fails, search explicit compatible set packings mixing the implicated cap types. Report a counterexample only with its actual sets and capacities, exact polynomial, and square-free Sturm certificate."
  }
}
