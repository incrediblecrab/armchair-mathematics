{
  "action": "deepen",
  "reason": "An explicit 33-vertex graph has an exact certificate giving λ₂ − (µ₁ − 2) ≥ 1/8. Verify this counterexample directly.",
  "hypothesis": {
    "idea": "Take two disjoint copies of K₁₆, delete one edge aᵢbᵢ in each copy, and add a single vertex z adjacent to a₁ and a₂. The resulting graph is simple and connected.",
    "why": "On the two-dimensional span of the copy indicators, every nonzero vector has adjacency Rayleigh quotient 2·119/16 = 119/8: each copy retains 119 edges and the vector vanishes at z. Thus λ₂ ≥ 119/8 by min–max.",
    "compute": "For one copy, write a,b,z for the vector coordinates at its marked vertices and the new vertex. The change to the K₁₆ Laplacian energy is Δ = (a−z)²−(a−b)². The exact identity 3(a²+b²)/4 + 8z² − Δ = 7(z+a/7)² + (7/4)(b−4a/7)² + a²/28 bounds this change. Each original clique contributes at most 16 times the squared norm on its copy. Summing gives a coefficient at most 67/4 on every copy coordinate and 16 on z, so µ₁ ≤ 67/4. Hence µ₁−2 ≤ 118/8 < 119/8 ≤ λ₂."
  }
}
