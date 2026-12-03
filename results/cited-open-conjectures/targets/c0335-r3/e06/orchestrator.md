{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the mask and exchange searches leave open cubic rivals requiring several coordinated edits. A global test by subtree size can cover those rivals without assuming any move toward the complete tree decreases the radius.",
  "hypothesis": {
    "idea": "Test whether any cubic tree beats the complete tree at n=47, then n=91. These orders revisit the subdivision search without restricting the core or the number of degree-2 vertices.",
    "why": "Let q=ρ(C), L be the tree Laplacian, and τᵢ=2−deg(i). The tree identity 2D⁻¹=ττᵀ/(n−1)−L gives the exact criterion ρ(T)<q iff F(T)=τᵀ(L+2I/q)⁻¹τ>n−1. Thus maximizing F over all shapes tests the conjecture at that order; C itself attains n−1.",
    "compute": "Root at a degree-3 vertex. For each nonroot subtree size, retain the upper envelope of quadratic messages in the parent value a. Given k=0,1,2 child messages Mⱼ, form max over real x of [2(1−k)x−2x²/q−(x−a)²+ΣⱼMⱼ(x)], trying every child-size partition. Pruning a message nowhere above the others is valid because siblings use the same parent value. At the root require three children, replace the linear term by −2x, and omit the parent penalty. Compare the resulting maximum with n−1 at the exact algebraic q. Equality excludes every rival at that order. For strict excess, reconstruct the maximizing tree and independently certify ρ(T)<ρ(C) by disjoint rational distance-matrix bounds."
  }
}
