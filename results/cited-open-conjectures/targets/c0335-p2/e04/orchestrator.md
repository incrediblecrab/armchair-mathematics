{
  "action": "extremes",
  "reason": "The smallest recorded gap comes from moving one leaf between sibling parents. A different test is to move mass between root branches just as one branch fills, where the change affects distances across the tree. Distance quotients make this test practical beyond n=60.",
  "hypothesis": {
    "idea": "Near a root-branch filling threshold, exchanging two unequal pendant subtrees may lower the spectral radius even though it raises the Wiener index.",
    "why": "The Wiener index weights all vertex pairs equally; the spectral radius gives more weight to pairs with large Perron coordinates. A cross-branch exchange tests whether those comparisons can have opposite signs.",
    "compute": "Set q=Δ−1. Start with a full height-h ball and fill kq^h+r consecutive slots at level h+1, where 1≤k<Δ and r∈{−q,−1,0,1,q}. Test Δ∈{3,4,6,8,16,32} and h=2,…,6. Enumerate symmetry-distinct exchanges of pendant subtrees attached in different root branches, allowing one subtree to be empty for a one-way move; retain only trees of maximum degree exactly Δ. Screen with the Rayleigh quotient on x=D(C)^m1: if xᵀD(T)x/(xᵀx)>U(C), T loses. For survivors use exact quotient power bounds; report a counterexample only with explicit attachments and U(T)<L(C)."
  }
}
