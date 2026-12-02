{
  "action": "deepen",
  "reason": "The five-leaf example has exactly one detector, y. Saturating its top on the left by the finite D₄ subgroup supporting that reflection forces d_U(y)=d_U(x), while keeping x<z<U. What remains uncertain is whether x stays neutral, z stays positive, or a new detector appears.",
  "hypothesis": {
    "idea": "Use the logged five-leaf triple (x,z,w), keep J={0,1,3,4,5}, and test U=max(W_L w) for L={1,2,3,5}. If saturation goes too far, test every intermediate top w<u<U in M_J at the same start x.",
    "why": "The interval [e,U] is W_L-invariant. Since y=tx with t in W_L, left multiplication by t bijects the full reflection neighborhoods of x and y. Thus at U the old detector is provably neutral whenever x is neutral. Intermediate tops may lose that detector before they lose positive defect elsewhere.",
    "compute": "Construct U by left ascents in L and obtain [e,U]=W_L[e,w] by orbit saturation. For each candidate top u, first require d_u(x)=ℓ(u), then enumerate every x<tx≤u in M_J, including noncovers, and discard u if any detects. For survivors test z first, then every vertex of [x,u] for positive defect, without restricting witnesses to M_J. Count all reflections for every degree. Certify a hit with reduced words, a Bruhat subword certificate for the witness, and the complete maximal upward-neighbor degree table."
  }
}
