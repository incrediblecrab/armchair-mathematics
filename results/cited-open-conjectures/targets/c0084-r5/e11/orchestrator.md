{
  "action": "deepen",
  "reason": "The known D₈ near miss has a unique positive eligible neighbor, s₆x. A simple left ascent cannot lose eligibility, so it must leave the interval or become neutral. The proposed s₄ extension still leaves node 6 isolated in the support; inserting s₅ connects it to the braid while preserving the same quotient as the s₄ extension.",
  "hypothesis": {
    "idea": "Compare a₀=s₂s₃s₂s₄s₆ with a₁=s₅a₀ at tops w=w₀a. Both have right descent set C={2,4,6}, but a₁ has connected support. Lowering the top from w₀a₀ to w₀a₁ may eliminate the last positive eligible neighbor while retaining a positive witness.",
    "why": "For x=w₀u, let Eₐ(u) count reflections r with a≰ru. Then q_w(x)=ℓ(a)−Eₐ(u). A neutral base stays neutral across this extension exactly when E increases by one; a surviving degree-one-defect neighbor becomes neutral exactly when E increases by two. This tests the proposed mechanism directly.",
    "compute": "Use K=S−C and precompute all 56 reflection products for each minimal right W_K-representative u. Test a₀ and a₁ first, then every a of length at most six with D_R(a)=C using the same tables. For each neutral u≥a, propagate witness existence by quotient covers to find positive v in [a,u]. Independently test every r with a≤ru<u and ru itself minimal, not merely its coset projection. If none is positive, report x=w₀u, z=w₀v, w=w₀a and the exact degrees at x, z and every eligible upward product."
  }
}
