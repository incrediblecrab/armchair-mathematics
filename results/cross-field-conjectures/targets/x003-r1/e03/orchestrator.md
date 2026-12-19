{
  "action": "deepen",
  "reason": "The index-38 example attains 3 exactly. The decisive unverified claim is that the global box search excludes every strict excess. Replaying that exclusion would either prove the bound or isolate a specific region worth searching.",
  "hypothesis": {
    "idea": "Reconstruct the global exclusion as a subdivision tree that an independent exact-arithmetic checker can replay at 3, not 3+ε.",
    "why": "Equality leaves need not rely on numerical parallelism. For primal labels n_i and dual labels m_j with n_i·m_j=1 for every pair, project the origin onto the affine hull of the Bn_i to get x. If x lies in their convex hull and x/‖x‖₂² lies in the convex hull of the B⁻ᵀm_j, the two common-orthant checks give a product at most ‖x‖₁²/‖x‖₂²≤3. Parallelism and unit pairing then hold by construction.",
    "compute": "Verify root coverage of all normalized KZ shapes and orientations, including chart seams and boundary cases, and check that each split covers its parent. Require each leaf to certify infeasibility, a direct witness product ≤3, or the convex-hull certificate with exact barycentric and orthant checks throughout the leaf. Publish the tree and checker rather than matching the reported counts. If replay leaves a gap, search that box for a rational basis; report a counterexample only after exact primal and scaled-dual enumeration gives PQ>3|det B| for the cleared integer basis B."
  }
}
