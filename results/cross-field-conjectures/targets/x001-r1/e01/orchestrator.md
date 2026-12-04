{
  "action": "team",
  "reason": "Start with three complementary tests: an exhaustive choice of Bell functionals at 4×4, a planar search near CHSH equality, and a higher-rank search starting at 6×6. The 4×4 test needs only planar vectors: the squared norm is bilinear in the two Gram matrices, so a maximum occurs at extreme correlation matrices, whose ranks satisfy r(r+1)/2 ≤ 4.",
  "hypothesis": {
    "idea": "Test whether a non-CHSH facet violates (20), whether several nearly saturated CHSH constraints expose a planar violation at larger sizes, or whether a violation requires Gram matrices of rank at least three.",
    "why": "For fixed vectors the left side is convex in M, so at 4×4 it suffices to test representatives of the vertices of the polar classical correlation polytope. The complementary search can reverse the optimization: for a Frobenius-unit diagonal D, any matrix of correlations C_xy = u_x^T D v_y outside the classical polytope yields a separating M that violates (20).",
    "compute": "First, optimize the squared norm for each inequivalent 4×4 facet using planar unit vectors. Independently, test anisotropic D = diag(a,b), a²+b²=1, on unions of rotated CHSH-optimal settings by exact sign-polytope separation. Third, repeat separation with three nonzero diagonal entries and at least six settings per side. For any strict numerical gap, rationalize M and the unit vectors via stereographic coordinates, then certify it by comparing the exact squared Frobenius norm with (max_ε Σ_y |(M^T ε)_y|)² over all Alice sign vectors."
  }
}
