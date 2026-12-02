{
  "action": "deepen",
  "reason": "Search every tree with an equal-halves edge at orders 22, 24 and 26. The unique balanced edge makes this class exhaustive without duplicate constructions, and the search can detect collisions between entirely different branch shapes, not just prescribed switches.",
  "hypothesis": {
    "idea": "Two distinct unordered pairs of rooted r-vertex trees may have the same stable specialization after their roots are joined by an edge.",
    "why": "Write P_A(z)=Σ_i a_i z^i and v_i=1/(1−q^i). Joining A and B allows all pairs of colorings except those with equal root colors, so F(join(A,B))=F(A)F(B)−L(P_A P_B)=aᵀMb, where M_ij=v_i v_j−v_(i+j). Precomputing Mb reduces each tree evaluation to one dot product. Cutting the unique balanced edge recovers the unordered rooted pair, so distinct pairs certify nonisomorphism.",
    "compute": "For r=11,12,13, enumerate canonical rooted types and evaluate every unordered pair, including repeated types, at q=2 modulo 2^61−1. All denominators are invertible since 2r<61. Compare fingerprints globally within each order, bucketing if needed; check the pair count against R_r(R_r+1)/2. For every tie, reconstruct both trees and compare the exact polynomials (∏_{j=1}^{2r}(1−q^j))F. Report a counterexample only with explicit edge lists and the common polynomial; a collision-free run excludes only this balanced-edge class."
  }
}
