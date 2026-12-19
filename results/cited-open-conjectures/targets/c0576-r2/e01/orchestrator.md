{
  "action": "swarm",
  "reason": "The search is cheap in rank three, where a single quadratic inequality detects the wrong sign. Test that regime in parallel with rank-four nonrealizable matroids rather than assuming the smallest counterexample must be a surface.",
  "hypothesis": {
    "idea": "Look for integral nef classes just inside the boundary of bigness on finite-projective-plane matroids, and test the Vámos matroid without restricting to symmetry-invariant divisors.",
    "why": "On a projective-plane matroid realized in positive characteristic, write D=aH−Σ b_F E_F on the blowup of the plane at its arrangement intersection points. Then 2χ(−D)=D²−3a+Σ b_F+2. The exact target is therefore 0<D²<3a−Σ b_F−2, not merely small positive volume. Vámos tests a different obstruction: it has no realization in any characteristic.",
    "compute": "Start with PG(2,2) and PG(2,3), where D²=a²−Σ b_F². Search the target inequality first, then certify Definition 1.1 by rational linear feasibility for every flag, including the empty flag. Independently search integral nef classes on Vámos, computing D³ in the Chow ring and χ_M([L_{−D}]) by the matroid K-ring formula, not geometric Riemann–Roch. Retain the divisor coefficients and exact flag witnesses for any hit."
  }
}
