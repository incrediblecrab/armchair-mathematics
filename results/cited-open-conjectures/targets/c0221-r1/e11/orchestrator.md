{
  "action": "deepen",
  "reason": "Two column boundaries can obstruct a lift even when each boundary separately permits one: the same lifted relation must satisfy both. The unrestricted three-set calculation gives a way to test this compatibility without recomputing the full legal kernel.",
  "hypothesis": {
    "idea": "Test G(11,5), ordered residues (0,1,4,6,9), at weights (16+11t,2,2) for t=3,4,5. Only columns 1 and 2 have light-exponent boundaries, and their forbidden source sets overlap.",
    "why": "Let U be the unrestricted slot matrix, retaining the actual residues in its coefficients. Let P project onto the union of forbidden source coordinates. Legal sources map to legal targets, so rank(U_legal) = rank(U) − rank(P) + rank(P restricted to ker U). Thus, once unrestricted flatness is verified, a formal rank gain is equivalent to a rank gain in the projected relation space. Testing the two projections separately would miss a change in their joint rank.",
    "compute": "Start at t=3. In a source with level u_j and light exponents b_j,c_j, mark it forbidden if u_1=0 and b_1+c_1>0, or u_2=0 and b_2+c_2>1. Use the unrestricted marked and Koszul lifts, verifying that their specializations span ker U at zero. Compare their joint projected rank at zero with ranks at nonzero integer q modulo 65537, splitting by exchange of the two light rows. For any gain, certify it directly on the legal slot matrix with exact classical rank r and a nonzero (r+1)-minor modulo the prime. Matching sampled ranks alone do not close a block."
  }
}
