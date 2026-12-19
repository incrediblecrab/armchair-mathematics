{
  "action": "deepen",
  "reason": "A single classical rank computation can screen an entire family of residue choices. This tests two repeated light rows, rather than the exterior summand already settled, and any modular rank gain can be converted directly into explicit parameters.",
  "hypothesis": {
    "idea": "Test G(m,5) with three-row weight (Σr_j+mt−4,2,2), all 4≤r_j<m, starting at t=2,3,4. Unequal column weights may break a mixed-order relation in a block with positive classical nullity.",
    "why": "Encode column j by (u_j,b_j,c_j), where its total degree is r_j+mu_j and its light-row exponents are b_j,c_j. Since b_j+c_j≤4≤r_j, feasibility is independent of the residues. The transpose slot (mk−h−s,h,s) adds (k,h,s) to one column with coefficient 1+q(r_j+mu_j). Thus the classical matrix is fixed while the five column weights can be varied independently modulo a prime.",
    "compute": "Stack all feasible slots, 1≤k≤t. Use p=65537 and screen at q=1 with coefficients a_j+u_j for several independent tuples a in F_p^5. Realize each screen exactly modulo p by taking m=2p+1 and r_j=p+[a_j−1]_p, with least nonnegative residues. For any apparent gain, certify the classical rank R over Q by pivots and a matching nullspace bound, then extract a nonzero (R+1)-minor modulo p at q=1. That minor proves loss for formal q; matching sampled ranks do not prove equality."
  }
}
