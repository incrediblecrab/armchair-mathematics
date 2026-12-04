{
  "action": "deepen",
  "reason": "The icosahedral family comes closest, but its known dual provably cannot cross the threshold. Search jointly for path lengths and a different separating dual rather than sampling more profiles.",
  "hypothesis": {
    "idea": "At k=3, an icosahedron subdivision near the reported profile has odd girth at least 9 but is fractionally infeasible at T=7.",
    "why": "The exhaustive icosahedral check stopped at k=2. At k=3 there are still only 4,096 terminal masks, so every proposed separator can be checked exactly while allowing its support and coefficients to change.",
    "compute": "Set M=7. For each edge e select one length l in 1,...,10 with binary y[e,l], and impose 0≤w[e,l]≤y[e,l] and Σw+Σ|z_v|≤1. Maximize δ subject, for every mask m, to z·(M S_m−1)+Σ w[e,l](M D[e,m,l]−l)≥δ, using D[e,m,l]=m_u XOR m_v XOR (l mod 2). Exclude every core cycle of odd total length below 9. Start with the reported k=3 parities and all lengths free, then release parity restrictions on adjacent faces; never fix the old dual support. A positive δ is the target, not a missing (7:3)-coloring. For any hit, publish the lengths, verify the expanded graph’s odd girth, and extract rational vertex weights with exact maximum independent weight A satisfying 3W>7A. Treat timeouts as unresolved."
  }
}
