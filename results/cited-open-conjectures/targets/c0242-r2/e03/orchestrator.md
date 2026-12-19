{
  "action": "deepen",
  "reason": "The five-jump search at square sizes missed an entire symmetry class: its jump grid had odd length parameter N=n−1, so it had no central jump. For odd n, a central jump and two reflected pairs cancel two moment rows automatically, and the remaining rows determine the outer radius from the inner one.",
  "hypothesis": {
    "idea": "Test n=2m+1 with jumps at m−v, m−u, m, m+u, m+v, where 0<u<v≤m are even. Set F(0)=0 and toggle F across exactly those five positions.",
    "why": "Write C_w=binom(2m,m−w). The signed jump weights alternate because the five positions have the same parity. Their odd centered moments vanish by reflection; rows zero and two require exactly C_u−C_v=C_0/2 and u²C_u=v²C_v. Thus v²=2C_u u²/(2C_u−C_0). Necessarily C_u>C_0/2, and C_0/C_u=∏_{j=1}^u(1+(2j−1)/(m−j+1))≥1+u²/m, so only u²<m need be searched.",
    "compute": "Scan 1≤m≤1,000,000, skipping sizes excluded by the prime bound. Update C_u/C_0 by the binomial ratio modulo p=2^61−1. Since p>m², the forced residue for v² must itself be an even integer's square in (u²,m²]; a zero denominator modulo p is impossible for a solution because the numerator is nonzero. Check both binomial identities over the integers for survivors. For any hit, construct F and compute all four original moments m_0,…,m_3 exactly."
  }
}
