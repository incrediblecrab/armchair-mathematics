{
  "action": "deepen",
  "reason": "At 8224, the endpoint seed forces F(8209+i)=F(i) for all 16 overlapping indices, leaving only four free endpoint bits. This makes the next join exhaustive without assuming reflection symmetry. The evidence still favors the conjecture.",
  "hypothesis": {
    "idea": "Test whether the forced endpoint equalities, followed by the four equations modulo 2053 and 4099, exclude every nonconstant profile at 8224.",
    "why": "Put h_i=F(8209+i)−F(i) for 0≤i≤15. Modulo 8209, the four equations give D^12 h=0 exactly because |D^12 h|≤4096. Thus h interpolates to degree at most 11. The seed gives h_0,…,h_5≥0 and h_10,…,h_15≤0. Reducing D^13 h modulo 13 gives h_i=h_{13+i}=0 for i=0,1,2. Reducing D^12 h modulo 11 makes h_{11+i}−h_i constant for 0≤i≤4; its value at i=2 is zero, so the sign bounds force both five-entry blocks to vanish. Finally D^14 h modulo 7 forces h_7=h_8=0. These are 12 distinct roots, hence h vanishes identically.",
    "compute": "Write b_i=F(i) on 0≤i≤15; only b_6,…,b_9 remain free. For p=2053 and 0≤i≤12 set m_i=F(2p+i), v_i=F(p+i)+F(3p+i). Since 4p=8209+3, impose D^9(b_i+b_{i+3}+6m_i)≡4D^9 v_i modulo p at all four shifts. Hash the at most 16·2^10 left-hand vectors (m_5=m_6=m_7=0) and join against all 3^13 ternary v assignments. Retain every ordered Boolean lift when v_i=1, then join modulo 4099. Count a counterexample only if a complete nonconstant support has M_0=M_1=M_2=M_3=0 over the integers."
  }
}
