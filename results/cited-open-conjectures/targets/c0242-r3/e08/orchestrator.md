{
  "action": "deepen",
  "reason": "At the first open dimension, n=8276, the two end blocks of eight bits must both equal the same four-bit word repeated twice. This leaves only six boundary cases up to complement and reflection, without assuming the profile is symmetric.",
  "hypothesis": {
    "idea": "Use the forced four-bit word to join the 4133 and 4129 constraints on actual Boolean layers, then exhaust any surviving interiors.",
    "why": "Let B(t)=F(8269+t)−F(t) for 0≤t≤7, and write Δ_s for the step-s difference. Since 8273=8269+4, all four Δ_1^4 B rows vanish modulo 8269, hence exactly because their magnitude is at most 16. Thus B is cubic at most. Now Δ_2²Δ_3 B=12Δ_1³ B has magnitude at most 8, forcing the integer third difference to vanish. Likewise Δ_3² B=9Δ_1² B has magnitude at most 4. Hence B is linear, and its range in {−1,0,1} over eight points forces it to be constant. The 8273 shift gives B(t+4)=F(t)−F(t+4)=B(t)=F(8269+t)−F(t) for 0≤t≤3. Three Boolean values cannot form a nonconstant arithmetic progression, so B=0 and F(t+4)=F(t).",
    "compute": "For each boundary representative, set A(t)=F(t)−2F(4133+t)+F(8266+t), 0≤t≤10. Enumerate its first seven entries in [−2,2] and generate the last four by Δ_1^7 A=0, which is exact since 256<4133. Keep only Boolean lifts matching the boundary word; join them to the four Δ_1^15Δ_4129² rows modulo 4129 on shared bits. Propagate forced layers before splitting on zero versus nonzero reflection difference. Accept a survivor only with an explicit nonconstant profile and four exact integer moment zeros."
  }
}
