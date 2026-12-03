{
  "action": "deepen",
  "reason": "Revisit the maximum-arc obstruction. The earlier insertion test required one weight vector to work before and after insertion. Minimum obstruction order gives an exact test for the new graph alone.",
  "direction": "P",
  "hypothesis": {
    "idea": "For a missing pair u,v, test both orientations with independently refitted weights. For u→v write M′=M+UW, where U=[e_u,−1_L] and W has rows c e_vᵀ−1_Kᵀ and e_vᵀ, using the insertion loss sets from the log. Put B=M⁻¹ and S=I₂+WBU.",
    "why": "At minimum obstruction order, M′ admits positive weights with strictly positive gaps iff S is nonsingular and M′⁻¹1=B1−BU S⁻¹WB1 is strictly positive. Necessity uses the nonnegative-inverse result; sufficiency follows by multiplication. Thus maximality forces this exact test to fail in both orientations of every missing pair.",
    "compute": "Derive the two endpoint sign tests with exact 2×2 adjugates, keeping det S=0 separate. Use the unchanged minor obtained by deleting row u and column v: when S is nonsingular, det(S)(M′⁻¹)ᵥᵤ=Bᵥᵤ. First try to exclude simultaneous failure when each orientation has singleton K and L, using the same B for both tests and no minimum-arc inequalities."
  }
}
