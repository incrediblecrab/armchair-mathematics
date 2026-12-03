{
  "action": "deepen",
  "reason": "The twelve-full-site rank-six case already has an argument in epoch 11. Test the unresolved eleven-full-site rank-seven case instead. For one profile, the last two site positions can be eliminated exactly by a single sumset test.",
  "hypothesis": {
    "idea": "Every support-17 sequence in C₅⁷ with profile (4¹¹,3⁴,1²) and full-site affine rank seven has a 30-sum. Test the stronger claim that its reduced quotient attains every target.",
    "why": "Three spoke switches give three correcting pairs and five full sites forming an affine basis in the quotient C₅⁴. The pairs use 12 picks and correct any error in their three directions. It suffices to attain the required quotient target in 18 picks from four copies of each simplex vertex, four triple sites, and two singletons.",
    "compute": "Normalize the simplex to 0,e₁,…,e₄. Let M_L be the targets missed in exactly L picks. Initially b is attained iff Σᵢ[bᵢ]₅+[L−Σᵢbᵢ]₅=L, using least residues. Enumerate unordered placements of the four triples up to simplex symmetry, allowing quotient coincidences. Adding a triple at p updates M_L to ⋂_{j=0}³(jp+M_{L−j}) from the old masks. Some placement of the two singletons misses a target iff M₁₈ intersects M₁₇+M₁₇−M₁₆: for a missed b and singleton positions x,y, both b−x and b−y must lie in M₁₇ and b−x−y in M₁₆, and the converse is exact. Empty intersections exclude the profile. For a hit, retain the witness and test actual rank-seven lifts; only an explicit 58-term lift with exact indexed N₃₀=0 is a counterexample."
  }
}
