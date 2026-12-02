{
  "action": "deepen",
  "reason": "The realized-array scan tested new adjacencies on existing vertex sets, not covers of those graphs. Antipodal double covers are a targeted next step: they have the reflected cosine drop seen in the Golay example, and a diameter-4 quotient already gives access to diameter 9 without assuming bipartiteness.",
  "hypothesis": {
    "idea": "A nonbipartite antipodal double cover of a known distance-regular quotient may have an interior score strictly above both endpoints.",
    "why": "For a double cover of diameter d, the second-eigenvalue cosines satisfy u_{d-j}=-u_j. Thus the quotient's early layers control the late score changes. The possible cover arrays can be screened before constructing any lifts.",
    "compute": "Start with realized quotients of diameter m≥4 and intersection numbers B_j,C_j. For d=2m or 2m+1, retain b_j=B_j for j<m and c_j=C_j for j<m, and reflect by b_j=c_{d-j}. For even d require c_m=C_m/2 integral; for odd d set c_m=C_m and enumerate 1≤b_m=c_{m+1}≤k−C_m. Isolate θ₁ and test both strict endpoint inequalities at each eligible i. Only for a surviving array, construct a lift: set spanning-tree edge voltages to zero and solve over F₂ for voltages summing to zero on every quotient cycle shorter than d, since such a cycle cannot join opposite fiber vertices. Check nonzero solutions for the predicted layer-neighbor counts. Report a counterexample only with an explicit quotient, voltage assignment, and exact signs at the same index."
  }
}
