{
  "action": "deepen",
  "reason": "No candidate currently challenges the conjecture. Hyperplane excess three is the first untested case where three chain layers can interact, and a closure-chain formula makes it possible to test all rank-three dual types together.",
  "hypothesis": {
    "idea": "The existing separators still work for hyperplanes of size r+2 after grouping layer positions by simultaneous lower bounds. Test the four ordered rank-drop patterns (3), (2,1), (1,2), and (1,1,1).",
    "why": "Let Q be the rank-three dual of the hyperplane restriction. Complements along a maximal flat chain are cyclic sets of Q. Read backwards, a closure jump of rank d adds a (d+1)-element circuit modulo the preceding closure. Fix the descending closure chain F_0>...>F_k and these circuits. At forward jump position h_j, put e_j=|F_{j-1}\\F_j|−d_j−1. Those e_j remaining elements must occupy singleton slots before h_j. Assigning slots in deadline order gives multiplicity proportional to ∏_j binom(h_j−j−Σ_{i<j}e_i,e_j), with impossible placements counted as zero. Each factor is nondecreasing in its own position, giving a nonnegative combination of grouped upper tails.",
    "compute": "Check the multiplicity formula against directly enumerated small flat lattices, then test grouped prefix signs exactly at ranks 5–32, extending toward 76 if they pass. If a tail fails, use its positions to select realizable rank-three Q with matching closure sizes and test M=T_r(Q*⊕U_{m,m}) for varying m. A failed tail is not a counterexample: report M only if flags and K⁻¹V agree and the exact negative Sturm count is below the square-free degree of Γ."
  }
}
