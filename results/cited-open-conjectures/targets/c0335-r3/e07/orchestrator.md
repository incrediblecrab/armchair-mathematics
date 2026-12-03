{
  "action": "deepen",
  "reason": "The centroid search can test all trees at an untested higher degree without separating the complete tree from its rivals. At the complete tree’s exact spectral radius, a tie is harmless and a strict improvement yields a witness.",
  "hypothesis": {
    "idea": "Test (n, Δ) = (63, 8). The complete tree C is the full depth-two tree on 65 vertices with two leaves removed from one parent. The sibling-transfer result rules out splitting that deficit, but not a rival of greater depth.",
    "why": "Set s = 2/ρ(C) and F_T(s) = τᵀ(L+sI)⁻¹τ, where τᵢ = 2−deg(i). The tree identity gives F_T(2/ρ(T)) = 62. Since F_T is strictly decreasing, ρ(T) < ρ(C) if and only if F_T(s) > 62.",
    "compute": "Represent ρ(C) by its symmetry-quotient polynomial and a rational isolating interval. Maximize F_T(s) by centroid messages over 63-vertex trees, allowing centroid branches of size at most 31 and tracking whether degree 8 occurs. Retain witness pointers and use exact comparisons for pruning and the final threshold. A maximum of 62 excludes every rival at this pair; above 62, reconstruct the edge list and certify the strict spectral inequality independently with disjoint rational distance-matrix bounds."
  }
}
