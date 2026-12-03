{
  "action": "deepen",
  "reason": "The searches keep returning to balanced tripartite graphs. In such a graph, either endpoint pair of any edge identifies all three parts by adjacency alone. This suggests a certificate that is exact at equality but does not require finding a large induced tripartite core.",
  "hypothesis": {
    "idea": "For every K₄-free graph with 2m > 4n²/9, the four adjacency patterns 00, 01, 10, 11 around edges support a PSD matrix Y with ‖A+Y‖_F² ≤ 4n²/9.",
    "why": "The 11 class is always independent. At balanced tripartite equality, the three nonempty classes are exactly the parts, and the Gram matrix with entries 1[same part]−1/3 attains the target. Away from equality, certificates from different edges can be combined without requiring any single partition to work.",
    "compute": "For each edge e, let P_e contain the normalized indicators of its nonempty classes and set Q_e=P_eᵀAP_e. First test max_e ‖(Q_e)_−‖_F² ≥ 2m−4n²/9; this suffices by taking Y=P_e(Q_e)_−P_eᵀ, where the negative part is PSD. On survivors, minimize ‖A+Σ_e P_e K_e P_eᵀ‖_F² over K_e PSD, using bag multiplicities on weighted templates. If this succeeds broadly, seek a shared rational Gram matrix on the four patterns: averaging it over oriented edges and clearing denominators makes the bound depend on counts on at most six vertices. A failed certificate is only a search lead; verify any actual violation by exact clique number and positive-root isolation."
  }
}
