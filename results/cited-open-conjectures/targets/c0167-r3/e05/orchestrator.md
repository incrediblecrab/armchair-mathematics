{
  "action": "deepen",
  "reason": "A compression bound excludes every graph with minimum degree δ ≥ n/∛16. Let H=I−J/n, D=n/2−R and V=Var(d). Interlacing gives λ₂+1 ≤ ‖H(A+I)H‖_F, whose square is n²/4−(mean(d)+1−n/2)²−2V. The edge-difference identity gives D ≤ Σ_edges(d_u−d_v)²/(8δ³) ≤ n²V/(8δ³). Thus nD ≤ 2V in this regime, so R² ≥ n²/4−2V ≥ (λ₂+1)². A counterexample must have a genuinely low-degree vertex.",
  "hypothesis": {
    "idea": "Test whether R² ≥ T := 2m+n−(λ₁+1)²−(λₙ+1)² for every connected graph with n≥3.",
    "why": "Exactly T=Σ_{i=2}^{n−1}(λᵢ+1)², so this stronger inequality would prove #643. It is tight on two disjoint equal cliques and also on two disjoint equal stars. The star case gives a distinct tight regime that the clique searches did not probe.",
    "compute": "Start with two stars having independently variable leaf counts. Make them connected by allowing shared leaves, a hub–hub edge, and private leaf–leaf matching edges; then allow a clique among a subset of private leaves. Use equitable quotients and within-cell eigenvalues to enclose λ₁ and λₙ exactly and count R by edge type. For every profile with T>R², test λ₂>R−1 directly by rational inertia. A failure of the stronger bound alone is not a counterexample."
  }
}
