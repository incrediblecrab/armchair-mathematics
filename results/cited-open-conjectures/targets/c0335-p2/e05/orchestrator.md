{
  "action": "deepen",
  "reason": "The frontier theorem rules out rearranging the last level. A scalar optimization over rooted branches can test all remaining shapes at a fixed (n, Δ), including trees with vacancies several levels above their deepest leaves.",
  "hypothesis": {
    "idea": "At z = ρ(C), the complete tree C maximizes H_T(z) = τᵀ(L_T + 2I/z)⁻¹τ, where τ_v = 2 − deg(v). A tree with H_T(z) > n−1 is exactly a counterexample.",
    "why": "The tree identity D⁻¹ = −L/2 + ττᵀ/[2(n−1)] gives H_T(z) > n−1 iff ρ(T) < z, with equality for C. Moreover, H_T(z) is the maximum over real vertex potentials x of 2τᵀx − (2/z)Σ_v x_v² − Σ_{uv∈E}(x_u−x_v)². Thus a branch interacts with the rest of the tree through just its parent potential.",
    "compute": "Start at (n, Δ) = (61,4), just beyond the exhausted range, then increase n. For each branch size k retain the upper envelope of its score as a function of parent potential p. For j children of sizes summing to k−1, maximize 2(1−j)x − (2/z)x² − (x−p)² plus the child scores at x. Each fixed branch yields a quadratic in p; discard branches nowhere above the others, keeping a reconstruction witness. At the global root omit the parent penalty and use 2(2−j)x. Track whether degree Δ is attained. Use exact comparisons at z = ρ(C) to certify a whole pair; if a strict winner appears, reconstruct its edges and certify U(T) < L(C) with rational distance-matrix Perron bounds."
  }
}
