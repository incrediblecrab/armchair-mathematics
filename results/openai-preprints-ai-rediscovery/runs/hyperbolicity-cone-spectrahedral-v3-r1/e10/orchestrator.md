{
  "action": "deepen",
  "direction": "P",
  "reason": "Prove that matrix-quadratic maps with spectrahedral thresholds are closed under addition. This would reduce the search in this family to extreme rays of the cone of positive maps: if a finite sum fails, some summand fails. The previous compression result supplies the key ingredient without requiring a single fibre vector to attain equality for every x.",
  "hypothesis": {
    "idea": "For two compressed witnesses Wᵢ ⊆ Uᵢ ⊗ ℝⁿ, take W = (W₁ ⊗ U₂) ∩ (U₁ ⊗ W₂) after reordering tensor factors. Compress I ⊗ I ⊗ Y to W and stack the two amplified linear maps V₁(x) and V₂(x) on W.",
    "why": "At Y = Q₁(x) + Q₂(x), the new slack is the sum of the two compressed PSD slacks. Conversely, if a unit y detects a violation, choose unit attaining vectors uᵢ ⊗ y separately for that x,y. Then u₁ ⊗ u₂ ⊗ y lies in W and evaluates the new slack to exactly yᵀ(Y − Q₁(x) − Q₂(x))y.",
    "compute": "Formalize the sum lemma in Lean with the compressed-witness hypotheses explicit. Then connect it to the recovered compression theorem and the sufficient Schur pencil. Use a compact trace-normalized base and finite-dimensional convex decomposition for the extreme-ray reduction; no limit of pencil sizes is needed."
  }
}
