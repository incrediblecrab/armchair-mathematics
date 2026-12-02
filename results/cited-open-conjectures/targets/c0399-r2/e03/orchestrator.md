{
  "action": "deepen",
  "reason": "The wall scans suggest an invariant: red wins move between mutations without changing their total. A periodic cluster dilogarithm identity could explain that cancellation across all generic labelings, not just adjacent chambers.",
  "hypothesis": {
    "idea": "Apply the Rogers dilogarithm identity to the belt’s Y-variables. With the convention Y = Γ-monomial/Δ-monomial at mutation, substituting x_i = exp(L λ_i) gives log(Y)/L → d. For a generic labeling, the normalized dilogarithm of Y/(1+Y) therefore tends to 1 for red and 0 for blue.",
    "why": "The identity makes the sum independent of the initial positive Y-variables. If it applies on the prescribed belt period, one can evaluate its constant on unrestricted Y-data, even when those data do not lift to a T-labeling. This matters when Γ and Δ have equal Coxeter numbers and a symmetric T-labeling produces ties.",
    "compute": "First verify the full Y-seed period and the orientation of Y at both mutation colors; a sampled T-return is insufficient. Then use a common positive adjacency eigenvector v on each connected bigraph and prescribe tropical pre-mutation Y-values v_k z_t on two consecutive color batches. Check that the Y-recurrence reduces to z_(t+1)+z_(t−1) = 2 cos(π/hΓ) max(z_t,0) + 2 cos(π/hΔ) min(z_t,0). Starting at (−1,1), verify by the sine recurrence that one cycle has exactly hΓ positive and hΔ negative entries, with no zeros. Average over cyclic shifts of this reference solution: each of the n(hΓ+hΔ) mutation positions is positive on the fraction hΓ/(hΓ+hΔ) of shifts. Since the dilogarithm sum is shift-independent, its value must be hΓ n. Audit the period and identity hypotheses for non-tensor pairs before concluding."
  }
}
