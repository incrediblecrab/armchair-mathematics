```lean
namespace MaterialTurn

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem no_cap_over_turn
    {w ξ wq ξq : ℝ → X} {S : ℝ} (R : X ≃ₗᵢ[ℝ] X)
    (hw : ∀ q ∈ uIcc 0 S, HasDerivAt w (wq q) q)
    (hξ : ∀ q ∈ uIcc 0 S, HasDerivAt ξ (ξq q) q)
    (cw : ContinuousOn wq (uIcc 0 S))
    (cξ : ContinuousOn ξq (uIcc 0 S))
    (wS : w S = R (w 0)) (ξS : ξ S = R (ξ 0)) :
    (∫ q in 0..S, Inner.inner ℝ (wq q) (ξ q)) =
      -(∫ q in 0..S, Inner.inner ℝ (w q) (ξq q)) := by
  rw [VortexTube.line_integration_by_parts hw hξ cw cξ, wS, ξS,
    R.inner_map_map, sub_self, zero_sub]

theorem period_rescale (r speed grad : ℝ → ℝ) (a b : ℝ)
    {l : ℝ} (hl : 0 < l) :
    (∫ s in a..b, (r s / l) * (speed s / l) / (l * grad s)) =
      (∫ s in a..b, r s * speed s / grad s) / l ^ 3 := by
  calc
    _ = ∫ s in a..b, (l ^ 3)⁻¹ * (r s * speed s / grad s) := by
      apply intervalIntegral.integral_congr
      intro s _
      by_cases hg : grad s = 0
      · simp [hg]
      · field_simp [hl.ne', hg] <;> ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, div_eq_mul_inv, mul_comm]

end MaterialTurn
```
