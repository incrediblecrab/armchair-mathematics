```lean
namespace SwirlThickness

theorem dilate_integral {φ : ℝ → ℝ} (cφ : Continuous φ) {d : ℝ} (hd : d ≠ 0) (h : ℝ) :
    (∫ z in 0..d*h, φ (z / d)) = d * (∫ z in 0..h, φ z) := by
  let P := fun t : ℝ => ∫ y in 0..t, φ y
  have hp (t : ℝ) : HasDerivAt P (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (cφ.intervalIntegrable 0 t)
      cφ.stronglyMeasurable.stronglyMeasurableAtFilter cφ.continuousAt
  have hc : Continuous (fun z : ℝ => φ (z / d)) := cφ.comp (continuous_id.div_const d)
  have D (z : ℝ) : HasDerivAt (fun x => d * P (x / d)) (φ (z / d)) z := by
    have H : HasDerivAt (fun x => d * P (x / d)) (d * (φ (z / d) * (1 / d))) z :=
      ((hp _).comp z ((hasDerivAt_id z).div_const d)).const_mul d
    rwa [show d * (φ (z / d) * (1 / d)) = φ (z / d) by field_simp [hd]] at H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => D z) (hc.intervalIntegrable _ _)]
  simp [P, hd]

theorem column_energy {V W : ℝ → ℝ} (cV : Continuous V) (cW : Continuous W)
    {d : ℝ} (hd : d ≠ 0) (h H L σ : ℝ) :
    (∫ z in 0..d*h, (σ * H * W (z / d)) ^ 2 + (σ * L * (d * V (z / d))) ^ 2) =
      σ ^ 2 * (d * (H ^ 2 * ∫ z in 0..h, (W z) ^ 2) +
        d ^ 3 * (L ^ 2 * ∫ z in 0..h, (V z) ^ 2)) := by
  have i₁ : IntervalIntegrable (fun z : ℝ => (σ * H) ^ 2 * (W (z / d)) ^ 2) volume 0 (d*h) :=
    (continuous_const.mul ((cW.comp (continuous_id.div_const d)).pow 2)).intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun z : ℝ => (σ * L * d) ^ 2 * (V (z / d)) ^ 2) volume 0 (d*h) :=
    (continuous_const.mul ((cV.comp (continuous_id.div_const d)).pow 2)).intervalIntegrable _ _
  calc
    _ = ∫ z in 0..d*h, (σ * H) ^ 2 * (W (z / d)) ^ 2 +
          (σ * L * d) ^ 2 * (V (z / d)) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro z _
      dsimp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add i₁ i₂, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, dilate_integral (cW.pow 2) hd,
        dilate_integral (cV.pow 2) hd]
      ring

-- The meridional packet can have exactly prescribed energy while staying
-- inside a fixed vertical swirl plateau, for arbitrarily large amplitudes.
theorem normalize_energy {σ A B E dmax : ℝ} (hE : 0 < E) (hm : 0 < dmax)
    (fits : E ≤ σ ^ 2 * (dmax * A + dmax ^ 3 * B)) :
    ∃ d ∈ Ioc 0 dmax, σ ^ 2 * (d * A + d ^ 3 * B) = E := by
  let en := fun d : ℝ => σ ^ 2 * (d * A + d ^ 3 * B)
  have ce : Continuous en := by dsimp [en]; fun_prop
  have ez : en 0 = 0 := by simp [en]
  have he : E ∈ Icc (en 0) (en dmax) := ⟨ez.symm ▸ hE.le, fits⟩
  obtain ⟨d, hd, de⟩ := intermediate_value_Icc hm.le ce.continuousOn he
  refine ⟨d, ⟨lt_of_le_of_ne hd.1 ?_, hd.2⟩, de⟩
  intro e
  subst d
  linarith only [ez, de, hE]

end SwirlThickness
```
