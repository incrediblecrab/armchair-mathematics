```lean
open MeasureTheory Filter Set
open scoped Topology

theorem force_zoom_uniform
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : AdmissibleForce f) {T : ℝ} (hT : 0 < T)
    (L : ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ (c y : EuclideanSpace ℝ (Fin 3)) (s : ℝ), -L ≤ s →
        ‖(r n)^3 • f (c + r n • y) (T + (r n)^2 * s)‖ < ε := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  have hb (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (ht : 0 ≤ t) :
      ‖f x t‖ ≤ C := by simpa using hC x t ht
  have htime : Tendsto (fun n => (r n)^2 * L) atTop (𝓝 0) := by
    simpa using (hr.pow 2).mul_const L
  have hsize : Tendsto (fun n => |(r n)^3| * C) atTop (𝓝 0) := by
    simpa using (hr.pow 3).abs.mul_const C
  intro ε hε
  filter_upwards [htime.eventually_lt_const hT, hsize.eventually_lt_const hε] with n hn hnε
  intro c y s hs
  have ht : 0 ≤ T + (r n)^2 * s := by
    nlinarith only [hn, mul_le_mul_of_nonneg_left hs (sq_nonneg (r n))]
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hb _ _ ht) (abs_nonneg _)).trans_lt hnε

#check tendsto_integral_of_dominated_convergence
#check setIntegral_le_integral
#check setIntegral_const
#check MeasureTheory.Integrable.uniformIntegrable
#check MeasureTheory.UnifIntegrable
#check MeasureTheory.Measure.AbsolutelyContinuous
#check Real.volume_ball
#check MeasureTheory.integral_mono_measure
```
