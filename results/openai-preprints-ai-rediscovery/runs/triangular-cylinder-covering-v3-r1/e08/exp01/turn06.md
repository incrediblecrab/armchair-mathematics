```lean
open scoped ENNReal

theorem corner_window_kernel_bound (z : ℝ) :
    (∫⁻ q : ℝ in Ioc (4*z) (8*z), ENNReal.ofReal (1/q)) ≤ 1 := by
  by_cases hz : 0 < z
  · have hp : 0 < 4*z := by linarith
    calc
      _ ≤ ∫⁻ _ : ℝ in Ioc (4*z) (8*z), ENNReal.ofReal (1/(4*z)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with q hq
        exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hp hq.1.le)
      _ = 1 := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
          ← ENNReal.ofReal_mul (by positivity)]
        have hh : 1/(4*z)*(8*z-4*z) = 1 := by field_simp; ring
        rw [hh, ENNReal.ofReal_one]
  · have h : ¬ 4*z < 8*z := by linarith
    simp [Ioc_eq_empty h]

theorem corner_window_transfer (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q : ℝ, ∫⁻ z : ℝ in Ico (q/8) (q/4), ENNReal.ofReal (1/q) * f z) ≤
      ∫⁻ z : ℝ, f z := by
  classical
  let W (q z : ℝ) : ℝ≥0∞ :=
    if 4*z < q ∧ q ≤ 8*z then ENNReal.ofReal (1/q) * f z else 0
  have hw : Measurable (Function.uncurry W) := by
    change Measurable (fun p : ℝ × ℝ =>
      if 4*p.2 < p.1 ∧ p.1 ≤ 8*p.2 then ENNReal.ofReal (1/p.1) * f p.2 else 0)
    apply Measurable.ite
    · exact (measurableSet_lt (measurable_const.mul measurable_snd) measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_const.mul measurable_snd))
    · fun_prop
    · exact measurable_const
  have he (q : ℝ) :
      (∫⁻ z : ℝ in Ico (q/8) (q/4), ENNReal.ofReal (1/q) * f z) =
        ∫⁻ z : ℝ, W q z := by
    rw [← lintegral_indicator measurableSet_Ico]
    apply lintegral_congr_ae
    filter_upwards [] with z
    have hz : z ∈ Ico (q/8) (q/4) ↔ 4*z < q ∧ q ≤ 8*z := by
      change q/8 ≤ z ∧ z < q/4 ↔ _
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    by_cases h : 4*z < q ∧ q ≤ 8*z <;> simp [W, Set.indicator, hz, h]
  simp_rw [he]
  rw [lintegral_lintegral_swap hw.aemeasurable]
  apply lintegral_mono
  intro z
  have hm : Measurable (fun q : ℝ => ENNReal.ofReal (1/q)) := by fun_prop
  calc
    (∫⁻ q : ℝ, W q z) =
        ∫⁻ q : ℝ in Ioc (4*z) (8*z), ENNReal.ofReal (1/q) * f z := by
      rw [← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr_ae
      filter_upwards [] with q
      by_cases h : 4*z < q ∧ q ≤ 8*z <;> simp [W, Set.indicator, mem_Ioc, h]
    _ = (∫⁻ q : ℝ in Ioc (4*z) (8*z), ENNReal.ofReal (1/q)) * f z := by
      rw [lintegral_mul_const _ hm]
    _ ≤ 1 * f z := by gcongr; exact corner_window_kernel_bound z
    _ = f z := one_mul _
```
