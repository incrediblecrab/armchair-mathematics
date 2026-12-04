```lean
theorem continuous_flat_xray_kernel {a b : ℝ} (hab : a < b) :
    ∃ f : Space → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧
      (∀ z, b ≤ ‖z‖ ^ 2 → f z = 0) ∧
      ∀ u p : Space, ‖u‖ = 1 → inner ℝ p u = 0 →
        (∫ t : ℝ, f (p + t • u)) =
          (max (b - ‖p‖ ^ 2) 0 - max (a - ‖p‖ ^ 2) 0) / (b - a) := by
  let g : ℝ → ℝ → ℝ := fun q t => Real.sqrt (q - t ^ 2)
  have hc (q : ℝ) : Continuous (g q) := by
    dsimp [g]
    fun_prop
  have hi (q : ℝ) : Integrable (g q) := by
    let s := Icc (-(|q| + 1)) (|q| + 1)
    have he : s.indicator (g q) = g q := by
      funext t
      by_cases ht : t ∈ s
      · exact indicator_of_mem ht _
      · rw [indicator_of_notMem ht]
        symm
        apply Real.sqrt_eq_zero_of_nonpos
        by_cases hl : -(|q| + 1) ≤ t
        · have hr : |q| + 1 < t := lt_of_not_ge (fun hu => ht ⟨hl, hu⟩)
          nlinarith only [hr, le_abs_self q, abs_nonneg q, sq_nonneg (t - 1)]
        · have hr := lt_of_not_ge hl
          nlinarith only [hr, le_abs_self q, abs_nonneg q, sq_nonneg (t + 1)]
    rw [← he, integrable_indicator_iff (show MeasurableSet s from measurableSet_Icc)]
    exact (hc q).continuousOn.integrableOn_Icc
  let C := ∫ t : ℝ, g 1 t
  have hC : 0 < C := by
    let J := Icc (-(1 / 2 : ℝ)) (1 / 2)
    have hJ : MeasurableSet J := measurableSet_Icc
    have hJi : Integrable (J.indicator (fun _ : ℝ => (1 / 2 : ℝ))) :=
      (integrable_indicator_iff hJ).2 continuous_const.continuousOn.integrableOn_Icc
    have h := integral_mono hJi (hi 1) (fun t => show
        J.indicator (fun _ : ℝ => (1 / 2 : ℝ)) t ≤ g 1 t by
      by_cases ht : t ∈ J
      · rw [indicator_of_mem ht]
        have hl : -(1 / 2 : ℝ) ≤ t := ht.1
        have hr : t ≤ 1 / 2 := ht.2
        calc
          (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
            (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
          _ ≤ g 1 t := Real.sqrt_le_sqrt (by
            nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)])
      · rw [indicator_of_notMem ht]
        exact Real.sqrt_nonneg _)
    rw [integral_indicator hJ, setIntegral_const] at h
    norm_num [J, Measure.real, Real.volume_Icc, smul_eq_mul] at h
    dsimp only [C]
    linarith only [h]
  -- A semicircle of squared radius q has integral q times the unit one.
  have hscale (q : ℝ) : (∫ t : ℝ, g q t) = max q 0 * C := by
    by_cases hq : 0 < q
    · let r := Real.sqrt q
      have hr : 0 < r := Real.sqrt_pos.mpr hq
      have hr₂ : r ^ 2 = q := Real.sq_sqrt hq.le
      have he (t : ℝ) : g q t = r * g 1 (t / r) := by
        dsimp only [g]
        have hh : q - t ^ 2 = r ^ 2 * (1 - (t / r) ^ 2) := by
          rw [← hr₂]
          field_simp [hr.ne'] <;> ring
        rw [hh, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
      have hs : (∫ t : ℝ, g 1 (t / r)) = r * C := by
        dsimp only [C]
        first
        | simpa [abs_of_pos hr, smul_eq_mul] using (Measure.integral_comp_div (g 1) r)
        | simpa [abs_of_pos hr, smul_eq_mul] using (Measure.integral_comp_div r (g 1))
        | simpa [div_eq_mul_inv, mul_comm, abs_of_pos hr, smul_eq_mul] using
            (Measure.integral_comp_mul_left (g 1) r⁻¹)
        | have H : (∫ t : ℝ, g 1 (t / r)) = |r| • ∫ t : ℝ, g 1 t := by exact?
          simpa [abs_of_pos hr, smul_eq_mul] using H
      calc
        (∫ t : ℝ, g q t) = ∫ t : ℝ, r * g 1 (t / r) := by simp_rw [he]
        _ = max q 0 * C := by
          rw [integral_const_mul, hs, max_eq_left hq.le, ← hr₂]
          ring
    · have he (t : ℝ) : g q t = 0 :=
        Real.sqrt_eq_zero_of_nonpos (by linarith only [le_of_not_gt hq, sq_nonneg t])
      simp [he, max_eq_right (le_of_not_gt hq)]
  let f : Space → ℝ := fun z =>
    ((b - a) * C)⁻¹ * (Real.sqrt (b - ‖z‖ ^ 2) - Real.sqrt (a - ‖z‖ ^ 2))
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · dsimp only [f]
    fun_prop
  · intro z
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (sub_nonneg.mpr hab.le) hC.le))
      (sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_sub_right hab.le _)))
  · intro z hz
    simp [f, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hz),
      Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (hab.le.trans hz))]
  · intro u p hu hp
    have hn (t : ℝ) : ‖p + t • u‖ ^ 2 = ‖p‖ ^ 2 + t ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, hp, norm_smul, hu, mul_one,
        Real.norm_eq_abs, sq_abs]
      ring
    have he (t : ℝ) : f (p + t • u) = ((b - a) * C)⁻¹ *
        (g (b - ‖p‖ ^ 2) t - g (a - ‖p‖ ^ 2) t) := by
      simp only [f, g, hn, sub_add_eq_sub_sub]
    simp_rw [he]
    rw [integral_const_mul, integral_sub (hi _) (hi _)]
    simp only [hscale]
    field_simp [hC.ne', (sub_pos.mpr hab).ne'] <;> ring
```
