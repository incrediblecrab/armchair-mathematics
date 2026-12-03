```lean
theorem cut_ball_unit_chord_load :
    (∫ y : ℝ in (-1)..1, 1 / Real.sqrt (1-y^2)) = Real.pi := by
  have hd (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt Real.arcsin (1 / Real.sqrt (1-y^2)) y :=
    Real.hasDerivAt_arcsin hy.1.ne' hy.2.ne
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hi : IntervalIntegrable (fun y : ℝ => 1 / Real.sqrt (1-y^2)) volume (-1) 1 := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (g := Real.arcsin) Real.continuous_arcsin.continuousOn
    · simpa only [min_eq_left hab, max_eq_right hab] using hd
    · intro y _; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    Real.continuous_arcsin.continuousOn hd hi, Real.arcsin_one, Real.arcsin_neg_one]
  ring

theorem cut_ball_chord_load {a : ℝ} (ha : 0 < a) :
    (∫ y in -a..a, 1 / Real.sqrt (a^2-y^2)) = Real.pi := by
  have he (y : ℝ) : a^2-y^2 = a^2*(1-(a⁻¹*y)^2) := by
    field_simp <;> ring
  have hfun : (fun y : ℝ => 1 / Real.sqrt (a^2-y^2)) =
      fun y : ℝ => a⁻¹ * (1 / Real.sqrt (1-(a⁻¹*y)^2)) := by
    funext y
    rw [he y, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    simp [div_eq_mul_inv, mul_comm]
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left
      (fun z : ℝ => 1 / Real.sqrt (1-z^2)) (inv_ne_zero ha.ne')]
  simp [ha.ne', cut_ball_unit_chord_load, smul_eq_mul, ← mul_assoc]

theorem cut_ball_full_line_load (r : ℝ) :
    (∫ y : ℝ, 1 / Real.sqrt (r-y^2)) = if 0 < r then Real.pi else 0 := by
  by_cases hr : 0 < r
  · rw [if_pos hr]
    let a := Real.sqrt r
    have ha : 0 < a := Real.sqrt_pos.mpr hr
    have hs : a^2 = r := Real.sq_sqrt hr.le
    have hab : -a ≤ a := by linarith
    have hfun : (fun y : ℝ => 1 / Real.sqrt (r-y^2)) =
        (Ioc (-a) a).indicator (fun y : ℝ => 1 / Real.sqrt (a^2-y^2)) := by
      funext y
      by_cases hy : y ∈ Ioc (-a) a
      · rw [indicator_of_mem hy, hs]
      · rw [indicator_of_notMem hy]
        have hsq : r-y^2 ≤ 0 := by
          by_cases h : -a < y
          · have h' : a < y := lt_of_not_ge (fun h' => hy ⟨h,h'⟩)
            nlinarith only [hs, mul_nonneg (sub_nonneg.mpr h'.le) (by linarith : 0 ≤ y+a)]
          · have h' := le_of_not_gt h
            nlinarith only [hs, mul_nonneg (by linarith : 0 ≤ -y-a) (by linarith : 0 ≤ -y+a)]
        simp [Real.sqrt_eq_zero_of_nonpos hsq]
    rw [hfun, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]
    exact cut_ball_chord_load ha
  · rw [if_neg hr]
    have hfun : (fun y : ℝ => 1 / Real.sqrt (r-y^2)) = fun _ => 0 := by
      funext y
      simp [Real.sqrt_eq_zero_of_nonpos (show r-y^2 ≤ 0 by linarith [sq_nonneg y])]
    simp [hfun]

theorem cut_homothetic_independent_normals {N : Type*} (whole cap rest : N → ℝ)
    {q target : ℝ} (hq : q ∈ Icc 0 1)
    (hcap : ∀ n, cap n = q * whole n)
    (hsplit : ∀ n, whole n ≤ cap n + rest n)
    (hwhole : ∀ n, target ≤ whole n) (n₁ n₂ : N) :
    target ≤ cap n₁ + rest n₂ := by
  have hr : (1-q)*whole n₂ ≤ rest n₂ := by
    have h := hsplit n₂
    rw [hcap] at h
    linarith only [h]
  rw [hcap]
  linarith only [hr, mul_le_mul_of_nonneg_left (hwhole n₁) hq.1,
    mul_le_mul_of_nonneg_left (hwhole n₂) (sub_nonneg.mpr hq.2)]
```
