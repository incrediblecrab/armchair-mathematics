```lean
open scoped BigOperators

theorem dyadic_sample_geom_bound (q : ℂ) (hq : ‖q‖ = 1) (K : ℕ) :
    ‖1 - q‖ * ‖∑ k ∈ Finset.range K, q ^ k‖ ≤ 2 := by
  calc
    _ = ‖(∑ k ∈ Finset.range K, q ^ k) * (q - 1)‖ := by
      rw [norm_mul, norm_sub_rev (1 : ℂ) q, mul_comm]
    _ = ‖q ^ K - 1‖ := by rw [geom_sum_mul]
    _ ≤ ‖q ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp [norm_pow, hq] <;> norm_num

theorem dyadic_sample_chord_sq (t : ℝ) :
    ‖1 - Complex.exp (((-(2 * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.sin t) ^ 2 := by
  calc
    _ = (1 - Real.cos (2*t))^2 + (Real.sin (2*t))^2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im] <;> ring
    _ = 2 - 2 * Real.cos (2*t) := by
      nlinarith only [Real.sin_sq_add_cos_sq (2*t)]
    _ = _ := by
      rw [Real.cos_two_mul]
      nlinarith only [Real.sin_sq_add_cos_sq t]

theorem dyadic_sample_chord_lower (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    4 * min u (1-u) ≤
      ‖1 - Complex.exp (((-(2 * (Real.pi*u)) : ℝ) : ℂ) * Complex.I)‖ := by
  have low (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
      2*v ≤ Real.sin (Real.pi*v) := by
    have h₀ : 0 ≤ Real.pi*v := mul_nonneg Real.pi_pos.le hv
    have h₁ : Real.pi*v ≤ Real.pi/2 := by
      linarith only [mul_le_mul_of_nonneg_left hv' Real.pi_pos.le]
    have h : 2 / Real.pi * (Real.pi*v) ≤ Real.sin (Real.pi*v) := by
      first | exact Real.mul_le_sin h₀ h₁ | exact?
    rwa [show 2 / Real.pi * (Real.pi*v) = 2*v by field_simp [Real.pi_ne_zero]] at h
  have hs : 4 * min u (1-u) ≤ 2 * Real.sin (Real.pi*u) := by
    rcases le_total u (1-u) with hl | hr
    · rw [min_eq_left hl]
      linarith only [low u hu (by linarith only [hl])]
    · rw [min_eq_right hr]
      have h := low (1-u) (by linarith only [hu']) (by linarith only [hr])
      rw [mul_sub, mul_one, Real.sin_pi_sub] at h
      linarith only [h]
  apply hs.trans
  by_contra! h
  have hsq := mul_self_lt_mul_self (norm_nonneg _) h
  nlinarith only [hsq, dyadic_sample_chord_sq (Real.pi*u)]

theorem dyadic_sample_log_separation {A x : ℝ}
    (hA : 0 < A) (hx : A ≤ x) (hx' : x ≤ 2*A) :
    min (x-A) (2*A-x) / (2*A) ≤
      min (Real.log x - Real.log A) (Real.log (2*A) - Real.log x) := by
  have hx₀ := hA.trans_le hx
  have h₂ : 0 < 2*A := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos hA hx₀)
  have hr := Real.log_le_sub_one_of_pos (div_pos hx₀ h₂)
  rw [Real.log_div hA.ne' hx₀.ne'] at hl
  rw [Real.log_div hx₀.ne' h₂.ne'] at hr
  apply le_min
  · calc
      _ ≤ (x-A)/(2*A) := div_le_div_of_nonneg_right (min_le_left _ _) h₂.le
      _ ≤ (x-A)/x := div_le_div_of_nonneg_left (sub_nonneg.mpr hx) hx₀ hx'
      _ ≤ _ := by rw [sub_div, div_self hx₀.ne']; linarith only [hl]
  · calc
      _ ≤ (2*A-x)/(2*A) := div_le_div_of_nonneg_right (min_le_right _ _) h₂.le
      _ ≤ _ := by rw [sub_div, div_self h₂.ne']; linarith only [hr]
```
