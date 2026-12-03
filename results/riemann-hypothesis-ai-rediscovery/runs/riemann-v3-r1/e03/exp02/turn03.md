```lean
theorem pairDisk_zero_of_boundary_approx {U : Set ℂ}
    (hU : Bornology.IsBounded U) {f q : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closure U))
    (hq : DifferentiableOn ℂ q (closure U))
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hq₀ : q z₀ = 0)
    (hb : ∀ z ∈ frontier U, ‖f z - q z‖ < ‖q z‖) :
    ∃ z ∈ U, f z = 0 := by
  by_contra! hno
  have hn : ∀ z ∈ closure U, f z ≠ 0 := by
    intro z hz
    by_cases hzU : z ∈ U
    · exact hno z hzU
    · have hzf : z ∈ frontier U := ⟨hz, fun hi => hzU (interior_subset hi)⟩
      intro he
      simpa [he] using hb z hzf
  have hd : DifferentiableOn ℂ (fun z => Complex.exp (-(q z / f z))) (closure U) := by
    intro z hz
    exact Complex.differentiableAt_exp.comp_differentiableWithinAt z
      (((hq z hz).div (hf z hz) (hn z hz)).neg)
  have hc : DiffContOnCl ℂ (fun z => Complex.exp (-(q z / f z))) U :=
    ⟨hd.mono subset_closure, hd.continuousOn⟩
  have hbound (z : ℂ) (hz : z ∈ frontier U) :
      ‖Complex.exp (-(q z / f z))‖ ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have hnz := hn z hz.1
    have he : 1 - q z / f z = (f z - q z) / f z := by
      rw [sub_div, div_self hnz]
    have hdist : ‖1 - q z / f z‖ < ‖q z / f z‖ := by
      rw [he, norm_div, norm_div]
      exact div_lt_div_of_pos_right (hb z hz) (norm_pos_iff.mpr hnz)
    have hsum : 0 < ‖q z / f z‖ + ‖1 - q z / f z‖ := by
      linarith only [hdist, norm_nonneg (1 - q z / f z)]
    have hsq : ‖1 - q z / f z‖ ^ 2 < ‖q z / f z‖ ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr hdist) hsum]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im] at hsq
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_exp]
    nlinarith only [hsq]
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hU hc hbound
    (subset_closure hz₀)
  have h₁ : (1 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    simpa only [hq₀, zero_div, neg_zero, Complex.exp_zero, norm_one] using hle
  have h₂ : Real.exp (-(1 / 2 : ℝ)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  exact (not_lt_of_ge h₁) h₂

theorem pairDisk_nonreal_zero_of_boundary_approx {U : Set ℂ}
    (hU : Bornology.IsBounded U) {f q : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closure U))
    (hq : DifferentiableOn ℂ q (closure U))
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hq₀ : q z₀ = 0)
    (hb : ∀ z ∈ frontier U, ‖f z - q z‖ < ‖q z‖)
    (hdiam : ∀ z ∈ U, z.im = 0 → ‖f z - q z‖ < ‖q z‖) :
    ∃ z ∈ U, z.im ≠ 0 ∧ f z = 0 := by
  obtain ⟨z, hz, he⟩ := pairDisk_zero_of_boundary_approx hU hf hq hz₀ hq₀ hb
  refine ⟨z, hz, ?_, he⟩
  intro hi
  simpa [he] using hdiam z hz hi

theorem pairDisk_quadratic_circle_bound (A z : ℂ) (t : ℝ) :
    ‖A‖ * (‖z‖ ^ 2 - t ^ 2) ≤ ‖A * (z ^ 2 + (t : ℂ) ^ 2)‖ := by
  have h := norm_sub_le (z ^ 2 + (t : ℂ) ^ 2) ((t : ℂ) ^ 2)
  rw [add_sub_cancel_right, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at h
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) (norm_nonneg A)

theorem pairDisk_quadratic_diameter_bound (A z : ℂ) (t : ℝ) (hz : z.im = 0) :
    ‖A‖ * t ^ 2 ≤ ‖A * (z ^ 2 + (t : ℂ) ^ 2)‖ := by
  have he : z ^ 2 + (t : ℂ) ^ 2 = ((z.re ^ 2 + t ^ 2 : ℝ) : ℂ) := by
    push_cast
    congr 2
    exact Complex.ext (by simp) (by simpa using hz)
  rw [norm_mul, he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg z.re]) (norm_nonneg A)
```
