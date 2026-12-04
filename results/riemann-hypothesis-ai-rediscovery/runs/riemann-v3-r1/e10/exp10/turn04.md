```lean
open Filter
open scoped Topology

theorem folded_local_error_small {u d : ℂ} {q : ℝ}
    (hd : d ≠ 0) (hq : 0 ≤ q) (hqu : q < ‖u‖) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * q^(2*n) < ‖d * u^(2*n+1)‖ / 4 := by
  have hu : 0 < ‖u‖ := hq.trans_lt hqu
  have hr := div_nonneg hq hu.le
  have hr' := (div_lt_one hu).2 hqu
  have hr2 : (q / ‖u‖)^2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hr') (show 0 < 1 + q / ‖u‖ by linarith)]
  have hlim : Tendsto (fun n : ℕ => C * ((q / ‖u‖)^2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hr2)
  have hδ : 0 < ‖d‖ * ‖u‖ / 4 := by
    exact div_pos (mul_pos (norm_pos_iff.mpr hd) hu) (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop, C * ((q / ‖u‖)^2)^n < ‖d‖ * ‖u‖ / 4 :=
    hlim.eventually (Iio_mem_nhds hδ)
  filter_upwards [hev] with n hn
  rw [← pow_mul, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hu _)] at hn
  rw [norm_mul, norm_pow, pow_succ]
  linarith only [hn]

theorem folded_local_four_tests_impossible (z : ℂ)
    (h₁ : -(‖z‖ / 4) < (z * (1 : ℂ)^2).re)
    (h₂ : -(‖z‖ / 4) < (z * Complex.I^2).re)
    (h₃ : -(‖z‖ / 4) < (z * (1 + Complex.I)^2).re)
    (h₄ : -(‖z‖ / 4) < (z * (1 - Complex.I)^2).re) : False := by
  simp only [one_pow, mul_one] at h₁
  rw [Complex.I_sq, mul_neg_one, Complex.neg_re] at h₂
  have hp : (z * (1 + Complex.I)^2).re = -2 * z.im := by
    norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring
  have hm : (z * (1 - Complex.I)^2).re = 2 * z.im := by
    norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring
  rw [hp] at h₃
  rw [hm] at h₄
  have hre : |z.re| < ‖z‖ / 4 := abs_lt.mpr ⟨h₁, by linarith only [h₂]⟩
  have him : |z.im| < ‖z‖ / 8 := abs_lt.mpr ⟨by linarith only [h₄], by linarith only [h₃]⟩
  linarith only [hre, him, Complex.norm_le_abs_re_add_abs_im z, norm_nonneg z]

theorem folded_local_pair_obstruction {d u : ℂ} {q : ℝ}
    (hd : d ≠ 0) (hq : 0 ≤ q) (hqu : q < ‖u‖)
    (h : ∀ b : ℂ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      0 ≤ (d * u^(2*n+1) * b^2).re + C * q^(2*n)) : False := by
  have ht (b : ℂ) : ∀ᶠ n : ℕ in atTop,
      -(‖d * u^(2*n+1)‖ / 4) < (d * u^(2*n+1) * b^2).re := by
    obtain ⟨C, hC⟩ := h b
    filter_upwards [hC, folded_local_error_small hd hq hqu C] with n hn hs
    linarith only [hn, hs]
  have bad : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [ht 1, ht Complex.I, ht (1+Complex.I), ht (1-Complex.I)]
      with n h₁ h₂ h₃ h₄
    exact folded_local_four_tests_impossible _ h₁ h₂ h₃ h₄
  obtain ⟨_, hfalse⟩ := bad.exists
  exact hfalse

theorem folded_local_negative_axis_obstruction {d x q C : ℝ}
    (hd : 0 < d) (hx : x < 0) (hq : 0 ≤ q) (hqx : q < |x|)
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ d * x^(2*n+1) + C * q^(2*n)) : False := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hqx' : q < ‖(x : ℂ)‖ := by simpa [Real.norm_eq_abs] using hqx
  have bad : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [h, folded_local_error_small hd' hq hqx' C] with n hn he
    have hneg : d * x^(2*n+1) ≤ 0 := by
      rw [pow_succ, pow_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hd.le
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg _) n) hx.le)
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos hneg] at he
    linarith only [hn, he, hneg]
  obtain ⟨_, hfalse⟩ := bad.exists
  exact hfalse
```
