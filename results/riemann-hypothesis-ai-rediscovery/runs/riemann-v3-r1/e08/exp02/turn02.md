```lean
noncomputable def pickZetaB (s : ℂ) : ℂ :=
  if s = 1 then 1 / 4 else (s - 1) * riemannZeta s / (4 * s ^ 2)

theorem pickZetaB_one : pickZetaB 1 = 1 / 4 := by
  simp [pickZetaB]

set_option maxRecDepth 8192 in
theorem pickZetaB_even_seeds :
    pickZetaB 2 = (Real.pi : ℂ)^2 / 96 ∧
    pickZetaB 4 = (Real.pi : ℂ)^4 / 1920 := by
  have hb2 : bernoulli 2 = 1 / 6 := by decide +kernel
  have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
  have hz2 := riemannZeta_two_mul_nat (k := 1) (by decide)
  have hz4 := riemannZeta_two_mul_nat (k := 2) (by decide)
  norm_num [hb2, hb4, Nat.factorial] at hz2 hz4
  constructor <;> norm_num [pickZetaB, hz2, hz4] <;> ring

theorem pickZetaB_zero_free_iff :
    P ↔ ∀ s : ℂ, 1 / 2 < s.re → pickZetaB s ≠ 0 := by
  constructor
  · intro hp s hs
    by_cases h1 : s = 1
    · subst s
      norm_num [pickZetaB]
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hz : riemannZeta s ≠ 0 := by
      by_cases ht : s.re < 1
      · exact P_iff_right_half_strip.mp hp s hs ht
      · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt ht)
    rw [pickZetaB, if_neg h1]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) hz)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hs0))
  · intro h
    apply P_iff_right_half_strip.mpr
    intro s hs ht hz
    have h1 : s ≠ 1 := by rintro rfl; norm_num at ht
    exact h s hs (by simp [pickZetaB, h1, hz])

theorem pickZetaB_bound_of_floor_integral {s J : ℂ} (hs : 1 / 2 < s.re)
    (hrep : s ≠ 1 → riemannZeta s = s / (s - 1) - s * J)
    (hJ : ‖J‖ ≤ 1 / s.re) : ‖pickZetaB s‖ < 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hform : pickZetaB s = (1 - (s - 1) * J) / (4 * s) := by
    by_cases h1 : s = 1
    · subst s
      norm_num [pickZetaB]
    · rw [pickZetaB, if_neg h1, hrep h1]
      field_simp [hs0, sub_ne_zero.mpr h1] <;> ring
  have hd : ‖s - 1‖ ≤ ‖s‖ := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (norm_nonneg s) h.le 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero] at hsq
    nlinarith
  have hj : ‖J‖ < 2 :=
    hJ.trans_lt ((div_lt_iff₀ (show 0 < s.re by linarith)).2 (by linarith))
  have hn := norm_pos_iff.mpr hs0
  have hnum := norm_sub_le (1 : ℂ) ((s - 1) * J)
  rw [norm_one, norm_mul] at hnum
  rw [hform, norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num,
    div_lt_iff₀ (by positivity)]
  linarith only [hnum, mul_le_mul_of_nonneg_right hd (norm_nonneg J),
    mul_lt_mul_of_pos_left hj hn, Complex.re_le_norm s, hs]
```
