```lean
open scoped BigOperators

noncomputable def shiftHPFactor (p : ℝ) (z : ℂ) : ℂ :=
  (z - (p : ℂ)) / (z + (p : ℂ))

noncomputable def shiftHPBasis (p : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt (2 * p n) : ℂ) / (z + (p n : ℂ))) *
    ∏ k ∈ Finset.range n, shiftHPFactor (p k) z

theorem shiftHP_den_pos {p : ℝ} {z : ℂ} (hp : 0 < p) (hz : 0 < z.re) :
    0 < ‖z + (p : ℂ)‖ :=
  lt_of_lt_of_le (by simpa only [Complex.add_re, Complex.ofReal_re] using add_pos hz hp)
    (Complex.re_le_norm _)

theorem shiftHP_gap {p : ℝ} {z : ℂ} (hp : 0 < p) (hz : 0 < z.re) :
    1 - ‖shiftHPFactor p z‖ ^ 2 = 4 * z.re * p / ‖z + (p : ℂ)‖ ^ 2 := by
  rw [shiftHPFactor, norm_div, div_pow]
  field_simp [(shiftHP_den_pos hp hz).ne'] <;>
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

theorem shiftHP_basis_norm_sq (p : ℕ → ℝ) (n : ℕ) (z : ℂ) (hp : 0 < p n) :
    ‖shiftHPBasis p n z‖ ^ 2 =
      (2 * p n / ‖z + (p n : ℂ)‖ ^ 2) *
        ‖∏ k ∈ Finset.range n, shiftHPFactor (p k) z‖ ^ 2 := by
  rw [shiftHPBasis, norm_mul, mul_pow, norm_div, div_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

theorem shiftHP_bessel_exact (p : ℕ → ℝ) (hp : ∀ n, 0 < p n)
    {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    (2 * z.re) * (∑ n ∈ Finset.range N, ‖shiftHPBasis p n z‖ ^ 2) +
      ‖∏ k ∈ Finset.range N, shiftHPFactor (p k) z‖ ^ 2 = 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, norm_mul, mul_pow,
      shiftHP_basis_norm_sq p n z (hp n)]
    linear_combination ih -
      (‖∏ k ∈ Finset.range n, shiftHPFactor (p k) z‖ ^ 2) * shiftHP_gap (hp n) hz

theorem shiftHP_factor_domination {p u : ℝ} {z : ℂ}
    (hp : 0 < p) (hu : 0 < u) (huz : u ≤ z.re)
    (hgeo : u * ‖z‖ ^ 2 ≤ (z.re - u) * p ^ 2) :
    ‖shiftHPFactor p z‖ ≤ ‖shiftHPFactor p (u : ℂ)‖ := by
  have hz := hu.trans_le huz
  have hreal : ‖(u : ℂ) + (p : ℂ)‖ = u + p := by
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (add_pos hu hp)]
  have hid : ‖z + (p : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + 2 * z.re * p + p ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hscale : u * ‖z + (p : ℂ)‖ ^ 2 ≤ z.re * (u + p) ^ 2 := by
    rw [hid]
    nlinarith only [hgeo, mul_nonneg hz.le (sq_nonneg u)]
  have hdiv : 4 * u * p / (u + p) ^ 2 ≤ 4 * z.re * p / ‖z + (p : ℂ)‖ ^ 2 := by
    apply (div_le_div_iff₀ (pow_pos (add_pos hu hp) 2)
      (pow_pos (shiftHP_den_pos hp hz) 2)).2
    linarith only [mul_le_mul_of_nonneg_left hscale (show 0 ≤ 4 * p by positivity)]
  have hgu := shiftHP_gap (z := (u : ℂ)) hp hu
  rw [Complex.ofReal_re, hreal] at hgu
  have hs : ‖shiftHPFactor p z‖ ^ 2 ≤ ‖shiftHPFactor p (u : ℂ)‖ ^ 2 := by
    linarith only [shiftHP_gap hp hz, hgu, hdiv]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs
```
