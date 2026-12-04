```lean
open scoped ComplexConjugate BigOperators

noncomputable def heightSamplePoint (T : ℝ) (N j : ℕ) : ℂ :=
  ⟨2, T + (j : ℝ) / (N : ℝ)⟩

theorem height_sample_factor_bound {s p : ℂ} (hp : p.re = 2)
    (hl : 3 / 4 ≤ s.re) (hu : s.re ≤ 7 / 8) (hd : |s.im - p.im| ≤ 1) :
    ‖(s - p) / (s + conj p - 1)‖ ^ 2 ≤ 41 / 65 := by
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  have hn := mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 13 / 4 - s.re by linarith)
  have hb := mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ s.re + 11 / 4 by linarith)
  have hv := mul_nonneg (show 0 ≤ 1 + (s.im - p.im) by linarith)
    (sub_nonneg.mpr hd₂)
  rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im, hp, sub_zero, ← sub_eq_add_neg]
  apply (div_le_iff₀ (by nlinarith only [hb, sq_nonneg (s.im - p.im)])).2
  nlinarith only [hn, hb, hv]

theorem height_sample_product_bound (T : ℝ) (N : ℕ) {s : ℂ}
    (hl : 3 / 4 ≤ s.re) (hu : s.re ≤ 7 / 8)
    (hb : T ≤ s.im) (ht : s.im ≤ T + 1) :
    (∏ j ∈ Finset.range N, ‖(s - heightSamplePoint T N j) /
      (s + conj (heightSamplePoint T N j) - 1)‖ ^ 2) ≤ (41 / 65 : ℝ) ^ N := by
  have h (j : ℕ) (hj : j < N) :
      ‖(s - heightSamplePoint T N j) /
        (s + conj (heightSamplePoint T N j) - 1)‖ ^ 2 ≤ 41 / 65 := by
    have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hj)
    have hq : (j : ℝ) / (N : ℝ) < 1 :=
      (div_lt_one hN).2 (by exact_mod_cast hj)
    have hq₀ : 0 ≤ (j : ℝ) / (N : ℝ) := by positivity
    apply height_sample_factor_bound rfl hl hu
    change |s.im - (T + (j : ℝ) / (N : ℝ))| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have aux (k : ℕ) (hk : k ≤ N) :
      (∏ j ∈ Finset.range k, ‖(s - heightSamplePoint T N j) /
        (s + conj (heightSamplePoint T N j) - 1)‖ ^ 2) ≤ (41 / 65 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul (ih (by omega)) (h k (by omega))
        (sq_nonneg _) (pow_nonneg (by norm_num) _)
  exact aux N le_rfl
```
