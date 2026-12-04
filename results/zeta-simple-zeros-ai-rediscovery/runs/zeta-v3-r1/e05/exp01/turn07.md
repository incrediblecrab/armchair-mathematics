```lean
private theorem gammaEuler_norm_sq (w : ℂ) (j : ℕ) :
    ‖w + (j : ℂ)‖ ^ 2 = (w.re + (j : ℝ)) ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

theorem gammaEuler_sector_denominator {w : ℂ} {Y : ℝ}
    (hY : 1 ≤ Y) (him : Y ≤ |w.im|) (hre : -Y ≤ w.re) (j : ℕ) :
    (Y + j) * (Y + j + 1) ≤ 10 * ‖w + (j : ℂ)‖ ^ 2 := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hY2 : Y ^ 2 ≤ w.im ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by linarith : 0 ≤ Y) him 2
  have hu : 0 ≤ Y + (j : ℝ) := by linarith
  have hu2 : (Y + (j : ℝ)) ^ 2 ≤ (w.re + (j : ℝ) + 2 * Y) ^ 2 :=
    pow_le_pow_left₀ hu (by linarith) 2
  rw [gammaEuler_norm_sq]
  nlinarith only [hu2, hY2, sq_nonneg (2 * (w.re + (j : ℝ)) - Y),
    mul_nonneg hu (show 0 ≤ Y + (j : ℝ) - 1 by linarith)]

theorem gammaEuler_right_denominator {w : ℂ} (hre : 1 / 8 ≤ w.re) (j : ℕ) :
    (1 + (j : ℝ)) * (1 + j + 1) ≤ 128 * ‖w + (j : ℂ)‖ ^ 2 := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hu : 0 ≤ 1 + (j : ℝ) := by linarith
  have hu2 : (1 + (j : ℝ)) ^ 2 ≤ (8 * (w.re + (j : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hu (by linarith) 2
  rw [gammaEuler_norm_sq]
  nlinarith only [hu2, mul_nonneg hu hj, sq_nonneg w.im]

theorem gamma_norm_le_of_euler_products {z w : ℂ} {C : ℝ}
    (hre : w.re = z.re)
    (hz : ∀ j : ℕ, z + (j : ℂ) ≠ 0) (hw : ∀ j : ℕ, w + (j : ℂ) ≠ 0)
    (hp : ∀ N : ℕ, (∏ j ∈ Finset.range N, ‖z + (j : ℂ)‖) ≤
      C * ∏ j ∈ Finset.range N, ‖w + (j : ℂ)‖) :
    ‖Complex.Gamma w‖ ≤ C * ‖Complex.Gamma z‖ := by
  apply le_of_tendsto_of_tendsto (Complex.GammaSeq_tendsto_Gamma w).norm
    ((Complex.GammaSeq_tendsto_Gamma z).norm.const_mul C)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he (s : ℂ) : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hn' s
  have hpow : ‖(n : ℂ) ^ w‖ = ‖(n : ℂ) ^ z‖ := by rw [he, he, hre]
  have pos (s : ℂ) (hs : ∀ j : ℕ, s + (j : ℂ) ≠ 0) :
      0 < ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖ :=
    Finset.prod_pos fun j _ => norm_pos_iff.mpr (hs j)
  change ‖(n : ℂ) ^ w * (n.factorial : ℂ) /
      (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)))‖ ≤
    C * ‖(n : ℂ) ^ z * (n.factorial : ℂ) /
      (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ)))‖
  simp only [norm_div, norm_mul, norm_prod, hpow]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (pos w hw) (pos z hz)).2
  calc
    _ ≤ (‖(n : ℂ) ^ z‖ * ‖(n.factorial : ℂ)‖) *
          (C * ∏ j ∈ Finset.range (n + 1), ‖w + (j : ℂ)‖) :=
      mul_le_mul_of_nonneg_left (hp (n + 1)) (by positivity)
    _ = _ := by ring

#check Real.geom_mean_le_arith_mean2_weighted
#check Real.inner_le_Lp_mul_Lq_of_nonneg
#check Real.mul_rpow
#check Real.rpow_add
#check Real.rpow_mul
#check Real.log_le_sub_one_of_pos
#check Real.log_rpow
#check Complex.GammaSeq_tendsto_Gamma
#check Complex.Gamma_mul_Gamma_one_sub
#check Real.continuous_rpow_const
```
