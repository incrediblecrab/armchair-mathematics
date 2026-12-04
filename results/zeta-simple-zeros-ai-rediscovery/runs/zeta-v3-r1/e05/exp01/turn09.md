```lean
private theorem gammaEuler_vertical_product {z w : ℂ} {Y D K : ℝ}
    (hY : 0 < Y) (hD : 0 ≤ D) (hre : z.re = w.re)
    (him : z.im ^ 2 - w.im ^ 2 ≤ D)
    (hden : ∀ j : ℕ, (Y + j) * (Y + j + 1) ≤ K * ‖w + (j : ℂ)‖ ^ 2)
    (N : ℕ) :
    (∏ j ∈ Finset.range N, ‖z + (j : ℂ)‖) ≤
      Real.exp (K * D / 2 * (1 / Y - 1 / (Y + N))) *
        ∏ j ∈ Finset.range N, ‖w + (j : ℂ)‖ := by
  have factor (j : ℕ) :
      ‖z + (j : ℂ)‖ ≤
        Real.exp (K * D / 2 * (1 / (Y + j) - 1 / (Y + j + 1))) *
          ‖w + (j : ℂ)‖ := by
    let u : ℝ := Y + j
    have hu : 0 < u := by dsimp [u]; positivity
    have hu' : 0 < u + 1 := by linarith
    have htel : 1 / u - 1 / (u + 1) = 1 / (u * (u + 1)) := by
      field_simp [hu.ne', hu'.ne']; ring
    have hone : 1 ≤ K * ‖w + (j : ℂ)‖ ^ 2 / (u * (u + 1)) :=
      (le_div_iff₀ (mul_pos hu hu')).2 (by simpa [u] using hden j)
    have hgain : D ≤ K * D * (1 / u - 1 / (u + 1)) * ‖w + (j : ℂ)‖ ^ 2 := by
      rw [htel]
      calc
        D = D * 1 := (mul_one _).symm
        _ ≤ D * (K * ‖w + (j : ℂ)‖ ^ 2 / (u * (u + 1))) :=
          mul_le_mul_of_nonneg_left hone hD
        _ = _ := by ring
    have hsq : ‖z + (j : ℂ)‖ ^ 2 =
        ‖w + (j : ℂ)‖ ^ 2 + (z.im ^ 2 - w.im ^ 2) := by
      simp [Complex.sq_norm, Complex.normSq_apply, hre]; ring
    let p : ℝ := K * D / 2 * (1 / u - 1 / (u + 1))
    change ‖z + (j : ℂ)‖ ≤ Real.exp p * ‖w + (j : ℂ)‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      ‖z + (j : ℂ)‖ ^ 2 ≤ ((p + p) + 1) * ‖w + (j : ℂ)‖ ^ 2 := by
        dsimp [p]
        nlinarith only [hsq, him, hgain]
      _ ≤ Real.exp (p + p) * ‖w + (j : ℂ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg _)
      _ = _ := by rw [Real.exp_add]; ring
  induction N with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc
      _ ≤ _ := mul_le_mul ih (factor j) (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      _ = _ := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        have hex : K * D / 2 * (1 / Y - 1 / (Y + j)) +
              K * D / 2 * (1 / (Y + j) - 1 / (Y + j + 1)) =
              K * D / 2 * (1 / Y - 1 / (Y + (j.succ : ℝ))) := by
          rw [Nat.cast_succ, ← add_assoc Y (j : ℝ) 1]
          ring
        rw [hex]

theorem gamma_vertical_comparison {z w : ℂ} {Y D K : ℝ}
    (hY : 0 < Y) (hD : 0 ≤ D) (hK : 0 ≤ K) (hre : z.re = w.re)
    (him : z.im ^ 2 - w.im ^ 2 ≤ D)
    (hz : ∀ j : ℕ, z + (j : ℂ) ≠ 0) (hw : ∀ j : ℕ, w + (j : ℂ) ≠ 0)
    (hden : ∀ j : ℕ, (Y + j) * (Y + j + 1) ≤ K * ‖w + (j : ℂ)‖ ^ 2) :
    ‖Complex.Gamma w‖ ≤ Real.exp (K * D / (2 * Y)) * ‖Complex.Gamma z‖ := by
  let C := Real.exp (K * D / (2 * Y))
  have hp (N : ℕ) : (∏ j ∈ Finset.range N, ‖z + (j : ℂ)‖) ≤
      C * ∏ j ∈ Finset.range N, ‖w + (j : ℂ)‖ := by
    apply (gammaEuler_vertical_product hY hD hre him hden N).trans
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ K * D / 2 * (1 / Y) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sub_le_self _ (by positivity)
      _ = K * D / (2 * Y) := by ring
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
```
