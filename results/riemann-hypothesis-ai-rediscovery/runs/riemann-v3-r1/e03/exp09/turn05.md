```lean
noncomputable def weilSeedSpline (u : ℝ) : ℝ :=
  ((max 0 (2 - 20 * |u|)) ^ 3 - 4 * (max 0 (1 - 20 * |u|)) ^ 3) / 120

noncomputable def weilSeedTest (u : ℝ) : ℝ :=
  3 * weilSeedSpline u / 4 -
    (weilSeedSpline (u - Real.log 2) + weilSeedSpline (u + Real.log 2)) /
      (2 * Real.sqrt 2)

theorem weilSeedSpline_zero : weilSeedSpline 0 = 1 / 30 := by
  norm_num [weilSeedSpline]

theorem weilSeedSpline_vanish {u : ℝ} (hu : 1 / 10 ≤ |u|) :
    weilSeedSpline u = 0 := by
  simp [weilSeedSpline,
    max_eq_left (show 2 - 20 * |u| ≤ 0 by linarith),
    max_eq_left (show 1 - 20 * |u| ≤ 0 by linarith)]

theorem weilSeedTest_even (u : ℝ) : weilSeedTest (-u) = weilSeedTest u := by
  have he (x : ℝ) : weilSeedSpline (-x) = weilSeedSpline x := by simp [weilSeedSpline]
  simp only [weilSeedTest, show -u - Real.log 2 = -(u + Real.log 2) by ring,
    show -u + Real.log 2 = -(u - Real.log 2) by ring, he]
  ring

theorem weilSeed_prime_pair (n : ℕ) (hn : 2 ≤ n) (weight : ℝ) :
    -(weight / Real.sqrt (n : ℝ)) *
      (weilSeedTest (Real.log (n : ℝ)) + weilSeedTest (-Real.log (n : ℝ))) =
      if n = 2 then weight / 60 else 0 := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have h32 : (1 / 3 : ℝ) ≤ Real.log 3 - Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    linarith
  have hz (x : ℝ) (hx : 1 / 10 ≤ x) : weilSeedSpline x = 0 :=
    weilSeedSpline_vanish (hx.trans (le_abs_self x))
  rw [weilSeedTest_even]
  by_cases hn2 : n = 2
  · subst n
    simp only [Nat.cast_ofNat, weilSeedTest, hz (Real.log 2) (by linarith),
      sub_self, weilSeedSpline_zero, hz (Real.log 2 + Real.log 2) (by linarith)]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))] <;>
      ring_nf <;> norm_num <;> ring
  · have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    have hln := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3n
    simp [hn2, weilSeedTest, hz (Real.log (n : ℝ)) (by linarith),
      hz (Real.log (n : ℝ) - Real.log 2) (by linarith),
      hz (Real.log (n : ℝ) + Real.log 2) (by linarith)]

theorem weilSeed_prime_sum (weight : ℕ → ℝ) :
    (∑' j : ℕ, -(weight (j + 2) / Real.sqrt ((j + 2 : ℕ) : ℝ)) *
      (weilSeedTest (Real.log ((j + 2 : ℕ) : ℝ)) +
        weilSeedTest (-Real.log ((j + 2 : ℕ) : ℝ)))) = weight 2 / 60 := by
  calc
    _ = ∑' j : ℕ, if j = 0 then weight 2 / 60 else 0 := by
      apply tsum_congr
      intro j
      rw [weilSeed_prime_pair (j + 2) (by omega)]
      cases j <;> simp
    _ = _ := by simp

theorem weilSeed_vonMangoldt_two : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
  first
  | exact ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  | exact Nat.prime_two.vonMangoldt_eq_log
  | solve | simp [ArithmeticFunction.vonMangoldt, Nat.prime_two.isPrimePow]
  | exact?

theorem weil_residue_pole_cancel (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a / b + b / a) - b⁻¹ * (a + a⁻¹) - a⁻¹ * (b + b⁻¹) +
      2 * a⁻¹ * b⁻¹ = 0 := by
  field_simp [ha, hb] <;> ring
```
