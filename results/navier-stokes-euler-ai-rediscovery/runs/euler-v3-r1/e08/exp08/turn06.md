```lean
namespace SwirlWinding

noncomputable def horizontalDensity (h r : ℝ) : ℝ :=
  6 * h / (r * Real.sqrt (r ^ 2 + h ^ 2) ^ 5)

theorem weighted_initial_winding_rate {r : ℝ → ℝ} {q dr g z : ℝ}
    (hr : HasDerivAt r dr q) (hp : 0 < r q) :
    (3 * r q ^ 2 * z / Real.sqrt (r q ^ 2 + z ^ 2) ^ 5) *
      deriv (fun s => g / r s ^ 2) q = -g * horizontalDensity z (r q) * dr := by
  have hd : HasDerivAt (fun s => g / r s ^ 2)
      (-(g * (2 * r q * dr)) / (r q ^ 2) ^ 2) q := by
    simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub]
      using (hasDerivAt_const q g).div (hr.pow 2) (pow_ne_zero 2 hp.ne')
  have hs : 0 < Real.sqrt (r q ^ 2 + z ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [hd.deriv]
  unfold horizontalDensity
  field_simp [hp.ne', hs.ne'] <;> ring

theorem density_height_rate {r z : ℝ} (hr : 0 < r) :
    HasDerivAt (fun h => horizontalDensity h r)
      (6 * (r ^ 2 - 4 * z ^ 2) / (r * Real.sqrt (r ^ 2 + z ^ 2) ^ 7)) z := by
  let s := Real.sqrt (r ^ 2 + z ^ 2)
  have hp : 0 < r ^ 2 + z ^ 2 := by positivity
  have hs : 0 < s := Real.sqrt_pos.2 hp
  have hs₂ : s ^ 2 = r ^ 2 + z ^ 2 := Real.sq_sqrt hp.le
  have hd : HasDerivAt (fun h : ℝ => r ^ 2 + h ^ 2) (2 * z) z := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, mul_one, zero_add]
      using (hasDerivAt_const z (r ^ 2)).add ((hasDerivAt_id z).pow 2)
  have de : HasDerivAt (fun h : ℝ => Real.sqrt (r ^ 2 + h ^ 2)) (2 * z / (2 * s)) z :=
    hd.sqrt hp.ne'
  have hn : HasDerivAt (fun h : ℝ => 6 * h) 6 z := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id z).const_mul (6 : ℝ)
  have he : HasDerivAt (fun h : ℝ => r * Real.sqrt (r ^ 2 + h ^ 2) ^ 5)
      (r * (5 * s ^ 4 * (2 * z / (2 * s)))) z := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub] using (de.pow 5).const_mul r
  have hquot : HasDerivAt (fun h => horizontalDensity h r)
      ((6 * (r * s ^ 5) - 6 * z * (r * (5 * s ^ 4 * (2 * z / (2 * s))))) /
        (r * s ^ 5) ^ 2) z :=
    hn.div he (show r * s ^ 5 ≠ 0 by positivity)
  change HasDerivAt _ (6 * (r ^ 2 - 4 * z ^ 2) / (r * s ^ 7)) z
  rw [show r ^ 2 - 4 * z ^ 2 = s ^ 2 - 5 * z ^ 2 by linarith only [hs₂]]
  convert hquot using 1 <;> field_simp [hr.ne', hs.ne'] <;> ring

private theorem density_cont {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) :
    ContinuousOn (horizontalDensity h) (uIcc a b) := by
  rw [uIcc_of_le hab]
  intro r hr
  have hr' : 0 < r := ha.trans_le hr.1
  unfold horizontalDensity
  fun_prop (disch := positivity)

private theorem density_lower {r h R M c : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hR : r ≤ R) (hM : 0 ≤ M)
    (hs : r ^ 2 + h ^ 2 ≤ M ^ 2) (hc : 0 ≤ c)
    (hb : c * (R * M ^ 5) ≤ 6 * h) : c ≤ horizontalDensity h r := by
  have hs' : Real.sqrt (r ^ 2 + h ^ 2) ≤ M :=
    (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq hM)
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs' 5
  have hd := mul_le_mul hR hp (by positivity) (hr.le.trans hR)
  unfold horizontalDensity
  exact (le_div_iff₀ (by positivity)).2 ((mul_le_mul_of_nonneg_left hd hc).trans hb)

theorem overhang_strain_test :
    (1 / 128 : ℝ) ≤
      (∫ r in (1 : ℝ)..(3 / 2), horizontalDensity 2 r) -
        (∫ r in (1 : ℝ)..2, horizontalDensity 4 r) ∧
    -(∫ r in (3 / 2 : ℝ)..2, horizontalDensity 2 r) ≤ -(1 / 128 : ℝ) := by
  have lo (r : ℝ) (hr : r ∈ Icc 1 (3 / 2 : ℝ)) :
      (1 / 16 : ℝ) ≤ horizontalDensity 2 r := by
    apply density_lower (R := 3 / 2) (M := 5 / 2)
      (by linarith only [hr.1]) (by norm_num) hr.2 (by norm_num) _ (by norm_num) (by norm_num)
    nlinarith only [mul_self_le_mul_self (show 0 ≤ r by linarith only [hr.1]) hr.2]
  have hi (r : ℝ) (hr : r ∈ Icc 1 (2 : ℝ)) :
      horizontalDensity 4 r ≤ 3 / 128 := by
    have hr' : 0 < r := by linarith only [hr.1]
    have hs : (4 : ℝ) ≤ Real.sqrt (r ^ 2 + (4 : ℝ) ^ 2) := calc
      _ = Real.sqrt ((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg r])
    have hd := mul_le_mul hr.1 (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hs 5)
      (by norm_num) hr'.le
    unfold horizontalDensity
    apply (div_le_iff₀ (by positivity)).2
    calc
      (6 : ℝ) * 4 = (3 / 128) * (1 * 4 ^ 5) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by norm_num)
  have mid (r : ℝ) (hr : r ∈ Icc (3 / 2 : ℝ) 2) :
      (1 / 64 : ℝ) ≤ horizontalDensity 2 r := by
    apply density_lower (R := 2) (M := 3)
      (by linarith only [hr.1]) (by norm_num) hr.2 (by norm_num) _ (by norm_num) (by norm_num)
    nlinarith only [mul_self_le_mul_self (show 0 ≤ r by linarith only [hr.1]) hr.2]
  have h₁ : (∫ _r in (1 : ℝ)..(3 / 2), (1 / 16 : ℝ)) ≤
      ∫ r in (1 : ℝ)..(3 / 2), horizontalDensity 2 r :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (density_cont (by norm_num) (by norm_num) (by norm_num)).intervalIntegrable lo
  have h₂ : (∫ r in (1 : ℝ)..2, horizontalDensity 4 r) ≤
      ∫ _r in (1 : ℝ)..2, (3 / 128 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (density_cont (by norm_num) (by norm_num) (by norm_num)).intervalIntegrable
      intervalIntegrable_const hi
  have h₃ : (∫ _r in (3 / 2 : ℝ)..2, (1 / 64 : ℝ)) ≤
      ∫ r in (3 / 2 : ℝ)..2, horizontalDensity 2 r :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (density_cont (by norm_num) (by norm_num) (by norm_num)).intervalIntegrable mid
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂ h₃
  constructor <;> linarith only [h₁, h₂, h₃]

end SwirlWinding
```
