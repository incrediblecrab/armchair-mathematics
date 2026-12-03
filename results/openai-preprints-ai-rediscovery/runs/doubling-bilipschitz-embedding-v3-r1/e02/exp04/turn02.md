```lean
theorem inverse_snow_power_majorant {t q : ℝ} (ht : 0 ≤ t)
    (hq : 1 ≤ q) (hq' : q ≤ 2) :
    t ^ q ≤ t * ((q - 1) * t + (2 - q)) := by
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    simp [Real.zero_rpow (show q ≠ 0 by linarith)]
  have H := Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.mpr hq) (sub_nonneg.mpr hq') h.le (show (0 : ℝ) ≤ 1 by norm_num)
    (show (q - 1) + (2 - q) = 1 by ring)
  simp only [Real.one_rpow, mul_one] at H
  calc
    t ^ q = t ^ (1 + (q - 1)) := by rw [show 1 + (q - 1) = q by ring]
    _ = t * t ^ (q - 1) := by rw [Real.rpow_add h, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left H h.le

theorem inverse_snow_scalar_bound {q t : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t) * t ^ q + t * (1 - t) ^ q - t * (1 - t) ≤ (2 - q) / 4 := by
  have H := mul_le_mul_of_nonneg_left (inverse_snow_power_majorant ht hq hq')
    (sub_nonneg.mpr ht')
  have J := mul_le_mul_of_nonneg_left
    (inverse_snow_power_majorant (sub_nonneg.mpr ht') hq hq') ht
  nlinarith only [H, J, mul_nonneg (sub_nonneg.mpr hq') (sq_nonneg (t - 1/2))]

theorem inverse_snow_vertex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E) {p t : ℝ}
    (hp : 1 < p) (hp' : p ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : ‖v‖ ≤ ‖w‖ * t ^ (1 / p))
    (hy : ‖v - w‖ ≤ ‖w‖ * (1 - t) ^ (1 / p)) :
    ‖v - t • w‖ ≤ ‖w‖ * Real.sqrt ((p - 1) / (2 * p)) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ 2 / p := (le_div_iff₀ hp0).mpr (by linarith)
  have hq' : 2 / p ≤ 2 := (div_le_iff₀ hp0).mpr (by linarith)
  have hh := inverse_snow_scalar_bound hq hq' ht ht'
  rw [show (2 - 2 / p) / 4 = (p - 1) / (2 * p) by field_simp; ring] at hh
  have pw (s : ℝ) (hs : 0 ≤ s) : (s ^ (1 / p)) ^ (2 : ℕ) = s ^ (2 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
    congr 1
    push_cast
    ring
  have A := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have B := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [mul_pow, pw t ht] at A
  rw [mul_pow, pw (1 - t) (sub_nonneg.mpr ht')] at B
  have ident : ‖v - t • w‖ ^ 2 =
      (1 - t) * ‖v‖ ^ 2 + t * ‖v - w‖ ^ 2 - t * (1 - t) * ‖w‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hp.le) (by positivity))]
  nlinarith only [ident, mul_le_mul_of_nonneg_left hh (sq_nonneg ‖w‖),
    mul_le_mul_of_nonneg_left A (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left B ht]

#check Convex.norm_le
#check norm_sub_rev
#check smul_sub
#check sub_smul
#check Nat.find_min'
#check Real.rpow_le_rpow
#check Real.mul_rpow
#check Real.div_rpow
#check Finset.single_le_sum
```
