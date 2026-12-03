```lean
open Filter Topology MeasureTheory

noncomputable def dyadicCopies (W : ℕ → ℝ) (k : ℕ) : ℕ :=
  ⌈Real.log (W k) / Real.log 2⌉₊ + 3 * k

theorem dyadic_copies_width_and_attenuation
    (W : ℕ → ℝ) (hW : ∀ k, 1 ≤ W k)
    (hs : Summable fun k : ℕ => Real.log (W k) / (2 : ℝ) ^ k) :
    (Summable fun k : ℕ => (dyadicCopies W k : ℝ) / (2 : ℝ) ^ k) ∧
    ∀ k, W k * (1 / 2 : ℝ) ^ dyadicCopies W k ≤ (1 / 2 : ℝ) ^ (3 * k) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq (k : ℕ) : 0 ≤ Real.log (W k) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (hW k)) h2.le
  constructor
  · have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)
    have hkg : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have hsum := ((hs.mul_left (Real.log 2)⁻¹).add hg).add (hkg.mul_left 3)
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ hsum
    intro k
    have hh := (Nat.ceil_lt_add_one (hq k)).le
    have hb : (dyadicCopies W k : ℝ) ≤
        Real.log (W k) / Real.log 2 + 1 + 3 * (k : ℝ) := by
      unfold dyadicCopies
      push_cast
      linarith
    calc
      (dyadicCopies W k : ℝ) / (2 : ℝ) ^ k ≤
          (Real.log (W k) / Real.log 2 + 1 + 3 * (k : ℝ)) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hb (by positivity)
      _ = _ := by
        change _ = (Real.log 2)⁻¹ * (Real.log (W k) / (2 : ℝ) ^ k) +
          (1 / 2 : ℝ) ^ k + 3 * ((k : ℝ) * (1 / 2 : ℝ) ^ k)
        simp only [one_div, div_eq_mul_inv, one_mul, inv_pow]
        ring
  · intro k
    let d := ⌈Real.log (W k) / Real.log 2⌉₊
    have hd : W k ≤ (2 : ℝ) ^ d := by
      apply (Real.log_le_log_iff (lt_of_lt_of_le zero_lt_one (hW k)) (by positivity)).mp
      rw [Real.log_pow]
      exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
    have hcancel : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
    change W k * (1 / 2 : ℝ) ^ (d + 3 * k) ≤ _
    rw [pow_add, ← mul_assoc]
    have hle := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (1 / 2 : ℝ) ^ d)
    rw [hcancel] at hle
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (3 * k))

#check fourier_coe_apply
#check fourier_add'
#check fourier_apply_add
#check AddCircle.toCircle_apply_mk
#check AddCircle.toCircle_add
#check integral_add_left_eq_self
#check integral_add_right_eq_self
#check Complex.cos_apply
#check Complex.ofReal_cos
#check Real.cos_le_cos_of_nonneg_of_le_pi
#check Real.cos_pi_div_three
#check Real.cos_pi_sub
#check AddCircle.norm_coe_le
#check Nat.log2_self_le
#check Nat.lt_log2_self
#check Nat.lt_pow_succ_log_self
#check summable_of_isBigO_nat
#check Summable.of_norm_bounded_eventually
#check cauchySeq_of_le_telescope
#check cauchySeq_of_summable_dist
#check ContinuousMap.dist_apply_le_dist
#check ContinuousMap.norm_le
```
