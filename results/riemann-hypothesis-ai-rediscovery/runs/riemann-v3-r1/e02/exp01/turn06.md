```lean
theorem li_one_sided_majorant (a c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hc0 : c 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) =
      ∑ k ∈ Finset.range (n + 1), c k * a (n - k))
    {q C M : ℝ} (hq : 1 ≤ q) (hC : 1 ≤ C) (hM : 0 ≤ M)
    (hcb : ∀ k, c k ≤ C * q ^ k) (hab : ∀ k, -a k ≤ M * q ^ k) (n : ℕ) :
    |a n| ≤ ((n : ℝ) + 1) * (C * (q + M)) * q ^ n := by
  have hq0 : 0 ≤ q := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hp := pow_nonneg hq0 n
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      -(c (k + 1) * a (n - (k + 1))) ≤ C * M * q ^ n := by
    have he : k + 1 + (n - (k + 1)) = n := by
      have := Finset.mem_range.mp hk
      omega
    calc
      _ = c (k + 1) * (-a (n - (k + 1))) := by ring
      _ ≤ c (k + 1) * (M * q ^ (n - (k + 1))) :=
        mul_le_mul_of_nonneg_left (hab _) (hc _)
      _ ≤ (C * q ^ (k + 1)) * (M * q ^ (n - (k + 1))) :=
        mul_le_mul_of_nonneg_right (hcb _) (by positivity)
      _ = _ := by rw [mul_mul_mul_comm, ← pow_add, he]
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hr := hrec n
  rw [Finset.sum_range_succ'] at hr
  simp only [hc0, one_mul, Nat.sub_zero] at hr
  have hn := mul_le_mul_of_nonneg_left (hcb (n + 1)) (show 0 ≤ (n : ℝ) + 1 by positivity)
  rw [pow_succ] at hn
  apply abs_le.mpr
  constructor
  · have hfac : M ≤ ((n : ℝ) + 1) * (C * (q + M)) := calc
      M ≤ q + M := by linarith
      _ ≤ C * (q + M) := le_mul_of_one_le_left (by positivity) hC
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith only [hab n, mul_le_mul_of_nonneg_right hfac hp]
  · calc
      a n ≤ ((n : ℝ) + 1) * (C * (q ^ n * q)) + (n : ℝ) * (C * M * q ^ n) := by
        linarith only [hr, hn, hsum]
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hC0 hM) hp]

#check summable_pow_mul_geometric_of_norm_lt_one
#check summable_pow_mul_geometric_of_lt_one
#check summable_nat_mul_geometric_of_norm_lt_one
#check summable_geometric_of_lt_one
#check Summable.of_nonneg_of_le
#check Summable.mul_left
#check Filter.Tendsto.isBoundedUnder_le
#check exists_between
```
