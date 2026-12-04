```lean
open scoped BigOperators

/-- If a projection annihilates the first `N` Gram columns, the sum of the
remaining squared column norms controls how much projected mass can disappear. -/
theorem gram_energy_lower_bound_of_invisible_prefix
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S D P : H →L[ℂ] H) (v : ℕ → H) (N : ℕ) (t C : ℝ)
    (ht : 0 ≤ t)
    (hpair : ∀ a z : H, inner ℂ (S a) (D z) = inner ℂ a z)
    (hproj : ∀ z : H, inner ℂ (P z) z = inner ℂ (P z) (P z))
    (hS : ∀ a : H, ‖S a‖ ^ 2 = ‖a‖ ^ 2 + t * ∑' k, ‖inner ℂ a (v k)‖ ^ 2)
    (hsum : ∀ a : H, Summable (fun k => ‖inner ℂ a (v k)‖ ^ 2))
    (hhead : ∀ (z : H) (k : ℕ), k < N → inner ℂ (P z) (v k) = 0)
    (htail : Summable (fun k : ℕ => ‖v (k + N)‖ ^ 2))
    (hC : (∑' k : ℕ, ‖v (k + N)‖ ^ 2) ≤ C) (x : H) :
    ‖P x‖ ^ 2 ≤ (1 + t * C) * ‖D x‖ ^ 2 := by
  let f (k : ℕ) := ‖inner ℂ (P x) (v k)‖ ^ 2
  have hf : Summable f := hsum (P x)
  have hz : ∑ k ∈ Finset.range N, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [f, hhead x k (Finset.mem_range.mp hk)]
  have hsplit := hf.sum_add_tsum_nat_add N
  rw [hz, zero_add] at hsplit
  have hdom (k : ℕ) : f (k + N) ≤ ‖P x‖ ^ 2 * ‖v (k + N)‖ ^ 2 := by
    simpa only [f, mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_inner_le_norm (P x) (v (k + N))) 2
  have hmajor : Summable (fun k : ℕ => ‖P x‖ ^ 2 * ‖v (k + N)‖ ^ 2) :=
    htail.mul_left _
  have hb : (∑' k : ℕ, f (k + N)) ≤ ∑' k : ℕ, ‖P x‖ ^ 2 * ‖v (k + N)‖ ^ 2 :=
    Summable.tsum_le_tsum hdom ((summable_nat_add_iff N).2 hf) hmajor
  rw [hsplit, tsum_mul_left] at hb
  have hmass := hb.trans (mul_le_mul_of_nonneg_left hC (sq_nonneg ‖P x‖))
  have hform : ‖S (P x)‖ ^ 2 ≤ (1 + t * C) * ‖P x‖ ^ 2 := by
    rw [hS]
    change ‖P x‖ ^ 2 + t * (∑' k, f k) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hmass ht]
  have hcs : ‖P x‖ ^ 2 ≤ ‖S (P x)‖ * ‖D x‖ := by
    calc
      ‖P x‖ ^ 2 = ‖inner ℂ (P x) (P x)‖ := by simp [inner_self_eq_norm_sq_to_K]
      _ = ‖inner ℂ (S (P x)) (D x)‖ := by rw [hpair, hproj]
      _ ≤ _ := norm_inner_le_norm _ _
  have hsquare := pow_le_pow_left₀ (sq_nonneg ‖P x‖) hcs 2
  rw [mul_pow] at hsquare
  have hprod := hsquare.trans (mul_le_mul_of_nonneg_right hform (sq_nonneg ‖D x‖))
  have hC₀ : 0 ≤ C := (tsum_nonneg (fun k : ℕ => sq_nonneg ‖v (k + N)‖)).trans hC
  by_cases hx : P x = 0
  · rw [hx, norm_zero]
    positivity
  by_contra! hlt
  have hp := mul_lt_mul_of_pos_left hlt (pow_pos (norm_pos_iff.mpr hx) 2)
  nlinarith only [hprod, hp]
```
