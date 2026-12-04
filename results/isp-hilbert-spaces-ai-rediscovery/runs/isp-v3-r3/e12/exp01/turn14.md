```lean
theorem diagonal_finite_row_budget (s : Finset ℕ) (d : ℕ → ℂ) (K : ℝ)
    (hK : 0 ≤ K) :
    (∀ α : ℕ → ℝ, (∀ i ∈ s, 0 ≤ α i) → (∑ i ∈ s, α i) = 1 →
      ∑ i ∈ s, ‖d i‖ * Real.sqrt (α i) ≤ K) ↔
      ∑ i ∈ s, ‖d i‖ ^ 2 ≤ K ^ 2 := by
  let V := ∑ i ∈ s, ‖d i‖ ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro h
    change V ≤ K ^ 2
    by_cases hz : V = 0
    · rw [hz]; exact sq_nonneg _
    have hv : 0 < V := lt_of_le_of_ne hV (Ne.symm hz)
    let α (i : ℕ) := ‖d i‖ ^ 2 / V
    have mass : (∑ i ∈ s, α i) = 1 := by
      dsimp [α]
      rw [← Finset.sum_div]
      exact div_self hz
    have hh := h α (fun i _ => div_nonneg (sq_nonneg _) hV) mass
    have he (i : ℕ) : ‖d i‖ * Real.sqrt (α i) = ‖d i‖ ^ 2 / Real.sqrt V := by
      rw [show α i = ‖d i‖ ^ 2 / V from rfl, Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _)]
      ring
    simp only [he, ← Finset.sum_div] at hh
    change V / Real.sqrt V ≤ K at hh
    have hp := Real.sqrt_pos.mpr hv
    have hs := Real.sq_sqrt hV
    have hmul := (div_le_iff₀ hp).mp hh
    have hroot : Real.sqrt V ≤ K := by
      by_contra! hlt
      nlinarith [mul_pos (sub_pos.mpr hlt) hp]
    exact hs ▸ pow_le_pow_left₀ hp.le hroot 2
  · intro h α hα hm
    change V ≤ K ^ 2 at h
    let W := ∑ i ∈ s, ‖d i‖ * Real.sqrt (α i)
    have hW : 0 ≤ W := Finset.sum_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    have hsq : 0 ≤ ∑ i ∈ s, (‖d i‖ - W * Real.sqrt (α i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hid (i : ℕ) (hi : i ∈ s) :
        (‖d i‖ - W * Real.sqrt (α i)) ^ 2 =
        ‖d i‖ ^ 2 - (2 * W) * (‖d i‖ * Real.sqrt (α i)) + W ^ 2 * α i := by
      rw [← Real.sq_sqrt (hα i hi)]
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
      ring
    rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hm, mul_one] at hsq
    change 0 ≤ V - 2 * W * W + W ^ 2 at hsq
    change W ≤ K
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hK (by nlinarith)

-- At scale k take (k+1)^(2k) copies of the eigenvalue a_k = 1/(k+1).
-- Even an arbitrarily high fixed order of vanishing cannot control this block.
theorem repeated_scale_amplification (m k : ℕ) (hk : m + 1 ≤ k) :
    (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ k * (((k : ℝ) + 1)⁻¹) ^ m := by
  let x : ℝ := (k : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; positivity
  have hp : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
  change x ≤ x ^ k * x⁻¹ ^ m
  have he : k = (k - m - 1 + 1) + m := by omega
  conv_rhs => lhs; rw [he, pow_add]
  rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp), mul_one, pow_succ]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (one_le_pow₀ hx (n := k - m - 1)) (zero_le_one.trans hx)
```
