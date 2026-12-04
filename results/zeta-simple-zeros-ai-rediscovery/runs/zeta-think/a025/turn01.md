```lean
namespace MellinTruncation

noncomputable section

def pairSize (p : ℕ × ℕ) : ℝ := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)

def rightTail (T : ℝ) (w : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  if T ^ (1001 / 1000 : ℝ) ≤ pairSize p then w p else 0

private theorem power_tail {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x)
    (hcut : T ^ (1001 / 1000 : ℝ) ≤ x) :
    (T / x) ^ (4000 : ℕ) ≤ 1 / (T * x ^ 2) := by
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hpow : T ^ (4001 : ℕ) ≤ x ^ (3998 : ℕ) := by
    calc
      T ^ (4001 : ℕ) = T ^ ((4001 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ T ^ ((1001 / 1000 : ℝ) * ((3998 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      _ = (T ^ (1001 / 1000 : ℝ)) ^ (3998 : ℕ) := by
        rw [Real.rpow_mul ht.le, Real.rpow_natCast]
      _ ≤ x ^ (3998 : ℕ) := pow_le_pow_left₀ (Real.rpow_nonneg ht.le _) hcut _
  rw [div_pow, div_le_div_iff₀ (pow_pos hx _) (mul_pos ht (sq_pos_of_pos hx)), one_mul]
  calc
    T ^ 4000 * (T * x ^ 2) = T ^ 4001 * x ^ 2 := by rw [← mul_assoc, ← pow_succ]
    _ ≤ x ^ 3998 * x ^ 2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ = x ^ 4000 := (pow_add x 3998 2).symm

private def invSquare (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

private theorem invSquare_nonneg (n : ℕ) : 0 ≤ invSquare n := by
  unfold invSquare
  positivity

private theorem invSquare_range (N : ℕ) :
    (∑ j ∈ Finset.range N, invSquare j) ≤ 2 - 2 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    let x : ℝ := (n : ℝ) + 1
    have hx : 1 ≤ x := by
      dsimp [x]
      linarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg _]
    have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hx₁ : 0 < x + 1 := by linarith
    have hstep : invSquare n ≤ 2 / x - 2 / (x + 1) := by
      change 1 / x ^ 2 ≤ _
      calc
        1 / x ^ 2 ≤ 2 / (x * (x + 1)) := by
          apply (div_le_div_iff₀ (sq_pos_of_pos hx₀) (mul_pos hx₀ hx₁)).mpr
          nlinarith only [mul_nonneg hx₀.le (sub_nonneg.mpr hx)]
        _ = 2 / x - 2 / (x + 1) := by field_simp [hx₀.ne', hx₁.ne'] <;> ring
    change (∑ j ∈ Finset.range n, invSquare j) ≤ 2 - 2 / x at ih
    change (∑ j ∈ Finset.range n, invSquare j) + invSquare n ≤ 2 - 2 / (x + 1)
    linarith only [ih, hstep]

private theorem invSquare_sum (s : Finset ℕ) : (∑ j ∈ s, invSquare j) ≤ 2 := by
  have hsub : s ⊆ Finset.range (s.sup id + 1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  calc
    _ ≤ ∑ j ∈ Finset.range (s.sup id + 1), invSquare j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => invSquare_nonneg j)
    _ ≤ _ := (invSquare_range _).trans (sub_le_self _ (by positivity))

private theorem invSquare_pair_sum (s : Finset (ℕ × ℕ)) :
    (∑ p ∈ s, invSquare p.1 * invSquare p.2) ≤ 4 := by
  classical
  let U := s.image Prod.fst
  let V := s.image Prod.snd
  have hsub : s ⊆ U ×ˢ V := by
    intro p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩
  calc
    _ ≤ ∑ p ∈ U ×ˢ V, invSquare p.1 * invSquare p.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => mul_nonneg (invSquare_nonneg _) (invSquare_nonneg _))
    _ = (∑ i ∈ U, invSquare i) * (∑ j ∈ V, invSquare j) := by
      rw [Finset.sum_product, Finset.sum_mul] <;> simp only [Finset.mul_sum]
    _ ≤ 2 * 2 := mul_le_mul (invSquare_sum U) (invSquare_sum V)
      (Finset.sum_nonneg fun j _ => invSquare_nonneg j) (by norm_num)
    _ = 4 := by norm_num

theorem right_line_tail {T C : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C)
    (w : ℕ × ℕ → ℂ)
    (hw : ∀ p, T ^ (1001 / 1000 : ℝ) ≤ pairSize p →
      ‖w p‖ ≤ C * (T / pairSize p) ^ (4000 : ℕ)) :
    Summable (fun p => ‖rightTail T w p‖) ∧
      (∑' p, ‖rightTail T w p‖) ≤ 4 * C / T := by
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hc : 0 ≤ C / T := div_nonneg hC ht.le
  have hp (p : ℕ × ℕ) :
      ‖rightTail T w p‖ ≤ (C / T) * (invSquare p.1 * invSquare p.2) := by
    by_cases h : T ^ (1001 / 1000 : ℝ) ≤ pairSize p
    · rw [rightTail, if_pos h]
      have hx : 0 < pairSize p := by unfold pairSize; positivity
      calc
        _ ≤ C * (T / pairSize p) ^ (4000 : ℕ) := hw p h
        _ ≤ C * (1 / (T * pairSize p ^ 2)) :=
          mul_le_mul_of_nonneg_left (power_tail hT hx h) hC
        _ = _ := by
          simp only [pairSize, invSquare, mul_pow, div_eq_mul_inv, mul_inv_rev, one_mul] <;> ring
    · rw [rightTail, if_neg h, norm_zero]
      exact mul_nonneg hc (mul_nonneg (invSquare_nonneg _) (invSquare_nonneg _))
  have hsum (s : Finset (ℕ × ℕ)) : (∑ p ∈ s, ‖rightTail T w p‖) ≤ 4 * C / T := by
    calc
      _ ≤ ∑ p ∈ s, (C / T) * (invSquare p.1 * invSquare p.2) :=
        Finset.sum_le_sum fun p _ => hp p
      _ = (C / T) * (∑ p ∈ s, invSquare p.1 * invSquare p.2) := by rw [Finset.mul_sum]
      _ ≤ (C / T) * 4 := mul_le_mul_of_nonneg_left (invSquare_pair_sum s) hc
      _ = _ := by ring
  have hs : Summable (fun p => ‖rightTail T w p‖) :=
    summable_of_sum_le (fun p => norm_nonneg _) hsum
  exact ⟨hs, le_of_tendsto hs.hasSum (Filter.Eventually.of_forall hsum)⟩

end
end MellinTruncation
```
