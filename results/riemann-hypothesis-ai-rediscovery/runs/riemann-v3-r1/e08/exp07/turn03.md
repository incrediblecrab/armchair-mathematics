```lean
theorem reciprocal_even_product_decay {K p : ℝ} (hK : 0 < K) (hp : 0 ≤ p)
    (q : ℕ → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hstep : ∀ j : ℕ, q j ≤ 1 - p / (K + j)) (N : ℕ) :
    (∏ j ∈ Finset.range N, q j) ≤
      Real.exp (p * (Real.log K - Real.log (K + N))) := by
  induction N with
  | zero => simp
  | succ n ih =>
    let X := K + (n : ℝ)
    have hX : 0 < X := add_pos_of_pos_of_nonneg hK (Nat.cast_nonneg _)
    have hX1 : 0 < X + 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hX1 hX)
    rw [Real.log_div hX1.ne' hX.ne',
      show (X + 1) / X - 1 = 1 / X by field_simp [hX.ne'] <;> ring] at hlog
    have hnext : q n ≤ Real.exp (p * (Real.log X - Real.log (X + 1))) := calc
      q n ≤ 1 - p / X := hstep n
      _ ≤ Real.exp (-(p / X)) := by linarith only [Real.add_one_le_exp (-(p / X))]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          -(p / X) = -(p * (1 / X)) := by ring
          _ ≤ -(p * (Real.log (X + 1) - Real.log X)) :=
            neg_le_neg (mul_le_mul_of_nonneg_left hlog hp)
          _ = _ := by ring
    have hx : K + ((n + 1 : ℕ) : ℝ) = X + 1 := by
      dsimp only [X]
      rw [Nat.cast_add_one, add_assoc]
    rw [Finset.prod_range_succ]
    refine (mul_le_mul ih hnext (hq n) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, hx]
    change Real.exp (p * (Real.log K - Real.log X) + p * (Real.log X - Real.log (X + 1))) = _
    congr 1 <;> ring

#check dslope
#find dslope _ _ _ = _
#find DifferentiableOn ℂ (dslope _ _) _
#find DifferentiableOn ℂ (dslope _ _) _ ↔ _
#find AnalyticAt ℂ (dslope _ _) _
#check Complex.norm_le_of_forall_mem_frontier_norm_le
```
