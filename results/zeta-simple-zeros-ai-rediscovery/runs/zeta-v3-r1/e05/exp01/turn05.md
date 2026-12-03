```lean
theorem gammaEuler_vertical_product {z w : ℂ} {Y D K : ℝ}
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
      field_simp [hu.ne', hu'.ne'] <;> ring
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
      simp [Complex.sq_norm, Complex.normSq_apply, hre] <;> ring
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

example (s : ℂ) (n : ℕ) : Complex.GammaSeq s n =
    (n : ℂ) ^ s * (n.factorial : ℂ) /
      ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) := by
  rfl

#check le_of_tendsto_of_tendsto
#check Filter.Tendsto.norm
#check Finset.prod_pos
#check norm_prod
```
