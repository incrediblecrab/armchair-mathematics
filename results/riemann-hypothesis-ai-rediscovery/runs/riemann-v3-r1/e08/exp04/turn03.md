```lean
theorem tent_first_order_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℕ → E) {r q C : ℝ} (hr : 0 ≤ r) (hrq : r < q) (hC : 0 ≤ C)
    (h0 : v 0 = 0) (hstep : ∀ n, ‖v (n + 1) - r • v n‖ ≤ C * q ^ n) (n : ℕ) :
    ‖v n‖ ≤ C / (q - r) * q ^ n := by
  have hp := sub_pos.mpr hrq
  induction n with
  | zero =>
    simpa [h0] using div_nonneg hC hp.le
  | succ n ih =>
    calc
      ‖v (n + 1)‖ = ‖(v (n + 1) - r • v n) + r • v n‖ := by rw [sub_add_cancel]
      _ ≤ ‖v (n + 1) - r • v n‖ + ‖r • v n‖ := norm_add_le _ _
      _ ≤ C * q ^ n + r * (C / (q - r) * q ^ n) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
        exact add_le_add (hstep n) (mul_le_mul_of_nonneg_left ih hr)
      _ = C / (q - r) * q ^ (n + 1) := by
        rw [pow_succ]
        field_simp [hp.ne'] <;> ring

-- Apply in L²([1,2]) with v n represented by t ↦ A(2^n * t / 4).
-- Both initial terms vanish. The shell norm growth factor is q = 2^((3+ε)/2).
theorem tent_inverse_shell_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℕ → E) {q C : ℝ} (hq : 2 < q) (hC : 0 ≤ C)
    (h0 : v 0 = 0) (h1 : v 1 = 0)
    (hH : ∀ n, ‖v (n + 2) - (3 : ℝ) • v (n + 1) + (2 : ℝ) • v n‖ ≤ C * q ^ n)
    (n : ℕ) : ‖v n‖ ≤ C / (q - 2) / (q - 1) * q ^ n := by
  let d (j : ℕ) := v (j + 1) - v j
  have hd0 : d 0 = 0 := by simp [d, h0, h1]
  have hdstep (j : ℕ) : ‖d (j + 1) - (2 : ℝ) • d j‖ ≤ C * q ^ j := by
    have he : d (j + 1) - (2 : ℝ) • d j =
        v (j + 2) - (3 : ℝ) • v (j + 1) + (2 : ℝ) • v j := by
      dsimp only [d]
      rw [show (3 : ℝ) = 1 + 2 by norm_num, add_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact hH j
  have hd := tent_first_order_norm_bound d (by norm_num : (0 : ℝ) ≤ 2) hq hC hd0 hdstep
  apply tent_first_order_norm_bound v (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 1 < q)
    (div_nonneg hC (sub_nonneg.mpr hq.le)) h0 _ n
  intro j
  simpa only [one_smul, d] using hd j
```
