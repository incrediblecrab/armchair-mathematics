```lean
theorem chebyshev_seed_screen_growth
    (c : ℂ) (p : ℕ → ℂ) (h0 : p 0 = 1) (h1 : p 1 = c)
    (hr : ∀ j, p (j + 2) = c * p (j + 1) - p j) (N : ℕ) :
    (N : ℝ) ≤ 2 * ∑ j ∈ Finset.range (N + 2), ‖p j‖ ^ 2 := by
  have hdet (j : ℕ) : p (j + 1) ^ 2 - p j * p (j + 2) = 1 := by
    induction j with
    | zero =>
      rw [hr 0]
      norm_num [h0, h1] <;> ring
    | succ j ih =>
      calc
        _ = p (j + 1) ^ 2 - p j * p (j + 2) := by
          rw [hr (j + 1), hr j]
          ring
        _ = 1 := ih
  have hlocal (j : ℕ) :
      2 ≤ ‖p j‖ ^ 2 + 2 * ‖p (j + 1)‖ ^ 2 + ‖p (j + 2)‖ ^ 2 := by
    have h := norm_sub_le (p (j + 1) ^ 2) (p j * p (j + 2))
    rw [hdet j, norm_one, norm_pow, norm_mul] at h
    nlinarith [sq_nonneg (‖p j‖ - ‖p (j + 2)‖)]
  have hsum (n : ℕ) :
      2 * (n : ℝ) + ‖p n‖ ^ 2 + 3 * ‖p (n + 1)‖ ^ 2 ≤
        4 * ∑ j ∈ Finset.range (n + 2), ‖p j‖ ^ 2 := by
    induction n with
    | zero =>
      norm_num [Finset.sum_range_succ, h0, h1] <;> nlinarith [sq_nonneg ‖c‖]
    | succ n ih =>
      rw [show n.succ + 2 = (n + 2) + 1 by omega, Finset.sum_range_succ]
      push_cast
      linarith [hlocal n]
  linarith [hsum N, sq_nonneg ‖p N‖, sq_nonneg ‖p (N + 1)‖]
```
