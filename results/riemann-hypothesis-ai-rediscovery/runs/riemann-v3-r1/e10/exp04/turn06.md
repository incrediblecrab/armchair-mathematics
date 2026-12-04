```lean
noncomputable def dnPulse (m k : ℕ) : ℝ :=
  if m ≤ k ∧ k < 2*m then 1 else 0

noncomputable def dnPulseKernel (V : ℕ → ℝ) (m n : ℕ) : ℝ :=
  if max m n < min (2*m) (2*n) then V (max m n) - V (min (2*m) (2*n)) else 0

theorem dnPulse_tail (V : ℕ → ℝ) (a R : ℕ) :
    (∑ k ∈ Finset.range R, if a ≤ k then V k - V (k+1) else 0) =
      V a - V (max a R) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : a ≤ R
    · simp only [if_pos h, max_eq_right h, max_eq_right (by omega : a ≤ R+1)]
      ring
    · simp [h, max_eq_left (by omega : R ≤ a), max_eq_left (by omega : R+1 ≤ a)]

theorem dnPulse_overlap (V : ℕ → ℝ) {m n R : ℕ} (hm : 2*m ≤ R) (hn : 2*n ≤ R) :
    (∑ k ∈ Finset.range R, (V k - V (k+1)) * dnPulse m k * dnPulse n k) =
      dnPulseKernel V m n := by
  let A := max m n
  let B := min (2*m) (2*n)
  have hB : B ≤ R := by dsimp [B]; omega
  by_cases h : A < B
  · have step (k : ℕ) :
        (V k - V (k+1)) * dnPulse m k * dnPulse n k =
          (if A ≤ k then V k - V (k+1) else 0) -
          (if B ≤ k then V k - V (k+1) else 0) := by
      dsimp only [dnPulse, A, B] at *
      split_ifs <;> simp only [mul_one, mul_zero, sub_zero, sub_self, zero_sub] <;> omega
    simp_rw [step]
    rw [Finset.sum_sub_distrib, dnPulse_tail, dnPulse_tail,
      max_eq_right (by omega : A ≤ R), max_eq_right hB]
    change V A - V R - (V B - V R) = (if A < B then V A - V B else 0)
    rw [if_pos h]
    ring
  · have step (k : ℕ) : (V k - V (k+1)) * dnPulse m k * dnPulse n k = 0 := by
      dsimp only [dnPulse, A, B] at *
      split_ifs <;> simp only [mul_one, mul_zero] <;> omega
    change _ = (if A < B then V A - V B else 0)
    simp [step, h]

theorem dnPulse_energy (V a b : ℕ → ℝ) (T : Finset ℕ) {R : ℕ}
    (hR : ∀ m ∈ T, 2*m ≤ R) :
    (∑ k ∈ Finset.range R, (V k - V (k+1)) *
        (∑ m ∈ T, a m * dnPulse m k) * (∑ n ∈ T, b n * dnPulse n k)) =
      ∑ m ∈ T, ∑ n ∈ T, (a m * b n) * dnPulseKernel V m n := by
  calc
    _ = ∑ k ∈ Finset.range R, ∑ m ∈ T, ∑ n ∈ T,
        (a m * b n) * ((V k - V (k+1)) * dnPulse m k * dnPulse n k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_assoc, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Finset.mul_sum, dnPulse_overlap V (hR m hm) (hR n hn)]

theorem dnPulse_diagonal_summable {α C : ℝ} (hα : 1/2 < α) (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ C) :
    Summable (fun n : ℕ => ‖a n‖^2 *
      dnPulseKernel (fun k : ℕ => (k : ℝ)^(-2*α)) n n) := by
  let V := fun k : ℕ => (k : ℝ)^(-2*α)
  have hv : Summable V := Real.summable_nat_rpow.mpr (by linarith)
  have hb (n : ℕ) : 0 ≤ dnPulseKernel V n n ∧ dnPulseKernel V n n ≤ V n := by
    simp only [dnPulseKernel, max_self, min_self]
    by_cases h : n < 2*n
    · rw [if_pos h]
      have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hle : (n : ℝ) ≤ ((2*n : ℕ) : ℝ) := by exact_mod_cast h.le
      exact ⟨sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hp hle (by linarith)),
        sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩
    · rw [if_neg h]
      exact ⟨le_rfl, Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (hb n).1) _
    (hv.mul_left (C^2))
  intro n
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ha n) 2) (hb n).2
    (hb n).1 (sq_nonneg C)
```
