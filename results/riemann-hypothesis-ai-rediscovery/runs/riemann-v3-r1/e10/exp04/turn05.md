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
      split_ifs <;> try omega <;> ring
    simp_rw [step]
    rw [Finset.sum_sub_distrib, dnPulse_tail, dnPulse_tail,
      max_eq_right (by omega : A ≤ R), max_eq_right hB]
    change V A - V R - (V B - V R) = (if A < B then V A - V B else 0)
    rw [if_pos h]
    ring
  · have step (k : ℕ) : (V k - V (k+1)) * dnPulse m k * dnPulse n k = 0 := by
      dsimp only [dnPulse, A, B] at *
      split_ifs <;> try omega <;> ring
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
      simp only [Finset.mul_sum, Finset.sum_mul]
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
```
