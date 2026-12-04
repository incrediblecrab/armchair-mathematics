```lean
private theorem core_frequent_small_increment (R : ℕ → ℝ) (C : ℝ)
    (hlin : ∀ j : ℕ, R j ≤ C * ((j : ℝ) + 1)) (N : ℕ) :
    ∃ j ≥ N, R (j + 1) ≤ R j + (C + 1) := by
  by_contra! h
  have grow (k : ℕ) : R N + (C + 1) * (k : ℝ) ≤ R (N + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := h (N + k) (by omega)
      simp only [Nat.cast_succ, Nat.add_succ]
      nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (C * ((N : ℝ) + 1) - R N)
  have hl := grow k
  have hu := hlin (N + k)
  rw [Nat.cast_add] at hu
  nlinarith

private theorem core_frequent_cutoff_loss
    (r R D F : ℕ → ℝ) (A C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ j, 0 < r j) (hR : ∀ j, 0 ≤ R j)
    (hhalf : ∀ j, r (j + 1) = r j / 2)
    (hlin : ∀ j : ℕ, R j ≤ C * ((j : ℝ) + 1))
    (hlarge : ∀ B : ℝ, ∃ M : ℕ, ∀ j ≥ M, B ≤ R j)
    (hD : ∀ j, D j ≤ A * r j * R j)
    (hbalance : ∀ j, r (j + 1) * R (j + 1) ^ 2 - r j * R j ^ 2 = F j - D j)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ j ≥ N, (1 / 2 - ε) * (r j * R j ^ 2) ≤ -F j := by
  let L : ℝ := C + 1
  have hL₀ : 0 ≤ L := by dsimp [L]; linarith
  obtain ⟨M, hM⟩ := hlarge (max L ((A + 3 * L / 2) / ε))
  obtain ⟨j, hj, hj'⟩ := core_frequent_small_increment R C hlin (max N M)
  have hstep : R (j + 1) ≤ R j + L := hj'
  have hbig := hM j ((le_max_right N M).trans hj)
  have hL : L ≤ R j := (le_max_left _ _).trans hbig
  have he := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hbig)
  have hsq : R (j + 1) ^ 2 ≤ R j ^ 2 + 3 * L * R j := by
    have hprod := mul_nonneg (sub_nonneg.mpr hstep)
      (add_nonneg (add_nonneg (hR j) hL₀) (hR (j + 1)))
    nlinarith [mul_nonneg hL₀ (sub_nonneg.mpr hL)]
  have hscalar : (1 / 2 - ε) * R j ^ 2 ≤
      R j ^ 2 - R (j + 1) ^ 2 / 2 - A * R j := by
    nlinarith [mul_le_mul_of_nonneg_right he (hR j)]
  have hscaled := mul_le_mul_of_nonneg_left hscalar (hr j).le
  have hb := hbalance j
  rw [hhalf j] at hb
  refine ⟨j, (le_max_left N M).trans hj, ?_⟩
  nlinarith [hD j]
```
