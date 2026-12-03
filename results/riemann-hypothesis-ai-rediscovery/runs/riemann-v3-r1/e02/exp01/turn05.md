```lean
private theorem li_pow_step (x : ℝ) (hx : 0 ≤ x) (B : ℕ) :
    (x + (B : ℝ)) * x ^ B ≤ x * (x + 1) ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    simp only [Nat.cast_succ, pow_succ]
    have h : (x + ((B : ℝ) + 1)) * x ≤ (x + (B : ℝ)) * (x + 1) := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) B]
    calc
      _ = ((x + ((B : ℝ) + 1)) * x) * x ^ B := by ring
      _ ≤ ((x + (B : ℝ)) * (x + 1)) * x ^ B :=
        mul_le_mul_of_nonneg_right h (pow_nonneg hx B)
      _ = ((x + (B : ℝ)) * x ^ B) * (x + 1) := by ring
      _ ≤ (x * (x + 1) ^ B) * (x + 1) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      _ = _ := by ring

theorem li_partial_mass_bound (a c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hc0 : c 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) =
      ∑ k ∈ Finset.range (n + 1), c k * a (n - k))
    (B n : ℕ) (hB : ∀ j < n, a j ≤ (B : ℝ)) :
    (∑ k ∈ Finset.range (n + 1), c k) ≤ ((n : ℝ) + 1) ^ B := by
  induction n with
  | zero => simp [hc0]
  | succ n ih =>
    let S := ∑ k ∈ Finset.range (n + 1), c k
    have hprev : S ≤ ((n : ℝ) + 1) ^ B := ih (fun j hj => hB j (by omega))
    have hstep : ((n : ℝ) + 1) * c (n + 1) ≤ S * (B : ℝ) := by
      dsimp only [S]
      rw [hrec, Finset.sum_mul]
      exact Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (hB (n - k) (by omega)) (hc k))
    rw [Finset.sum_range_succ, Nat.cast_succ]
    change S + c (n + 1) ≤ ((n : ℝ) + 1 + 1) ^ B
    have htotal : ((n : ℝ) + 1) * (S + c (n + 1)) ≤
        ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) ^ B := calc
      _ ≤ ((n : ℝ) + 1 + B) * S := by nlinarith only [hstep]
      _ ≤ ((n : ℝ) + 1 + B) * ((n : ℝ) + 1) ^ B :=
        mul_le_mul_of_nonneg_left hprev (by positivity)
      _ ≤ _ := li_pow_step ((n : ℝ) + 1) (by positivity) B
    exact le_of_mul_le_mul_left htotal (by positivity)

theorem li_large_coefficient_of_mass (a c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hc0 : c 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) =
      ∑ k ∈ Finset.range (n + 1), c k * a (n - k))
    (B n : ℕ) (hmass : ((n : ℝ) + 1) ^ B < ∑ k ∈ Finset.range (n + 1), c k) :
    ∃ j < n, (B : ℝ) < a j := by
  by_contra! h
  exact (not_lt_of_ge (li_partial_mass_bound a c hc hc0 hrec B n h)) hmass
```
