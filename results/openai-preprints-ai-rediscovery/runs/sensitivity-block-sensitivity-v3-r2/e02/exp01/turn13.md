```lean
theorem wGrowth_gap (F : ℕ → ℝ → Prop) {m d : ℕ} {A L : ℝ}
    (hd : 0 < d) (hL : 1 ≤ L) (hgap : (d : ℝ) * L ^ 2 < m)
    (seed : ∀ n : ℕ, F n ((n : ℝ) * A))
    (step : ∀ (t : ℕ) (K : ℝ), 0 ≤ K → F t K → F (t / d * m) (K * L))
    (hA : 0 ≤ A) (C : ℝ) :
    ∃ (t : ℕ) (K : ℝ), 0 ≤ K ∧ F t K ∧ C * K ^ 2 < t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hL' : 0 < L := by linarith
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL'
  let μ : ℝ := ((m : ℝ) / d + L ^ 2) / 2
  have hdiv : L ^ 2 < (m : ℝ) / d := (lt_div_iff₀ hd').2 (by linarith)
  have hlo : L ^ 2 < μ := by dsimp [μ]; linarith
  have hhi : μ < (m : ℝ) / d := by dsimp [μ]; linarith
  have hδ : 0 < (m : ℝ) - d * μ := by
    have := (lt_div_iff₀ hd').1 hhi
    linarith
  have hμ : 1 ≤ μ := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L+1 by linarith)]
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((m : ℝ) * d / (m - d * μ)))
  have hN0 : (0 : ℝ) < N := lt_trans (by norm_num : (0 : ℝ) < 1)
    (lt_of_le_of_lt (le_max_left _ _) hN)
  have hNδ : (m : ℝ) * d < N * (m - d * μ) :=
    (div_lt_iff₀ hδ).1 (lt_of_le_of_lt (le_max_right _ _) hN)
  have grow (t : ℕ) (hnt : N ≤ t) : μ * t ≤ ((t / d * m : ℕ) : ℝ) := by
    have hnt' : (N : ℝ) ≤ t := by exact_mod_cast hnt
    have h₁ := hNδ.le.trans (mul_le_mul_of_nonneg_right hnt' hδ.le)
    have hfloor : t ≤ d * (t / d) + d := by
      have := Nat.mod_add_div t d
      have := Nat.mod_lt t hd
      omega
    have hfloor' : (t : ℝ) ≤ (d : ℝ) * (t / d : ℕ) + d := by exact_mod_cast hfloor
    have h₂ := mul_le_mul_of_nonneg_right hfloor' (Nat.cast_nonneg (α := ℝ) m)
    push_cast
    apply le_of_mul_le_mul_left (a := (d : ℝ)) _ hd'
    nlinarith only [h₁, h₂]
  have iter (k : ℕ) : ∃ t : ℕ, N ≤ t ∧
      (N : ℝ) * μ ^ k ≤ t ∧ F t (((N : ℝ) * A) * L ^ k) := by
    induction k with
    | zero => exact ⟨N, le_rfl, by simp, by simpa using seed N⟩
    | succ k ih =>
      obtain ⟨t, hnt, hmass, hF⟩ := ih
      have hg := grow t hnt
      have ht' : (t : ℝ) ≤ ((t / d * m : ℕ) : ℝ) :=
        (le_mul_of_one_le_left (Nat.cast_nonneg t) hμ).trans hg
      refine ⟨t / d * m, hnt.trans (by exact_mod_cast ht'), ?_, ?_⟩
      · rw [pow_succ]
        calc
          _ = μ * ((N : ℝ) * μ ^ k) := by ring
          _ ≤ μ * t := mul_le_mul_of_nonneg_left hmass (by linarith)
          _ ≤ _ := hg
      · simpa only [pow_succ, ← mul_assoc] using
          step t _ (mul_nonneg (mul_nonneg hN0.le hA) (pow_nonneg hL'.le k)) hF
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C * ((N : ℝ) * A) ^ 2 / N)
    ((one_lt_div hL2).2 hlo)
  rw [div_pow] at hk
  have hcross := (div_lt_div_iff₀ hN0 (pow_pos hL2 k)).1 hk
  obtain ⟨t, _, ht, hF⟩ := iter k
  refine ⟨t, _, mul_nonneg (mul_nonneg hN0.le hA) (pow_nonneg hL'.le k), hF, ?_⟩
  have hs : (L ^ k) ^ 2 = (L ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
  calc
    _ = (C * ((N : ℝ) * A) ^ 2) * (L ^ 2) ^ k := by rw [mul_pow, hs]; ring
    _ < μ ^ k * N := hcross
    _ ≤ t := by simpa only [mul_comm (μ ^ k)] using ht
```
