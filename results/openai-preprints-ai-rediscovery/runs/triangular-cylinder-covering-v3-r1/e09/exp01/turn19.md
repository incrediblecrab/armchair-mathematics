```lean
-- Rounding uses only an upper bound on the side forms. The same denominator
-- works for all side triples and every point of K, not just sampled vertices.
theorem triSep_integer_separators {m n : ℕ} {K : Set Space}
    (L : Fin m → Fin n → Space → ℝ)
    (w : (Fin m → Fin n) → Fin m → ℝ) (M ε : ℝ)
    (hM : 0 ≤ M) (hε : 0 < ε)
    (hb : ∀ i k x, x ∈ K → L i k x ≤ M)
    (hw : ∀ j i, 0 ≤ w j i) (hs : ∀ j, ∑ i, w j i = 1)
    (h : ∀ j x, x ∈ K → ∑ i, w j i * L i (j i) x ≤ 0) :
    ∃ W : (Fin m → Fin n) → Fin m → ℕ,
      (∀ j, 0 < ∑ i, W j i) ∧
      ∀ j x, x ∈ K → ∑ i, (W j i : ℝ) * (L i (j i) x - ε) < 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ)*M/ε)
  have hprice : (m : ℝ)*M < (N : ℝ)*ε := (div_lt_iff₀ hε).mp hN
  have hNpos : 0 < (N : ℝ) :=
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) hε.le).trans_lt hN
  let W (j : Fin m → Fin n) (i : Fin m) : ℕ := ⌊(N : ℝ)*w j i⌋₊ + 1
  have hr (j : Fin m → Fin n) (i : Fin m) :
      (N : ℝ)*w j i ≤ (W j i : ℝ) ∧ (W j i : ℝ) ≤ (N : ℝ)*w j i + 1 := by
    dsimp only [W]
    push_cast
    exact ⟨(Nat.lt_floor_add_one _).le,
      add_le_add_left (Nat.floor_le (mul_nonneg hNpos.le (hw j i))) 1⟩
  have hmass (j : Fin m → Fin n) : (N : ℝ) ≤ ∑ i, (W j i : ℝ) := by
    calc
      (N : ℝ) = ∑ i, (N : ℝ)*w j i := by rw [← Finset.mul_sum, hs j, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hr j i).1
  refine ⟨W, ?_, ?_⟩
  · intro j
    exact_mod_cast hNpos.trans_le (hmass j)
  · intro j x hx
    have hc (i : Fin m) :
        (W j i : ℝ)*L i (j i) x ≤ (N : ℝ)*(w j i * L i (j i) x) + M := by
      have hlo := sub_nonneg.mpr (hr j i).1
      have hhi : (W j i : ℝ) - (N : ℝ)*w j i ≤ 1 := by linarith only [(hr j i).2]
      have h₁ := mul_le_mul_of_nonneg_left (hb i (j i) x hx) hlo
      have h₂ := mul_le_mul_of_nonneg_right hhi hM
      nlinarith only [h₁,h₂]
    have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at H
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hNpos.le (h j x hx)
    have h₂ := mul_le_mul_of_nonneg_right (hmass j) hε.le
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith only [H,h₁,h₂,hprice]
```
