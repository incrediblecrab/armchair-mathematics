```lean
open scoped BigOperators

-- K includes the annular comparison and Sobolev constants.
-- Z is enstrophy, G is palinstrophy, and δ is the dissipation budget.
theorem annular_dynamic_fine_tail {K L Z G δ : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hZ : 0 ≤ Z) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hcut : 16*K^2*L*Z ≤ δ^2) (T : ℕ → ℝ)
    (hT : ∀ j, T j ≤ K * Real.sqrt (L*(1/2 : ℝ)^j*Z) * G) :
    ∀ N, (∑ j ∈ Finset.range N, T j) ≤ δ*G := by
  let B := K * Real.sqrt (L*Z)
  have hB : 0 ≤ B := mul_nonneg hK (Real.sqrt_nonneg _)
  have hbudget : 4*B ≤ δ := calc
    _ ≤ Real.sqrt (δ^2) := Real.le_sqrt_of_sq_le (by
      calc
        (4*B)^2 = 16*K^2*(Real.sqrt (L*Z))^2 := by dsimp [B]; ring
        _ = 16*K^2*L*Z := by rw [Real.sq_sqrt (mul_nonneg hL hZ)]; ring
        _ ≤ _ := hcut)
    _ = _ := Real.sqrt_sq hδ
  have hp (j : ℕ) : (1/2 : ℝ)^j ≤ ((3/4 : ℝ)^j)^2 := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have hs (j : ℕ) : T j ≤ (B*G)*(3/4 : ℝ)^j := by
    have hr : Real.sqrt (L*(1/2 : ℝ)^j*Z) ≤ Real.sqrt (L*Z)*(3/4 : ℝ)^j := calc
      _ ≤ Real.sqrt ((Real.sqrt (L*Z)*(3/4 : ℝ)^j)^2) := by
        apply Real.sqrt_le_sqrt
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hL hZ)]
        calc
          _ = (L*Z)*(1/2 : ℝ)^j := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hp j) (mul_nonneg hL hZ)
      _ = _ := Real.sqrt_sq (by positivity)
    calc
      T j ≤ _ := hT j
      _ ≤ K*(Real.sqrt (L*Z)*(3/4 : ℝ)^j)*G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hK) hG
      _ = _ := by dsimp [B]; ring
  have hsum (N : ℕ) :
      (∑ j ∈ Finset.range N, T j) + 4*(B*G)*(3/4 : ℝ)^N ≤ 4*(B*G) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith only [ih, hs N]
  intro N
  calc
    _ ≤ 4*(B*G) := by
      linarith only [hsum N, show 0 ≤ 4*(B*G)*(3/4 : ℝ)^N by positivity]
    _ = (4*B)*G := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget hG

-- If one scale of a snapshot already exceeds δG, spatial NS dilation
-- defeats any fixed C Z(1+Z) remainder, even at arbitrarily large dilation.
theorem annular_dilation_obstruction {D G Z δ C : ℝ}
    (hZ : 0 ≤ Z) (hC : 0 ≤ C) (h : δ*G < D) (R : ℝ) :
    ∃ q : ℝ, R ≤ q ∧ 1 ≤ q ∧
      δ*(q^3*G) + C*(q*Z)*(1+q*Z) < q^3*D := by
  let q := max (max 1 R) ((C*Z*(1+Z)+1)/(D-δ*G))
  have hR : R ≤ q := (le_max_right 1 R).trans (le_max_left _ _)
  have h1 : 1 ≤ q := (le_max_left 1 R).trans (le_max_left _ _)
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one h1
  have hb : C*Z*(1+Z)+1 ≤ q*(D-δ*G) :=
    (div_le_iff₀ (sub_pos.mpr h)).mp (le_max_right _ _)
  have hg : C*Z*(1+Z) < q*(D-δ*G) := by linarith only [hb]
  have hlin : C*(q*Z)*(1+q*Z) ≤ q^2*(C*Z*(1+Z)) := by
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hC hZ) hq.le) (sub_nonneg.mpr h1)]
  refine ⟨q, hR, h1, ?_⟩
  nlinarith only [hlin, mul_lt_mul_of_pos_left hg (show 0 < q^2 by positivity)]
```
