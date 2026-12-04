```lean
noncomputable def wtChar {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, cubeCoord x i

noncomputable def wtCoeff {n : ℕ} (g : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Cube n, g x * wtChar S x) / (2 : ℝ)^n

noncomputable def wtTail {n : ℕ} (g : Cube n → ℝ) (k : ℕ) : ℝ :=
  ∑ S : Finset (Fin n), if k ≤ S.card then (wtCoeff g S)^2 else 0

noncomputable def wtStability {n : ℕ} (g : Cube n → ℝ) (r : ℝ) : ℝ :=
  (∑ x : Cube n, ∑ y : Cube n, g x * g y *
    ∏ i : Fin n, (1 + r * cubeCoord x i * cubeCoord y i)) / ((2 : ℝ)^n)^2

theorem wtSpectrum {n : ℕ} (g : Cube n → ℝ) (r : ℝ) :
    wtStability g r = ∑ S : Finset (Fin n), r^S.card * (wtCoeff g S)^2 := by
  classical
  have ker (x y : Cube n) :
      (∏ i : Fin n, (1 + r * cubeCoord x i * cubeCoord y i)) =
      ∑ S : Finset (Fin n), r^S.card * wtChar S x * wtChar S y := by
    rw [Finset.prod_one_add,
      show (Finset.univ : Finset (Fin n)).powerset = Finset.univ by ext s; simp]
    apply Finset.sum_congr rfl
    intro S _
    simp [wtChar, Finset.prod_mul_distrib]
  have fact (S : Finset (Fin n)) :
      (∑ x : Cube n, ∑ y : Cube n, g x * g y *
        (r^S.card * wtChar S x * wtChar S y)) =
      r^S.card * (∑ x : Cube n, g x * wtChar S x)^2 := by
    calc
      _ = ∑ x : Cube n, ∑ y : Cube n,
          (r^S.card * (g x * wtChar S x)) * (g y * wtChar S y) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]; ring
  calc
    _ = (∑ x : Cube n, ∑ S : Finset (Fin n), ∑ y : Cube n, g x * g y *
        (r^S.card * wtChar S x * wtChar S y)) / ((2 : ℝ)^n)^2 := by
      unfold wtStability
      simp_rw [ker, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = (∑ S : Finset (Fin n), ∑ x : Cube n, ∑ y : Cube n, g x * g y *
        (r^S.card * wtChar S x * wtChar S y)) / ((2 : ℝ)^n)^2 := by
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [fact]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro S _
      rw [wtCoeff, div_pow]
      ring

theorem wtStability_one {n : ℕ} (g : Cube n → ℝ) :
    wtStability g 1 = (∑ x : Cube n, (g x)^2) / (2 : ℝ)^n := by
  classical
  have ker (x y : Cube n) :
      (∏ i : Fin n, (1 + (1 : ℝ) * cubeCoord x i * cubeCoord y i)) =
      if x = y then (2 : ℝ)^n else 0 := by
    by_cases h : x = y
    · subst y
      have hh (i : Fin n) :
          1 + (1 : ℝ) * cubeCoord x i * cubeCoord x i = 2 := by
        cases hi : x i <;> norm_num [cubeCoord, hi]
      simp [hh]
    · rw [if_neg h]
      have hh : ∃ i, x i ≠ y i := by
        by_contra! heq
        exact h (funext heq)
      obtain ⟨i,hi⟩ := hh
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hx : x i <;> cases hy : y i <;> simp_all [cubeCoord]
  have diagonal (x : Cube n) :
      (∑ y : Cube n, g x * g y *
        ∏ i : Fin n, (1 + (1 : ℝ) * cubeCoord x i * cubeCoord y i)) =
      (g x)^2 * (2 : ℝ)^n := by
    simp [ker, mul_ite, sq]
  unfold wtStability
  simp_rw [diagonal]
  rw [← Finset.sum_mul]
  have hn : (2 : ℝ)^n ≠ 0 := by positivity
  field_simp <;> ring

theorem wtTail_noise {n : ℕ} (g : Cube n → ℝ) {k : ℕ} (hk : 0 < k) :
    (1 - Real.exp (-1)) * wtTail g k ≤
      wtStability g 1 - wtStability g (1 - 1/(k : ℝ)) := by
  classical
  let r : ℝ := 1 - 1/(k : ℝ)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkp : (0 : ℝ) < k := by linarith
  have hr0 : 0 ≤ r := by
    dsimp [r]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hkp).mpr
    simpa using hk1
  have hr1 : r ≤ 1 := by
    dsimp [r]
    linarith only [one_div_pos.mpr hkp]
  have hrk : r^k ≤ Real.exp (-1) := by
    have h : r ≤ Real.exp (-(1/(k : ℝ))) := by
      dsimp [r]
      linarith only [Real.add_one_le_exp (-(1/(k : ℝ)))]
    have hp := pow_le_pow_left₀ hr0 h k
    rw [← Real.exp_nat_mul] at hp
    convert hp using 2 <;> field_simp
  change _ ≤ wtStability g 1 - wtStability g r
  rw [wtSpectrum, wtSpectrum, ← Finset.sum_sub_distrib, wtTail, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : k ≤ S.card
  · have hs : r^S.card ≤ r^k := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
      rw [hm, pow_add]
      apply mul_le_of_le_one_right (pow_nonneg hr0 k)
      apply pow_le_one₀ <;> assumption
    simp only [if_pos h, one_pow, one_mul]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hs.trans hrk)) (sq_nonneg (wtCoeff g S))]
  · have hs : r^S.card ≤ 1 := by apply pow_le_one₀ <;> assumption
    simp only [if_neg h, mul_zero, one_pow, one_mul]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (wtCoeff g S))]
```
