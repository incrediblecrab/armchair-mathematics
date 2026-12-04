```lean
open scoped BigOperators

theorem bd_square_divisor_sum (N : ℕ) :
    (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 2)^2) ≤
      2/3 - 1 / ((N : ℝ) + 3/2) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    let y : ℝ := (n : ℝ) + 3/2
    have hy : 0 < y := by dsimp [y]; positivity
    have hy1 : 0 < y+1 := by positivity
    have hstep : 1 / ((n : ℝ) + 2)^2 ≤ 1/y - 1/(y+1) := by
      rw [show 1/y - 1/(y+1) = 1/(y*(y+1)) by field_simp [hy.ne', hy1.ne'] <;> ring]
      apply one_div_le_one_div_of_le (mul_pos hy hy1)
      dsimp only [y]
      linarith
    rw [Finset.sum_range_succ, Nat.cast_succ,
      show (n : ℝ) + 1 + 3/2 = y + 1 by dsimp [y]; ring]
    change _ ≤ 2/3 - 1/y at ih
    linarith only [ih, hstep]

theorem bd_nonsquarefree_count (X : ℕ) :
    (((Finset.Icc 1 X).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
      (X : ℝ) * (2/3) := by
  classical
  let D (j : ℕ) := (Finset.range (X / (j+2)^2)).image
    (fun i : ℕ => (j+2)^2 * (i+1))
  have hsub : (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n) ⊆
      (Finset.range X).biUnion D := by
    intro n hn
    obtain ⟨hnI, hns⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnpos, hnX⟩ := Finset.mem_Icc.mp hnI
    change ¬ ∀ r : ℕ, r*r ∣ n → IsUnit r at hns
    push Not at hns
    obtain ⟨r, hr, hnu⟩ := hns
    obtain ⟨q, hq⟩ := hr
    have hrp : 0 < r := by
      by_contra! h
      have : r = 0 := by omega
      simp [this] at hq
      omega
    have hqp : 0 < q := by
      by_contra! h
      have : q = 0 := by omega
      simp [this] at hq
      omega
    have hrne : r ≠ 1 := by
      rintro rfl
      exact hnu isUnit_one
    have hrn : r ≤ n := Nat.le_of_dvd (by omega)
      ⟨r*q, by simpa only [Nat.mul_assoc] using hq⟩
    have hqx : q ≤ X / r^2 := by
      apply (Nat.le_div_iff_mul_le (pow_pos hrp 2)).2
      calc
        q * r^2 = n := by rw [Nat.mul_comm q, pow_two]; exact hq.symm
        _ ≤ X := hnX
    refine Finset.mem_biUnion.mpr ⟨r-2, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp only [D]
    rw [show r-2+2 = r by omega]
    refine Finset.mem_image.mpr ⟨q-1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show q-1+1 = q by omega, pow_two]
    exact hq.symm
  have hc : ((Finset.Icc 1 X).filter (fun n => ¬ Squarefree n)).card ≤
      ∑ j ∈ Finset.range X, X / (j+2)^2 := by
    calc
      _ ≤ ((Finset.range X).biUnion D).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.range X, (D j).card := by
        first | exact Finset.card_biUnion_le | exact?
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [D, Finset.card_range] using
          (Finset.card_image_le (s := Finset.range (X / (j+2)^2))
            (f := fun i : ℕ => (j+2)^2 * (i+1)))
  have hc' : (((Finset.Icc 1 X).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
      ∑ j ∈ Finset.range X, ((X / (j+2)^2 : ℕ) : ℝ) := by exact_mod_cast hc
  calc
    _ ≤ _ := hc'
    _ ≤ ∑ j ∈ Finset.range X, (X : ℝ) * (1 / ((j : ℝ)+2)^2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_one_div]
      apply (le_div_iff₀ (by positivity)).2
      exact_mod_cast Nat.div_mul_le_self X ((j+2)^2)
    _ = (X : ℝ) * ∑ j ∈ Finset.range X, 1 / ((j : ℝ)+2)^2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((bd_square_divisor_sum X).trans (sub_le_self _ (by positivity))) (Nat.cast_nonneg X)
```
