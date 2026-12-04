```lean
noncomputable def pmEnergy {α : Type*} [Fintype α]
    (w : α → α → ℝ) (s : α → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * s i * s j

theorem pmEnergy_delete {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → α → ℝ) (s : α → ℝ) (t : α)
    (hsym : ∀ i j, w i j = w j i) (hd : w t t = 0) :
    pmEnergy w (Function.update s t 0) +
      2 * ((∑ j, w t j * s j) * s t) = pmEnergy w s := by
  have ht (i j : α) :
      w i j * Function.update s t 0 i * Function.update s t 0 j =
        w i j * s i * s j -
          (if i = t then w t j * s j * s t else 0) -
          (if j = t then w t i * s i * s t else 0) := by
    by_cases hi : i = t <;> by_cases hj : j = t
    · subst i; subst j; simp [hd]
    · subst i; simp [hj, Function.update]; ring
    · subst j; simp [hi, Function.update, hsym i t]
    · simp [hi, hj, Function.update]
  unfold pmEnergy
  simp_rw [ht, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_irrel, ← Finset.sum_mul] <;> ring

theorem pmEnergy_delete_lower {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → α → ℝ) (s : α → ℝ) (t : α) (R : ℝ)
    (hsym : ∀ i j, w i j = w j i) (hd : w t t = 0)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hrow : ∑ j, w t j ≤ R) :
    pmEnergy w s - 2 * R ≤ pmEnergy w (Function.update s t 0) := by
  have h₀ : 0 ≤ ∑ j, w t j * s j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw t j) (hs j).1
  have h₁ : ∑ j, w t j * s j ≤ ∑ j, w t j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hw t j) (hs j).2
  have h₂ := mul_le_of_le_one_right h₀ (hs t).2
  linarith only [pmEnergy_delete w s t hsym hd, h₂, h₁, hrow]
```
