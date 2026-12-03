```lean
noncomputable def incidentRepairRadius (t : Fin 3 → ℝ) : ℝ :=
  max 0 (min (t 0) (min (t 1) (min (t 2) (((∑ i, t i) - 1) / 2))))

theorem incidentRepair_sum_branch (a b c r : ℝ)
    (h : (a + b + c - 1) / 2 ≤ r) :
    4/7 ≤ (1-a)^2 + (1-b)^2 + (1-c)^2 + r^2 := by
  nlinarith only [h, sq_nonneg (1-a-2/7), sq_nonneg (1-b-2/7),
    sq_nonneg (1-c-2/7), sq_nonneg (r-4/7)]

theorem incidentRepair_price (t : Fin 3 → ℝ) :
    (1/2 : ℝ) ≤ (∑ i, (1 - t i)^2) + (incidentRepairRadius t)^2 := by
  let r := incidentRepairRadius t
  let d := ((∑ i, t i) - 1) / 2
  have h : min (t 0) (min (t 1) (min (t 2) d)) ≤ r := le_max_right _ _
  have splitMin (a b : ℝ) (hab : min a b ≤ r) : a ≤ r ∨ b ≤ r := by
    rcases le_total a b with h' | h'
    · exact Or.inl ((min_eq_left h') ▸ hab)
    · exact Or.inr ((min_eq_right h') ▸ hab)
  have coord (a : ℝ) (ha : a ≤ r) : 1/2 ≤ (1-a)^2 + r^2 := by
    nlinarith only [ha, sq_nonneg (1-a-1/2), sq_nonneg (r-1/2)]
  change (1/2 : ℝ) ≤ (∑ i, (1 - t i)^2) + r^2
  rw [Fin.sum_univ_three]
  rcases splitMin _ _ h with h₀ | h₁₂
  · linarith only [coord _ h₀, sq_nonneg (1-t 1), sq_nonneg (1-t 2)]
  rcases splitMin _ _ h₁₂ with h₁ | h₂d
  · linarith only [coord _ h₁, sq_nonneg (1-t 0), sq_nonneg (1-t 2)]
  rcases splitMin _ _ h₂d with h₂ | hd
  · linarith only [coord _ h₂, sq_nonneg (1-t 0), sq_nonneg (1-t 1)]
  · have hd' : (t 0 + t 1 + t 2 - 1) / 2 ≤ r := by
      simpa only [d, Fin.sum_univ_three] using hd
    linarith only [incidentRepair_sum_branch _ _ _ _ hd']

theorem incidentRepair_allocation (t : Fin 3 → ℝ)
    (ht : ∀ i, t i ≤ 1) (hp : 0 < incidentRepairRadius t) :
    ∃ w : Fin 3 → ℝ,
      (∀ i, 0 ≤ w i ∧ w i ≤ t i - incidentRepairRadius t) ∧
      ∑ i, w i = 1 - incidentRepairRadius t := by
  let d := ((∑ i, t i) - 1) / 2
  let r := min (t 0) (min (t 1) (min (t 2) d))
  have hr : 0 < r := by
    by_contra! hn
    have hz : incidentRepairRadius t = 0 := max_eq_left hn
    linarith only [hp, hz]
  have he : incidentRepairRadius t = r := max_eq_right hr.le
  rw [he]
  have h₀ : r ≤ t 0 := min_le_left _ _
  have h' : r ≤ min (t 1) (min (t 2) d) := min_le_right _ _
  have h₁ := h'.trans (min_le_left _ _)
  have h'' := h'.trans (min_le_right _ _)
  have h₂ := h''.trans (min_le_left _ _)
  have hd : r ≤ (t 0 + t 1 + t 2 - 1) / 2 := by
    simpa only [d, Fin.sum_univ_three] using h''.trans (min_le_right _ _)
  have hr₁ := h₀.trans (ht 0)
  let a := min (t 0 - r) (1 - r)
  let b := min (t 1 - r) (1 - r - a)
  refine ⟨![a, b, 1-r-a-b], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_two] <;>
      dsimp only [b, a] <;> simp only [min_def] <;>
      split_ifs <;> constructor <;> linarith only [*, h₀, h₁, h₂, hd, hr₁]
  · simp [Fin.sum_univ_three]
    <;> ring
```
