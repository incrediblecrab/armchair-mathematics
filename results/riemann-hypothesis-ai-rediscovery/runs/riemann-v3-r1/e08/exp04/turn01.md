```lean
noncomputable def mobTent (x u : ℝ) : ℝ :=
  max (x - u) 0 - 3 * max (x / 2 - u) 0 + 2 * max (x / 4 - u) 0

theorem mobTent_eq (x u : ℝ) (hx : 0 ≤ x) :
    mobTent x u = max (min (2 * u - x / 2) (x - u)) 0 := by
  unfold mobTent
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem mobTent_bounds {x u : ℝ} (hx : 0 ≤ x) :
    0 ≤ mobTent x u ∧ mobTent x u ≤ x / 2 := by
  rw [mobTent_eq x u hx]
  refine ⟨le_max_right _ _, max_le ?_ (by linarith)⟩
  rcases le_total u (x / 2) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem mobTent_pos_iff {x u : ℝ} (hx : 0 ≤ x) :
    0 < mobTent x u ↔ x / 4 < u ∧ u < x := by
  rw [mobTent_eq x u hx]
  simp only [lt_max_iff, lt_min_iff, lt_irrefl, or_false]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem mobTent_zero_of_outside {x u : ℝ} (hx : 0 ≤ x)
    (hu : ¬ (x / 4 < u ∧ u < x)) : mobTent x u = 0 :=
  le_antisymm (le_of_not_gt (fun h => hu ((mobTent_pos_iff hx).mp h)))
    (mobTent_bounds hx).1

theorem mobTent_pair_far {x m n : ℝ} (hx : 0 ≤ x) (hmn : 4 * m ≤ n) :
    mobTent x m * mobTent x n = 0 := by
  by_cases hm : x / 4 < m ∧ m < x
  · have hn : ¬ (x / 4 < n ∧ n < x) := by
      rintro ⟨_, hn⟩
      linarith [hm.1]
    rw [mobTent_zero_of_outside hx hn, mul_zero]
  · rw [mobTent_zero_of_outside hx hm, zero_mul]

noncomputable def mobPrimitive (c : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, c n * max (x - (n : ℝ)) 0

theorem mobPrimitive_filter (c : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    mobPrimitive c N x - 3 * mobPrimitive c N (x / 2) +
      2 * mobPrimitive c N (x / 4) =
      ∑ n ∈ Finset.Icc 1 N, c n * mobTent x n := by
  simp only [mobPrimitive, mobTent, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem mobFilter_inverse_partial (F : ℕ → ℝ) (J : ℕ) :
    (∑ j ∈ Finset.range J, ((2 : ℝ) ^ (j + 1) - 1) *
      (F j - 3 * F (j + 1) + 2 * F (j + 2))) =
      F 0 - ((2 : ℝ) ^ (J + 1) - 1) * F J +
        ((2 : ℝ) ^ (J + 1) - 2) * F (J + 1) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (2 : ℝ) (J + 1)]
    ring
```
