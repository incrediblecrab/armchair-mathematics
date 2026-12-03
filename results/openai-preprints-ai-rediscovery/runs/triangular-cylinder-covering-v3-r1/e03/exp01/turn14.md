```lean
-- For two opposite edge axes and one arbitrary extra axis, a single
-- triangular section can certify the whole cover. The four candidate
-- sections are λ_i = λ_j with i and j on different distinguished edges.
-- This lemma chooses one whose projection is large on the extra axis.
private theorem tileSweep_sign_choice (a : ℝ) :
    ∃ k ∈ ({1, -1} : Set ℝ), k*a = |a| := by
  by_cases h : 0 ≤ a
  · exact ⟨1, by simp, by simp [abs_of_nonneg h]⟩
  · exact ⟨-1, by simp, by simp [abs_of_neg (lt_of_not_ge h)]⟩

theorem tileSweep_largest_crossing_difference (s a b : ℝ) :
    ∃ k ∈ ({1, -1} : Set ℝ), ∃ l ∈ ({1, -1} : Set ℝ),
      |s + (k*a + l*b)/2| = |s| + (|a| + |b|)/2 := by
  obtain ⟨k, hk, ha⟩ := tileSweep_sign_choice a
  obtain ⟨l, hl, hb⟩ := tileSweep_sign_choice b
  by_cases hs : 0 ≤ s
  · refine ⟨k, hk, l, hl, ?_⟩
    rw [ha, hb, abs_of_nonneg hs, abs_of_nonneg (by positivity)]
  · have hs' := lt_of_not_ge hs
    have negmem (r : ℝ) (hr : r ∈ ({1, -1} : Set ℝ)) :
        -r ∈ ({1, -1} : Set ℝ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr ⊢
      rcases hr with rfl | rfl <;> norm_num
    refine ⟨-k, negmem k hk, -l, negmem l hl, ?_⟩
    rw [neg_mul, neg_mul, ha, hb, abs_of_neg hs', abs_of_neg]
    · ring
    · linarith [abs_nonneg a, abs_nonneg b]

-- c joins edge midpoints; u and v are the two half-edge vectors.
-- For an axis with height velocity s and difference velocities a,b,
-- its barycentric speeds are ((s+a)/2,(s-a)/2,(-s+b)/2,(-s-b)/2).
-- The chosen scalar on the right is a difference of two of those speeds.
theorem tileSweep_third_axis_plane (c u v : Space) (D s a b : ℝ)
    (hc : ‖c‖ ≤ D) (hu : ‖u‖ ≤ D/2) (hv : ‖v‖ ≤ D/2) :
    ∃ k ∈ ({1, -1} : Set ℝ), ∃ l ∈ ({1, -1} : Set ℝ),
      ‖s • c + a • u + b • v‖ ≤ D * |s + (k*a + l*b)/2| := by
  obtain ⟨k, hk, l, hl, he⟩ := tileSweep_largest_crossing_difference s a b
  refine ⟨k, hk, l, hl, ?_⟩
  rw [he]
  calc
    ‖s • c + a • u + b • v‖ ≤ ‖s • c‖ + ‖a • u‖ + ‖b • v‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ = |s|*‖c‖ + |a|*‖u‖ + |b|*‖v‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |s|*D + |a|*(D/2) + |b|*(D/2) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hu (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    _ = _ := by ring
```
