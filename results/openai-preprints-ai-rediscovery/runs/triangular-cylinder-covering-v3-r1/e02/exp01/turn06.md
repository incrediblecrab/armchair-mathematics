```lean
-- Barycentric order: the anchor edge runs from vertex 0 to vertex 1.
-- The slicing height is 0,1,k,l and the cut height is 0,1,B,C.
-- A square of parameters (u,v) gives a parallelogram in a slice.
theorem cut_box_in_low_slice {k l B C s w h u v : ℝ}
    (hk : k ∈ Icc 0 1) (hl : l ∈ Icc 0 1)
    (hu : u ∈ Icc 0 w) (hv : v ∈ Icc 0 w)
    (hleft : (k+l)*w ≤ h)
    (hright : h ≤ 1 - (2-k-l)*w)
    (hcut : h ≤ s - (max 0 (B-k) + max 0 (C-l))*w) :
    let a := h-k*u-l*v
    let d := 1-h-(1-k)*u-(1-l)*v
    0 ≤ a ∧ 0 ≤ d ∧ d+a+u+v = 1 ∧
      a+k*u+l*v = h ∧ a+B*u+C*v ≤ s := by
  dsimp only
  have cap (b z : ℝ) (hz : z ∈ Icc 0 w) :
      b*z ≤ max 0 b*w :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 b) hz.1).trans
      (mul_le_mul_of_nonneg_left hz.2 (le_max_left 0 b))
  refine ⟨?_, ?_, by ring, by ring, ?_⟩
  · linarith only [hleft, mul_le_mul_of_nonneg_left hu.2 hk.1,
      mul_le_mul_of_nonneg_left hv.2 hl.1]
  · linarith only [hright, mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hk.2),
      mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr hl.2)]
  · linarith only [hcut, cap (B-k) u hu, cap (C-l) v hv]

-- The oblique physical generators are convex combinations of equal-length
-- tetrahedral edge vectors. This bounds the metric factor for *every*
-- in-slice width direction, not just facet directions.
theorem cut_box_edge_norm_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p q : E) {k D : ℝ} (hk : k ∈ Icc 0 1)
    (hp : ‖p‖ ≤ D) (hq : ‖q‖ ≤ D) :
    ‖(1-k) • p + k • q‖ ≤ D := by
  calc
    _ ≤ ‖(1-k) • p‖ + ‖k • q‖ := norm_add_le _ _
    _ = (1-k)*‖p‖ + k*‖q‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hk.2), abs_of_nonneg hk.1]
    _ ≤ (1-k)*D+k*D := add_le_add
      (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hk.2))
      (mul_le_mul_of_nonneg_left hq hk.1)
    _ = D := by ring

theorem cut_box_metric_support {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p q : E) (a b : ℝ) {D : ℝ}
    (hp : ‖p‖ ≤ D) (hq : ‖q‖ ≤ D) :
    ‖a • p - b • q‖ ≤ (|a|+|b|)*D := by
  calc
    _ ≤ ‖a • p‖ + ‖b • q‖ := norm_sub_le _ _
    _ = |a|*‖p‖ + |b|*‖q‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |a|*D+|b|*D := add_le_add
      (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
    _ = _ := by ring

-- The two pairs of slicing heights need not coincide, nor need either
-- slicing plane contain an edge. They range over two rectangles.
theorem cut_box_two_cones_layer {s B C k l k' l' w : ℝ}
    (hk : k ≤ B) (hl : l ≤ C) (hk' : B ≤ k') (hl' : C ≤ l') :
    max 0 (1-2*w) ≤
      max 0 (min (1-2*w) (s-(max B k + max C l)*w)) +
      max 0 (min (1-2*w) (1-s-(max (1-B) (1-k') + max (1-C) (1-l'))*w)) := by
  rw [max_eq_left hk, max_eq_left hl, max_eq_left (sub_le_sub_left hk' 1),
    max_eq_left (sub_le_sub_left hl' 1)]
  set A := s-(B+C)*w
  set D := 1-s-(1-B+(1-C))*w
  have hsum : A+D = 1-2*w := by dsimp [A,D]; ring
  apply max_le
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · by_cases ha : 1-2*w ≤ A
    · rw [min_eq_left ha]
      linarith only [le_max_right (0:ℝ) (1-2*w),
        le_max_left (0:ℝ) (min (1-2*w) D)]
    · rw [min_eq_right (le_of_not_ge ha)]
      by_cases hd : 1-2*w ≤ D
      · rw [min_eq_left hd]
        linarith only [le_max_left (0:ℝ) A, le_max_right (0:ℝ) (1-2*w)]
      · rw [min_eq_right (le_of_not_ge hd)]
        linarith only [hsum, le_max_right (0:ℝ) A, le_max_right (0:ℝ) D]
```
