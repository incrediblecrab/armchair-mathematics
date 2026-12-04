```lean
open scoped InnerProductSpace Pointwise ENNReal

set_option maxHeartbeats 1200000 in
theorem unit_axis_exact_area_chart (u : Space) (hu : ‖u‖ = 1) :
    ∃ (j : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Space)
      (q : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ z, j (q z) = projection u z) ∧
      (∀ y, q (j y) = y) ∧
      (∀ y, inner ℝ u (j y) = 0) ∧
      (∀ B : Set (EuclideanSpace ℝ (Fin 2)),
        Measure.euclideanHausdorffMeasure 2 (j '' B) = volume B) ∧
      (∀ S : Set Space,
        Measure.euclideanHausdorffMeasure 2 (projection u '' S) = volume (q '' S)) := by
  let N := (ℝ ∙ u)ᗮ
  have hmem (z : Space) : z ∈ N ↔ inner ℝ u z = 0 := by
    change z ∈ (ℝ ∙ u)ᗮ ↔ _
    first
    | exact?
    | constructor
      · intro hz
        exact hz u (Submodule.subset_span (Set.mem_singleton u))
      · intro hz w hw
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
        simp [real_inner_smul_left, hz]
  have hu₀ : u ≠ 0 := by
    rintro rfl
    simpa using hu
  have hline : Module.finrank ℝ (ℝ ∙ u) = 1 := by
    first | exact finrank_span_singleton hu₀ | exact?
  have hdim : Module.finrank ℝ N = 2 := by
    have hsum : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ (ℝ ∙ u)ᗮ =
        Module.finrank ℝ Space := by
      first
      | exact Submodule.finrank_add_finrank_orthogonal _
      | exact?
      | rw [add_comm]; exact?
    have hspace : Module.finrank ℝ Space = 3 := by simp [Space]
    change Module.finrank ℝ (ℝ ∙ u)ᗮ = 2
    omega
  obtain ⟨e⟩ : Nonempty (N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [← hdim]
    exact ⟨(stdOrthonormalBasis ℝ N).repr⟩
  let j : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Space :=
    { toLinearMap := N.subtype.comp e.symm.toLinearEquiv.toLinearMap
      norm_map' := fun y => e.symm.norm_map y }
  let L : Space →ₗ[ℝ] N :=
    { toFun := fun z => ⟨projection u z, (hmem _).mpr (by
        simp [projection, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu])⟩
      map_add' := by
        intro z w
        apply Subtype.ext
        change projection u (z + w) = projection u z + projection u w
        simp only [projection, inner_add_right, add_smul]
        abel
      map_smul' := by
        intro a z
        apply Subtype.ext
        change projection u (a • z) = a • projection u z
        simp [projection, real_inner_smul_right, smul_sub, smul_smul, mul_comm] }
  let q : Space →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (e.toLinearEquiv.toLinearMap.comp L).toContinuousLinearMap
  have hjq (z : Space) : j (q z) = projection u z := by
    change ((e.symm (e (L z)) : N) : Space) = _
    rw [e.symm_apply_apply]
    rfl
  have hort (y : EuclideanSpace ℝ (Fin 2)) : inner ℝ u (j y) = 0 :=
    (hmem _).mp (e.symm y).property
  have hqj (y : EuclideanSpace ℝ (Fin 2)) : q (j y) = y := by
    apply j.injective
    rw [hjq]
    simp [projection, hort]
  have harea (B : Set (EuclideanSpace ℝ (Fin 2))) :
      Measure.euclideanHausdorffMeasure 2 (j '' B) = volume B := by
    calc
      _ = Measure.euclideanHausdorffMeasure 2 B := by
        first
        | exact j.isometry.euclideanHausdorffMeasure_image _ _
        | exact j.isometry.euclideanHausdorffMeasure_image _
        | exact?
        | simp [Measure.euclideanHausdorffMeasure, j.isometry.hausdorffMeasure_image]
      _ = _ := by
        have h₂ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
        have hv : (Measure.euclideanHausdorffMeasure
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :
            Measure (EuclideanSpace ℝ (Fin 2))) = volume := by
          first | exact? | symm; exact?
        rw [h₂] at hv
        rw [hv]
  refine ⟨j, q, hjq, hqj, hort, harea, ?_⟩
  intro S
  have himg : projection u '' S = j '' (q '' S) := by
    rw [Set.image_image]
    exact Set.image_congr fun z _ => (hjq z).symm
  rw [himg, harea]
```
