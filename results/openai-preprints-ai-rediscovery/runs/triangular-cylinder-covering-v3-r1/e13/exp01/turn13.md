```lean
abbrev MeshAxisPlane (c : Cylinder) := (ℝ ∙ c.axis)ᗮ

theorem mesh_plane_volume (c : Cylinder) :
    (Measure.euclideanHausdorffMeasure 2 : Measure (MeshAxisPlane c)) = volume := by
  have hz : c.axis ≠ 0 := by
    intro he
    simpa [he] using c.unit_axis
  have hl : Module.finrank ℝ (ℝ ∙ c.axis) = 1 := finrank_span_singleton hz
  have hS : Module.finrank ℝ Space = 3 := by simp [Space]
  have hs := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ c.axis)
  have hd : Module.finrank ℝ (MeshAxisPlane c) = 2 := by
    change Module.finrank ℝ (ℝ ∙ c.axis)ᗮ = 2
    omega
  have he : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ (MeshAxisPlane c)) :
      Measure (MeshAxisPlane c)) = volume :=
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rwa [hd] at he

theorem mesh_axis_isometry (c : Cylinder) :
    Isometry (Subtype.val : MeshAxisPlane c → Space) := by
  intro x y
  rfl

theorem mesh_axis_area_eq (c : Cylinder) (s : Set (MeshAxisPlane c)) :
    Measure.euclideanHausdorffMeasure 2 (Subtype.val '' s : Set Space) = volume s := by
  calc
    _ = Measure.euclideanHausdorffMeasure 2 s :=
      (mesh_axis_isometry c).euclideanHausdorffMeasure_image s
    _ = volume s := by rw [mesh_plane_volume]

theorem mesh_base_intrinsic (c : Cylinder) :
    (Subtype.val '' (Subtype.val ⁻¹' c.base : Set (MeshAxisPlane c))) = c.base := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    refine ⟨⟨x, ?_⟩, hx, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (c.perpendicular x hx)

#check MeasureTheory.exists_isOpen_lt_of_lt
#check MeasurableSet.exists_isOpen_lt_of_lt
#check MeasureTheory.Measure.OuterRegular
#check MeasureTheory.Measure.OuterRegular.exists_isOpen_lt_of_lt
#check Set.Countable.exists_finset_cover
#check IsCompact.elim_finite_subcover
#check IsCompact.elim_finite_subcover_image
#check MeasureTheory.measure_iUnion_null
#check MeasurableEmbedding.measurableSet_image
#check Topology.IsClosedEmbedding.measurableEmbedding
#check isClosedEmbedding_subtypeVal
#check LinearIsometry.closedEmbedding
#check Submodule.closed_of_finiteDimensional
#check ENNReal.toReal_lt_toReal
#check ENNReal.ofReal_toReal
#check stdOrthonormalBasis
#check OrthonormalBasis.repr
#check OrthonormalBasis.reindex
```
