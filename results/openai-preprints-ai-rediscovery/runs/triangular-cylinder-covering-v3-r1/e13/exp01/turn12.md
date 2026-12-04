```lean
abbrev MeshPlane := EuclideanSpace ℝ (Fin 2)

-- For the mesh to detect a strict hit with arbitrary Borel bases, one needs
-- to approximate each base in its own plane, not by open sets in Space.
theorem mesh_intrinsic_plane_measure (e : MeshPlane → Space) (he : Isometry e)
    (s : Set MeshPlane) :
    Measure.euclideanHausdorffMeasure 2 (e '' s) =
      Measure.euclideanHausdorffMeasure 2 s := by
  first
  | exact he.euclideanHausdorffMeasure_image _ _
  | exact he.euclideanHausdorffMeasure_image _ 
  | unfold Measure.euclideanHausdorffMeasure
    simp only [Measure.smul_apply]
    congr 1
    first | apply he.hausdorffMeasure_image | exact?
  | exact?

theorem mesh_plane_locally_finite :
    IsLocallyFiniteMeasure (Measure.euclideanHausdorffMeasure 2 : Measure MeshPlane) := by
  have hd : Module.finrank ℝ MeshPlane = 2 := by simp [MeshPlane]
  first
  | infer_instance
  | rw [← hd]
    infer_instance
  | have he : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ MeshPlane) :
        Measure MeshPlane) = volume := by exact?
    rw [← hd, he]
    infer_instance

theorem mesh_axis_plane_rank (c : Cylinder) :
    Module.finrank ℝ (ℝ ∙ c.axis)ᗮ = 2 := by
  have hz : c.axis ≠ 0 := by
    intro he
    simpa [he] using c.unit_axis
  have hl : Module.finrank ℝ (ℝ ∙ c.axis) = 1 := by
    first | simp [hz] | exact finrank_span_singleton hz | exact?
  have hS : Module.finrank ℝ Space = 3 := by simp [Space]
  have hs : Module.finrank ℝ (ℝ ∙ c.axis) +
      Module.finrank ℝ (ℝ ∙ c.axis)ᗮ = Module.finrank ℝ Space := by
    first | exact Submodule.finrank_add_finrank_orthogonal _ | exact?
  omega

theorem mesh_axis_has_chart (c : Cylinder) :
    Nonempty (MeshPlane ≃ₗᵢ[ℝ] (ℝ ∙ c.axis)ᗮ) := by
  have hd : Module.finrank ℝ MeshPlane = Module.finrank ℝ (ℝ ∙ c.axis)ᗮ := by
    rw [mesh_axis_plane_rank]
    simp [MeshPlane]
  first
  | exact ⟨LinearIsometryEquiv.ofFinrankEq _ _ hd⟩
  | exact ⟨LinearIsometryEquiv.ofFinrankEq hd⟩
  | exact?

theorem mesh_projection_in_axis_plane (c : Cylinder) (z : Space) :
    projection c.axis z ∈ (ℝ ∙ c.axis)ᗮ := by
  have h : inner ℝ c.axis (projection c.axis z) = 0 := by
    simp [projection, inner_sub_right, real_inner_smul_right, c.unit_axis]
  first
  | exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h
  | exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr h
  | exact?
```
