```lean
theorem edge_projection_translate (c : Cylinder) (x : Space)
    (hx : inner ℝ c.axis x = 0) (t : ℝ) :
    projection c.axis (t • c.axis + x) = x := by
  simp [projection, inner_add_right, inner_smul_right, hx, real_inner_self_eq_norm_sq,
    c.unit_axis]

theorem edge_carrier_eq (c : Cylinder) :
    c.carrier = projection c.axis ⁻¹' c.base := by
  ext x
  constructor
  · rintro ⟨b, hb, r, rfl⟩
    change projection c.axis (b + r • c.axis) ∈ c.base
    rwa [add_comm, edge_projection_translate c b (c.perpendicular b hb)]
  · intro hx
    refine ⟨projection c.axis x, hx, inner ℝ c.axis x, ?_⟩
    simp [projection]

theorem edge_carrier_measurable (c : Cylinder) : MeasurableSet c.carrier := by
  rw [edge_carrier_eq]
  apply c.measurable.preimage
  unfold projection
  fun_prop

theorem edge_cover_measure {S K : Set Space} (hS : S ⊆ K) {m : ℕ}
    (c : Fin m → Cylinder) (hc : Covers K c) :
    volume S ≤ ∑ i, volume (S ∩ (c i).carrier) := by
  apply le_trans _ (measure_iUnion_fintype_le volume _)
  apply measure_mono
  intro x hx
  obtain ⟨i, hi⟩ := hc x (hS hx)
  exact mem_iUnion.mpr ⟨i, hx, hi⟩

example (p : Submodule ℝ Space) (s : Set p) :
    Measure.euclideanHausdorffMeasure 2 (((↑) : p → Space) '' s) =
      Measure.euclideanHausdorffMeasure 2 s := by
  have h : Isometry ((↑) : p → Space) := fun _ _ => rfl
  unfold Measure.euclideanHausdorffMeasure
  simp only [Measure.smul_apply]
  trace_state
  sorry

#check Isometry.hausdorffMeasure_image
#check Isometry.hausdorffMeasure_image_le
#check Isometry.hausdorffMeasure_image_eq
#check InnerProductSpace.euclideanHausdorffMeasure_eq_volume
#check LinearIsometryEquiv.toSpanSingleton
#check LinearIsometry.toSpanSingleton
#check LinearIsometryEquiv.symm_apply_apply
#check Submodule.orthogonalDecomposition_symm_apply
#check Submodule.mem_orthogonal_singleton_iff_inner_right
#check Submodule.mem_orthogonal_singleton_iff_inner_left
#check Submodule.finrank_add_finrank_orthogonal
#check finrank_span_singleton
#check WithLp.volume_preserving_toLp
#check MeasureTheory.measurePreserving_prod_swap
#check MeasureTheory.MeasurePreserving.id
#check MeasureTheory.MeasurePreserving.measure_preimage
#check MeasureTheory.measurable_measure_prodMk_left
#check MeasureTheory.MeasurableSet.measurable_measure_prodMk_left
#check MeasureTheory.lintegral_add_left
#check MeasureTheory.setLIntegral_const
#check AffineMap.continuous_of_finiteDimensional
```
