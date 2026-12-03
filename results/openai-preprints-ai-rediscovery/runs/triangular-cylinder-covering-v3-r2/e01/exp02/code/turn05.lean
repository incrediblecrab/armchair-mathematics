import Mathlib

open Set MeasureTheory

namespace Problem

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsConvexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def projection (u z : Space) : Space := z - (inner ℝ u z) • u

noncomputable def area (B : Set Space) : ℝ := (Measure.euclideanHausdorffMeasure 2 B).toReal

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ := area (projection u '' K)

noncomputable def minShadowArea (K : Set Space) : ℝ :=
  sInf {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}

structure Cylinder where
  axis : Space
  base : Set Space
  unit_axis : ‖axis‖ = 1
  perpendicular : ∀ z ∈ base, inner ℝ axis z = 0
  measurable : MeasurableSet base
  finite_area : Measure.euclideanHausdorffMeasure 2 base ≠ ⊤

def Cylinder.carrier (c : Cylinder) : Set Space :=
  {z | ∃ b ∈ c.base, ∃ r : ℝ, z = b + r • c.axis}

def Covers (K : Set Space) {m : ℕ} (c : Fin m → Cylinder) : Prop :=
  ∀ z ∈ K, ∃ i : Fin m, z ∈ (c i).carrier

noncomputable def totalArea {m : ℕ} (c : Fin m → Cylinder) : ℝ :=
  ∑ i : Fin m, area (c i).base

def P : Prop :=
  ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
    Covers K c → minShadowArea K / 2 ≤ totalArea c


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



end Problem
