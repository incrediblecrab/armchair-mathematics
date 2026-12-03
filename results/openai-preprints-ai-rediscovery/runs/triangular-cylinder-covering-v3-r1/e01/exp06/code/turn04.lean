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


theorem mem_carrier_iff_proj (c : Cylinder) (z : Space) :
    z ∈ c.carrier ↔ projection c.axis z ∈ c.base := by
  constructor
  · rintro ⟨b, hb, r, rfl⟩
    simpa [projection, inner_add_right, inner_smul_right, c.perpendicular b hb,
      real_inner_self_eq_norm_sq, c.unit_axis] using hb
  · intro h
    exact ⟨projection c.axis z, h, inner ℝ c.axis z, (sub_add_cancel _ _).symm⟩

theorem projection_axis_neg (u z : Space) : projection (-u) z = projection u z := by
  simp [projection, inner_neg_left]

theorem projection_perp_of_unit (u z : Space) (hu : ‖u‖ = 1) :
    inner ℝ u (projection u z) = 0 := by
  simp [projection, inner_sub_right, inner_smul_right, hu]

theorem continuous_projection_fixed (u : Space) : Continuous (projection u) := by
  unfold projection
  fun_prop

theorem residual_projection_criterion (K : Set Space) {m : ℕ}
    (c : Fin m → Cylinder) (last : Cylinder) :
    (∀ z ∈ K, (∃ i, z ∈ (c i).carrier) ∨ z ∈ last.carrier) ↔
      projection last.axis '' (K \ ⋃ i, (c i).carrier) ⊆ last.base := by
  constructor
  · intro h p hp
    obtain ⟨z, ⟨hz, hnot⟩, rfl⟩ := hp
    rcases h z hz with ⟨i, hi⟩ | hl
    · exact (hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)).elim
    · exact (mem_carrier_iff_proj last z).mp hl
  · intro h z hz
    by_cases hc : ∃ i, z ∈ (c i).carrier
    · exact Or.inl hc
    · apply Or.inr
      apply (mem_carrier_iff_proj last z).mpr
      exact h ⟨z, ⟨hz, fun hi => hc (Set.mem_iUnion.mp hi)⟩, rfl⟩

theorem compactCountableUnion_measurable {S : Set Space} (hS : IsSigmaCompact S) :
    MeasurableSet S := by
  obtain ⟨A, hA, hU⟩ := hS
  rw [← hU]
  exact MeasurableSet.iUnion fun n => (hA n).isClosed.measurableSet

theorem closed_bases_residual_sigmaCompact {K : Set Space} (hK : IsCompact K)
    {m : ℕ} (c : Fin m → Cylinder) (hb : ∀ i, IsClosed (c i).base) :
    IsSigmaCompact (K \ ⋃ i, (c i).carrier) := by
  have hF : IsClosed (⋃ i, (c i).carrier) := by
    apply isClosed_iUnion_of_finite
    intro i
    have he : (c i).carrier = projection (c i).axis ⁻¹' (c i).base :=
      Set.ext (mem_carrier_iff_proj (c i))
    rw [he]
    exact (hb i).preimage (continuous_projection_fixed _)
  let U := (⋃ i, (c i).carrier)ᶜ
  have hU : IsOpen U := hF.isOpen_compl
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  have hs : IsSigmaCompact U := by
    simpa using IsSigmaCompact.image (f := ((↑) : U → Space)) continuous_subtype_val
      (isSigmaCompact_univ (X := U))
  obtain ⟨A, hA, hAU⟩ := hs
  refine ⟨fun n => K ∩ A n, fun n => hK.inter_right (hA n).isClosed, ?_⟩
  simp only [← Set.inter_iUnion, hAU, Set.sdiff_eq, U]

theorem exact_last_of_finite_residual (K : Set Space) {m : ℕ} (c : Fin m → Cylinder)
    (u : Space) (hu : ‖u‖ = 1)
    (hR : IsSigmaCompact (K \ ⋃ i, (c i).carrier))
    (hf : Measure.euclideanHausdorffMeasure 2
      (projection u '' (K \ ⋃ i, (c i).carrier)) ≠ ⊤) :
    ∃ last : Cylinder, last.axis = u ∧
      last.base = projection u '' (K \ ⋃ i, (c i).carrier) ∧
      (∀ z ∈ K, (∃ i, z ∈ (c i).carrier) ∨ z ∈ last.carrier) ∧
      ∀ d : Cylinder, (d.axis = u ∨ d.axis = -u) →
        (∀ z ∈ K, (∃ i, z ∈ (c i).carrier) ∨ z ∈ d.carrier) →
        area last.base ≤ area d.base := by
  let last : Cylinder := {
    axis := u
    base := projection u '' (K \ ⋃ i, (c i).carrier)
    unit_axis := hu
    perpendicular := by
      rintro _ ⟨z, _, rfl⟩
      exact projection_perp_of_unit u z hu
    measurable := compactCountableUnion_measurable
      (IsSigmaCompact.image (continuous_projection_fixed u) hR)
    finite_area := hf }
  refine ⟨last, rfl, rfl, (residual_projection_criterion K c last).2 Set.Subset.rfl, ?_⟩
  intro d hd hcover
  have hh := (residual_projection_criterion K c d).1 hcover
  have he : projection d.axis = projection u := by
    funext z
    rcases hd with hd | hd
    · rw [hd]
    · rw [hd, projection_axis_neg]
  rw [he] at hh
  exact ENNReal.toReal_mono d.finite_area (measure_mono hh)

section PlaneFiniteness

example (H : Submodule ℝ Space) :
    (Measure.euclideanHausdorffMeasure (Module.finrank ℝ H) : Measure H) = volume := by
  exact?

example (u : Space) (hu : ‖u‖ = 1) (K : Set Space) (hK : IsCompact K) :
    Measure.euclideanHausdorffMeasure 2 (projection u '' K) ≠ ⊤ := by
  let H : Submodule ℝ Space := (ℝ ∙ u)ᗮ
  haveI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  have hu0 : u ≠ 0 := by
    intro he
    simp [he] at hu
  have hdim : Module.finrank ℝ H = 2 := Submodule.finrank_orthogonal_span_singleton hu0
  have hmem (z : Space) : projection u z ∈ H := by
    change projection u z ∈ (ℝ ∙ u)ᗮ
    have h := projection_perp_of_unit u z hu
    exact?
  let f (z : Space) : H := ⟨projection u z, hmem z⟩
  have hc : Continuous f := (continuous_projection_fixed u).subtype_mk _
  have hIso : Isometry ((↑) : H → Space) := isometry_subtype_coe
  have himg : projection u '' K = ((↑) : H → Space) '' (f '' K) := by
    rw [Set.image_image]
    rfl
  rw [himg, hIso.euclideanHausdorffMeasure_image, ← hdim]
  have hm : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ H) : Measure H) = volume := by
    exact?
  rw [hm]
  exact (hK.image hc).measure_lt_top.ne

#find Measure.euclideanHausdorffMeasure _ = _
#find _ = Measure.euclideanHausdorffMeasure _
#check Submodule.mem_orthogonal_singleton_iff_inner_right
#check Submodule.mem_orthogonal_singleton_iff_inner_left
end PlaneFiniteness



end Problem
