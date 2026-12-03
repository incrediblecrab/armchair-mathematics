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

theorem projection_eq_of_parallel {v u : Space} (h : v = u ∨ v = -u) (z : Space) :
    projection v z = projection u z := by
  rcases h with rfl | rfl
  · rfl
  · exact projection_axis_neg _ _

theorem projection_perp_of_unit (u z : Space) (hu : ‖u‖ = 1) :
    inner ℝ u (projection u z) = 0 := by
  simp [projection, inner_sub_right, inner_smul_right, hu]

theorem continuous_projection_fixed (u : Space) : Continuous (projection u) := by
  unfold projection
  fun_prop

theorem minShadowArea_le_of_unit (K : Set Space) (u : Space) (hu : ‖u‖ = 1) :
    minShadowArea K ≤ shadowArea K u := by
  let S := {a : ℝ | ∃ v : Space, ‖v‖ = 1 ∧ a = shadowArea K v}
  have hm : shadowArea K u ∈ S := ⟨u, hu, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro a ⟨v, _, rfl⟩
    exact ENNReal.toReal_nonneg
  exact csInf_le hb hm

theorem measure_bases_bound {m : ℕ} (c : Fin m → Cylinder) :
    Measure.euclideanHausdorffMeasure 2 (⋃ i, (c i).base) ≤
      ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base := by
  simpa only [tsum_fintype] using
    (measure_iUnion_le (μ := Measure.euclideanHausdorffMeasure 2) (fun i => (c i).base))

theorem sum_base_measure_finite {m : ℕ} (c : Fin m → Cylinder) :
    (∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base) ≠ ⊤ := by
  exact ENNReal.sum_ne_top.mpr fun i _ => (c i).finite_area

theorem area_le_total_of_subset {m : ℕ} (c : Fin m → Cylinder) {B : Set Space}
    (hB : B ⊆ ⋃ i, (c i).base) : area B ≤ totalArea c := by
  calc
    area B ≤ (∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base).toReal :=
      ENNReal.toReal_mono (sum_base_measure_finite c)
        ((measure_mono hB).trans (measure_bases_bound c))
    _ = totalArea c := ENNReal.toReal_sum (fun i _ => (c i).finite_area)

noncomputable def mergeParallel {m : ℕ} (c : Fin m → Cylinder) (u : Space)
    (hu : ‖u‖ = 1) (hp : ∀ i, (c i).axis = u ∨ (c i).axis = -u) : Cylinder where
  axis := u
  base := ⋃ i, (c i).base
  unit_axis := hu
  perpendicular := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have he := (c i).perpendicular z hi
    rcases hp i with h | h
    · simpa only [h] using he
    · simpa [h, inner_neg_left] using he
  measurable := MeasurableSet.iUnion fun i => (c i).measurable
  finite_area := ne_top_of_le_ne_top (sum_base_measure_finite c) (measure_bases_bound c)

theorem mergeParallel_spec {m : ℕ} (c : Fin m → Cylinder) (u : Space)
    (hu : ‖u‖ = 1) (hp : ∀ i, (c i).axis = u ∨ (c i).axis = -u) :
    (mergeParallel c u hu hp).carrier = ⋃ i, (c i).carrier ∧
      area (mergeParallel c u hu hp).base ≤ totalArea c := by
  constructor
  · ext z
    rw [mem_carrier_iff_proj]
    change projection u z ∈ ⋃ i, (c i).base ↔ z ∈ ⋃ i, (c i).carrier
    simp only [Set.mem_iUnion, mem_carrier_iff_proj]
    simp only [projection_eq_of_parallel (hp _) z]
  · exact area_le_total_of_subset c Set.Subset.rfl

theorem all_parallel_bound (K : Set Space) {m : ℕ} (c : Fin m → Cylinder)
    (u : Space) (hu : ‖u‖ = 1) (hp : ∀ i, (c i).axis = u ∨ (c i).axis = -u)
    (hc : Covers K c) : minShadowArea K ≤ totalArea c := by
  apply (minShadowArea_le_of_unit K u hu).trans
  apply area_le_total_of_subset c
  rintro p ⟨z, hz, rfl⟩
  obtain ⟨i, hi⟩ := hc z hz
  exact Set.mem_iUnion.mpr ⟨i, projection_eq_of_parallel (hp i) z ▸
    (mem_carrier_iff_proj (c i) z).mp hi⟩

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
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  have hs : IsSigmaCompact U := by
    simpa using IsSigmaCompact.image (f := ((↑) : U → Space)) continuous_subtype_val
      (isSigmaCompact_univ (X := U))
  obtain ⟨A, hA, hAU⟩ := hs
  refine ⟨fun n => K ∩ A n, fun n => hK.inter_right (hA n).isClosed, ?_⟩
  simp only [← Set.inter_iUnion, hAU, Set.sdiff_eq, U]

theorem compact_shadow_finite {K : Set Space} (hK : IsCompact K) (u : Space)
    (hu : ‖u‖ = 1) : Measure.euclideanHausdorffMeasure 2 (projection u '' K) ≠ ⊤ := by
  let H : Submodule ℝ Space := (ℝ ∙ u)ᗮ
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  have hu0 : u ≠ 0 := by
    intro he
    simp [he] at hu
  have hdim : Module.finrank ℝ H = 2 := Submodule.finrank_orthogonal_span_singleton hu0
  have hmem (z : Space) : projection u z ∈ H :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (projection_perp_of_unit u z hu)
  let f (z : Space) : H := ⟨projection u z, hmem z⟩
  have hc : Continuous f := (continuous_projection_fixed u).subtype_mk _
  have hIso : Isometry ((↑) : H → Space) := isometry_subtype_coe
  have himg : projection u '' K = ((↑) : H → Space) '' (f '' K) := by
    rw [Set.image_image]
  rw [himg, hIso.euclideanHausdorffMeasure_image, ← hdim]
  have hm : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ H) : Measure H) = volume :=
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [hm]
  exact (hK.image hc).measure_lt_top.ne

theorem exact_last_of_sigmaCompact_residual {K : Set Space} (hK : IsCompact K)
    {m : ℕ} (c : Fin m → Cylinder) (u : Space) (hu : ‖u‖ = 1)
    (hR : IsSigmaCompact (K \ ⋃ i, (c i).carrier)) :
    ∃ last : Cylinder, last.axis = u ∧
      last.base = projection u '' (K \ ⋃ i, (c i).carrier) ∧
      (∀ z ∈ K, (∃ i, z ∈ (c i).carrier) ∨ z ∈ last.carrier) ∧
      ∀ d : Cylinder, (d.axis = u ∨ d.axis = -u) →
        (∀ z ∈ K, (∃ i, z ∈ (c i).carrier) ∨ z ∈ d.carrier) →
        area last.base ≤ area d.base := by
  have hsub : projection u '' (K \ ⋃ i, (c i).carrier) ⊆ projection u '' K := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.1, rfl⟩
  let last : Cylinder := {
    axis := u
    base := projection u '' (K \ ⋃ i, (c i).carrier)
    unit_axis := hu
    perpendicular := by
      rintro _ ⟨z, _, rfl⟩
      exact projection_perp_of_unit u z hu
    measurable := compactCountableUnion_measurable
      (IsSigmaCompact.image (continuous_projection_fixed u) hR)
    finite_area := ne_top_of_le_ne_top (compact_shadow_finite hK u hu) (measure_mono hsub) }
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

theorem merge_parallel_partition {m k : ℕ} (c : Fin m → Cylinder)
    (g : Fin m → Fin k) (v : Fin k → Space) (hv : ∀ j, ‖v j‖ = 1)
    (hg : ∀ i, (c i).axis = v (g i) ∨ (c i).axis = -v (g i)) :
    ∃ d : Fin k → Cylinder, (∀ j, (d j).axis = v j) ∧
      (⋃ j, (d j).carrier) = (⋃ i, (c i).carrier) ∧ totalArea d ≤ totalArea c := by
  classical
  let emptyC (j : Fin k) : Cylinder := {
    axis := v j
    base := ∅
    unit_axis := hv j
    perpendicular := by simp
    measurable := MeasurableSet.empty
    finite_area := by simp }
  let p (j : Fin k) (i : Fin m) := if g i = j then c i else emptyC j
  have hp (j : Fin k) (i : Fin m) : (p j i).axis = v j ∨ (p j i).axis = -v j := by
    by_cases h : g i = j
    · subst j
      simpa [p] using hg i
    · exact Or.inl (by simp [p, h, emptyC])
  let d (j : Fin k) := mergeParallel (p j) (v j) (hv j) (hp j)
  have he (j : Fin k) : (d j).carrier = ⋃ i, (p j i).carrier :=
    (mergeParallel_spec (p j) (v j) (hv j) (hp j)).1
  refine ⟨d, fun _ => rfl, ?_, ?_⟩
  · ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rw [he j] at hj
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hj
      by_cases h : g i = j
      · exact ⟨i, by simpa only [p, if_pos h] using hi⟩
      · have hf : False := by
          simpa [p, h, emptyC] using (mem_carrier_iff_proj (p j i) z).mp hi
        exact hf.elim
    · rintro ⟨i, hi⟩
      refine ⟨g i, ?_⟩
      rw [he (g i)]
      exact Set.mem_iUnion.mpr ⟨i, by simpa [p] using hi⟩
  · have ha (j : Fin k) (i : Fin m) :
        area (p j i).base = if g i = j then area (c i).base else 0 := by
      by_cases h : g i = j
      · simp [p, h]
      · simp [p, h, emptyC, area]
    calc
      totalArea d ≤ ∑ j, totalArea (p j) :=
        Finset.sum_le_sum fun j _ => (mergeParallel_spec (p j) (v j) (hv j) (hp j)).2
      _ = totalArea c := by
        unfold totalArea
        simp_rw [ha]
        rw [Finset.sum_comm] <;> simp



end Problem
