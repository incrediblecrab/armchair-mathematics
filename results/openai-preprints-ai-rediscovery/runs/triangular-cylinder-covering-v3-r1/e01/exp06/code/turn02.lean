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

theorem minShadowArea_le_of_unit (K : Set Space) (u : Space) (hu : ‖u‖ = 1) :
    minShadowArea K ≤ shadowArea K u := by
  let S := {a : ℝ | ∃ v : Space, ‖v‖ = 1 ∧ a = shadowArea K v}
  have hm : shadowArea K u ∈ S := ⟨u, hu, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro a ⟨v, _, rfl⟩
    exact ENNReal.toReal_nonneg
  exact csInf_le hb hm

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

theorem projection_eq_of_parallel {v u : Space} (h : v = u ∨ v = -u) (z : Space) :
    projection v z = projection u z := by
  rcases h with rfl | rfl
  · rfl
  · exact projection_axis_neg _ _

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
  · exact area_le_total_of_subset c (Set.Subset.rfl)

theorem all_parallel_bound (K : Set Space) {m : ℕ} (c : Fin m → Cylinder)
    (u : Space) (hu : ‖u‖ = 1) (hp : ∀ i, (c i).axis = u ∨ (c i).axis = -u)
    (hc : Covers K c) : minShadowArea K ≤ totalArea c := by
  apply (minShadowArea_le_of_unit K u hu).trans
  apply area_le_total_of_subset c
  rintro p ⟨z, hz, rfl⟩
  obtain ⟨i, hi⟩ := hc z hz
  exact Set.mem_iUnion.mpr ⟨i, projection_eq_of_parallel (hp i) z ▸
    (mem_carrier_iff_proj (c i) z).mp hi⟩

#check IsOpen.isSigmaCompact
#check IsCompact.isClosed
#check IsSigmaCompact.image
#check IsSigmaCompact.measurableSet
#check IsSigmaCompact.inter_right
#check IsSigmaCompact.inter_left
#check IsClosed.isSigmaCompact
#check IsOpen.isFσ
#check IsClosed.iUnion



end Problem
