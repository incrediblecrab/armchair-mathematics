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


theorem quarterGrid_carrier_eq_preimage (c : Cylinder) :
    c.carrier = projection c.axis ⁻¹' c.base := by
  ext z
  constructor
  · rintro ⟨b, hb, r, rfl⟩
    change projection c.axis (b + r • c.axis) ∈ c.base
    simpa [projection, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, c.unit_axis, c.perpendicular b hb] using hb
  · intro hz
    exact ⟨projection c.axis z, hz, inner ℝ c.axis z, (sub_add_cancel _ _).symm⟩

theorem cover_bound_of_dominated_projections {K : Set Space} {m : ℕ}
    {c : Fin m → Cylinder} (hc : Covers K c) (μ : Measure Space)
    (hd : ∀ i, Measure.map (projection (c i).axis) μ ≤
      Measure.euclideanHausdorffMeasure 2) :
    μ K ≤ ENNReal.ofReal (totalArea c) := by
  calc
    μ K ≤ μ (⋃ i, (c i).carrier) :=
      measure_mono (fun z hz => Set.mem_iUnion.mpr (hc z hz))
    _ ≤ ∑ i, μ (c i).carrier := by
      simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := μ) (fun i => (c i).carrier))
    _ ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base := by
      apply Finset.sum_le_sum
      intro i _
      have hm : Measurable (projection (c i).axis) := by
        unfold projection
        fun_prop
      rw [quarterGrid_carrier_eq_preimage, ← Measure.map_apply hm (c i).measurable]
      exact hd i _
    _ = ENNReal.ofReal (totalArea c) := by
      unfold totalArea
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_congr rfl fun i _ =>
          (ENNReal.ofReal_toReal (c i).finite_area).symm
      · exact fun i _ => ENNReal.toReal_nonneg



end Problem
