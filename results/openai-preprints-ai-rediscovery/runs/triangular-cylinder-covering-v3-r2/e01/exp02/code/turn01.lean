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


/-- Use arclength `t` along an edge-parallel chord, starting at its endpoint
where the first varying barycentric coordinate vanishes. The two varying
coordinates, multiplied by the edge length `d`, are `t` and `l - t`. -/
theorem edgeFiber_capacity {l d : ℝ} (hl : 0 ≤ l) (hld : l ≤ d)
    {F G : Set ℝ} (hF : F ⊆ Icc 0 l)
    (hG : ∀ t ∈ G, t ≤ d / 2 ∧ l - t ≤ d / 2) :
    volume F + volume G ≤ ENNReal.ofReal d := by
  have hG' : G ⊆ Icc (l - d / 2) (d / 2) := by
    intro t ht
    obtain ⟨h₁, h₂⟩ := hG t ht
    exact ⟨by linarith, h₁⟩
  calc
    volume F + volume G ≤ volume (Icc (0 : ℝ) l) +
        volume (Icc (l - d / 2) (d / 2)) :=
      add_le_add (measure_mono hF) (measure_mono hG')
    _ = ENNReal.ofReal d := by
      simp only [Real.volume_Icc, sub_zero]
      rw [← ENNReal.ofReal_add hl (by linarith)]
      congr 1 <;> ring

#check MeasureTheory.Measure.addHaar_image_smul
#check MeasureTheory.Measure.addHaar_preimage_smul
#check MeasureTheory.measure_iUnion_fintype_le
#check MeasureTheory.measure_union_le
#check MeasureTheory.measure_sdiff
#check MeasureTheory.measure_preimage_add_right
#check AffineBasis.coord
#check AffineBasis.convexHull_eq_nonneg_coord
#check Module.finrank_euclideanSpace



end Problem
