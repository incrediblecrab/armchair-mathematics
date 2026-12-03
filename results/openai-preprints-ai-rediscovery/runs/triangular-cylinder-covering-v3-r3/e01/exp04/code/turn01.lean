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


#check Measure.euclideanHausdorffMeasure
#check MeasureTheory.Measure.hausdorffMeasure
#check MeasureTheory.Measure.hausdorffMeasure_image_le
#check LipschitzWith.hausdorffMeasure_image_le
#check MeasureTheory.Measure.Lebesgue.eq_smul
#check MeasureTheory.Measure.IsAddHaar
#check LinearMap.addHaar_image_eq_smul
#check LinearEquiv.map_addHaar
#check LinearEquiv.addHaar_image
#check MeasureTheory.Measure.addHaar_image_linearMap
#check Isometry.hausdorffMeasure_image
#check Isometry.measurePreserving_euclideanHausdorffMeasure
#check MeasureTheory.Measure.measure_iUnion_fintype_le
#check MeasureTheory.Measure.measure_biUnion_finset_le
#check RealInnerProductSpace.orthogonalProjection
#check inner_self_eq_norm_sq_to_K
#check Convex.midpoint_mem
#check AffineMap.image_convexHull
#check ConvexHull
#check MeasureTheory.Measure.prod_apply



end Problem
