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


abbrev Param := EuclideanSpace ℝ (Fin 2)

#check Measure.euclideanHausdorffMeasure_eq_volume
#check Measure.euclideanHausdorffMeasure_eq_volume'
#check Measure.hausdorffMeasure_eq_volume
#check Measure.isAddHaarMeasure_h HausdorffMeasure
#check Measure.addHaarMeasure_unique
#check Measure.eq_smul_of_isAddHaarMeasure
#check Measure.addHaarScalarFactor
#check OrthonormalBasis.equiv
#check Module.finrank_range_of_injective
#check LinearEquiv.finrank_eq
#check finrank_euclideanSpace
#check finCongr
#check LinearIsometryEquiv.toLinearEquiv
#check LinearIsometryEquiv.symm_apply_apply
#check Isometry.euclideanHausdorffMeasure_image
#check Measure.smul_apply
#check ENNReal.toReal_mul
#check ENNReal.toReal_ofReal
#check ENNReal.toReal_mono
#check AffineIsometryEquiv.isometry
#check Measure.addHaar_image_linearMap
#check AffineMap.decomp
#check AffineMap.linearMap_vadd
#check AffineMap.map_vadd
#check LinearMap.toAffineMap
#check Measure.isAddHaarMeasure_volume
#check EuclideanSpace.single
#check Module.finrank_fin_fun
#check Nat.cast_ofNat
#check MeasureTheory.IsCompact.measure_lt_top

example {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}
    (h : Isometry f) (s : Set X) :
    Measure.euclideanHausdorffMeasure 2 (f '' s) =
      Measure.euclideanHausdorffMeasure 2 s := by
  simp only [Measure.euclideanHausdorffMeasure, Measure.smul_apply, smul_eq_mul]
  rw [h.hausdorffMeasure_image (Or.inl (by positivity))]

example : (Measure.euclideanHausdorffMeasure 2 : Measure Param) = volume := by
  exact?



end Problem
