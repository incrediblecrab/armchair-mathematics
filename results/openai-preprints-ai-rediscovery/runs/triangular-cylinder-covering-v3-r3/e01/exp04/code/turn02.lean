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
#reduce (fun (B : Set Space) => Measure.euclideanHausdorffMeasure 2 B)
#check MeasureTheory.IsAddFundamentalDomain
#check IsometryEquiv.ofSurjective
#check LinearMap.rangeRestrict
#check LinearEquiv.ofInjective
#check LinearEquiv.ofBijective
#check LinearIsometryEquiv.ofFinrankEq
#check FiniteDimensional.nonempty_linearIsometryEquiv_iff_finrank_eq
#check EuclideanSpace.equiv
#check OrthonormalBasis.equiv
#check stdOrthonormalBasis
#check Submodule.subtypeₗᵢ
#check IsometryEquiv.hausdorffMeasure_image
#check MeasureTheory.Measure.addHaar_image_linearMap
#check MeasureTheory.measure_iUnion_fintype_le
#check MeasureTheory.measure_iUnion_le
#check MeasureTheory.measure_biUnion_finset_le
#check MeasureTheory.Measure.addHaar_smul
#check ENNReal.toReal_sum
#check ENNReal.toReal_le_toReal
#check ENNReal.mul_lt_top
#check AffineIsometryEquiv.constVAdd
#check Isometry.add_left
#check Metric.isometry_add_left
#check Convex.linear_image
#check LinearMap.image_convexHull
#check real_inner_smul_right
#check real_inner_self_eq_norm_sq
#check csInf_le



end Problem
