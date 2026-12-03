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


#check convexHull_insert
#check convexHull_pair
#check convexHull_triple
#check Convex.convexHull_subset
#check convexHull_min
#check Convex.union
#check convexHull_union
#check convexHull_eq
#check Convex.affine_image
#check convexHull_subset_iff
#check AffineMap.image_convexHull
#check AffineMap.lineMap_apply
#check MeasureTheory.measure_union_le
#check IsCompact.convexHull
#check Set.Finite.isCompact_convexHull
#check Convex.combo_mem
#check Convex.add_smul_mem
#check Convex.openSegment_subset
#check EuclideanSpace.single_apply
#check EuclideanSpace.ext
#check WithLp.ext
#check EuclideanSpace.equiv_apply
#check EuclideanSpace.proj
#check EuclideanSpace.basisFun
#check EuclideanSpace.orthonormalBasis
#check EuclideanSpace.inner_single_left
#check PiLp.norm_eq_of_L2
#check EuclideanSpace.norm_eq
#check EuclideanSpace.dist_eq
#check WithLp.toLp
#check WithLp.ofLp_toLp
#check EuclideanSpace.volume_ball
#check Metric.measure_ball_pos
#check Metric.isOpen_ball
#check IsOpen.measure_pos
#check interior_convexHull_nonempty_iff_affineSpan_eq_top
#check AffineIndependent.interior_convexHull_nonempty
#check MeasureTheory.measure_pos_of_nonempty_interior
#check LinearMap.ker_eq_bot
#check AffineMap.comp_linear
#check AffineMap.map_midpoint
#check LinearMap.map_midpoint
#check LinearMap.sub_apply
#check Convex.isCompact_closedBall
#check convex_convexHull
#check LinearIsometryEquiv.ofBounds
#check LinearIsometryEquiv.piLpCongrRight
#check LinearIsometryEquiv.neg
#check isometry_neg
#check convex_halfSpace_le
#check convex_halfSpace_ge
#check Convex.inter
#check Set.image_insert_eq
#check Set.image_singleton
#check ENNReal.toReal_le_of_le_ofReal



end Problem
