import Mathlib

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Problem

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def simplex (d : ℕ) : Set (E d) :=
  convexHull ℝ (insert 0 (range fun i : Fin d => EuclideanSpace.single i (1 : ℝ)))

def IsConvexBody {d : ℕ} (K : Set (E d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def project {d : ℕ} (u : E d) : E d →L[ℝ] E d :=
  (ℝ ∙ u)ᗮ.starProjection

noncomputable def projectionVolume {d : ℕ} (K : Set (E d)) (u : E d) : ℝ :=
  (Measure.euclideanHausdorffMeasure (d - 1) (project u '' K)).toReal

def projectionBody {d : ℕ} (K : Set (E d)) : Set (E d) :=
  {x | ∀ u : E d, ‖u‖ = 1 → ⟪u, x⟫ ≤ projectionVolume K u}

noncomputable def bodyVolume {d : ℕ} (K : Set (E d)) : ℝ := (volume K).toReal

noncomputable def ratio {d : ℕ} (K : Set (E d)) : ℝ :=
  bodyVolume (projectionBody K) / bodyVolume K ^ (d - 1)

def P : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ K : Set (E d), IsConvexBody K → ratio K ≤ ratio (simplex d)


#check Matrix.det_mul
#check Matrix.det_mul_of_commute
#check Matrix.det_mul_eq_sum
#check Matrix.det_mul_eq_sum_det
#check Matrix.det_apply'
#check Matrix.det_submatrix_equiv_self
#check Matrix.det_transpose
#check Matrix.diagonal_mul
#check Matrix.mul_diagonal
#check Matrix.det_mul_column
#check MeasureTheory.Measure.addHaar_parallelepiped
#check MeasureTheory.volume_parallelepiped
#check MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
#check geometric_hahn_banach_point_closed
#check geometric_hahn_banach_closed_point
#check norm_eq_iInf_iff_real_inner_le_zero
#check exists_norm_eq_iInf_of_complete_convex
#check IsCompact.exists_isMinOn
#check InnerProductSpace.toDual
#check InnerProductSpace.toDual_symm_apply
#check EuclideanSpace.inner_eq_star_dotProduct
#check EuclideanSpace.equiv
#check EuclideanSpace.single
#check PiLp.ofLp
#check WithLp.toLp
#check convex_Icc
#check Convex.linear_image
#check isCompact_Icc
#check isCompact_pi_infinite
#check continuous_finset_sum
#check abs_real_inner_le_norm
#check real_inner_smul_left
#check real_inner_sum



end Problem
