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


#check Matrix.IsTotallyUnimodular
#check Matrix.det_succ_row
#check Matrix.det_succ_row_zero
#check Matrix.det_eq_zero_of_row_eq_zero
#check Matrix.det_eq_zero_of_mulVec_eq_zero
#check Matrix.exists_mulVec_eq_zero_iff
#check Matrix.mulVec_injective_iff_isUnit
#check Matrix.isUnit_iff_isUnit_det
#check Matrix.mulVec_mulVec
#check Matrix.adjugate_mul
#check Matrix.smul_mulVec_assoc
#check Matrix.one_mulVec
#check Matrix.mulVec
#check Matrix.dotProduct
#check dotProduct
#check Finset.sum_eq_single
#check Finset.sum_ite_eq'
#check Fin.succAbove_right_injective
#check Fin.succAbove_ne
#check Matrix.det_isEmpty
#check Matrix.submatrix_apply



end Problem
