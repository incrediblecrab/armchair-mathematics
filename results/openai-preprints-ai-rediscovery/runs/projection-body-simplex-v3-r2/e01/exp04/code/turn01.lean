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


#check Matrix.det_of_lowerTriangular
#check Matrix.det_of_upperTriangular
#check Matrix.BlockTriangular
#check Matrix.det_of_diagonal
#check Matrix.det_mul
#check RingHom.map_det
#check RingHom.mapMatrix_apply
#check RingHom.mapMatrix_mul
#check Matrix.map_mul
#check Matrix.mul_diagonal
#check Matrix.mul_diagonal_apply
#check Matrix.diagonal_mul
#check Matrix.mul_apply
#check Fin.sum_univ_succ
#check Fintype.sum_sum_type
#check Fin.prod_univ_succ
#check Finset.prod_range_succ
#check Matrix.det_transpose
#check Matrix.det_eq_prod_diag_of_lowerTriangular
#check Matrix.det_eq_prod_diag_of_upperTriangular
#check Finset.univ_fin
#check List.sum_toFinset
#check Matrix.of_apply



end Problem
