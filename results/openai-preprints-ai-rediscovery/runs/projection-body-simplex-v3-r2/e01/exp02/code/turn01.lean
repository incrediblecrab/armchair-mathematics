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


#check stdSimplex
#check convexHull_basis
#check convexHull_range_basis
#check EuclideanSpace.volume_preserving_measurableEquiv
#check EuclideanSpace.volume_preserving_toLp
#check MeasureTheory.Measure.volume_stdSimplex
#check MeasureTheory.volume_stdSimplex
#check Affine.Simplex.volume
#check Matrix.det_one_add_mul_comm
#check Matrix.det_one_add_replicateCol_mul_replicateRow
#check Matrix.det_one_add_vecMulVec
#check Matrix.det_add_one
#find (volume (convexHull ℝ _)) = _
#find (volume {x : Fin _ → ℝ | _}) = _
#find (1 + _ * _ : Matrix _ _ ℝ).det = _
#find (Matrix.vecMulVec _ _ + 1 : Matrix _ _ ℝ).det = _



end Problem
