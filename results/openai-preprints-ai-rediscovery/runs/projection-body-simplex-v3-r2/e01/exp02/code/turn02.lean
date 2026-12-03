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


private def simplexRows (d : ℕ) : Matrix (Option (Fin d)) (Fin d) ℝ
  | none, _ => 1
  | some i, j => if i = j then 1 else 0

private theorem simplexRows_gram (d : ℕ) :
    ((simplexRows d).transpose * simplexRows d).det = (d : ℝ) + 1 := by
  classical
  have h : (simplexRows d).transpose * simplexRows d =
      1 + Matrix.replicateCol Unit (fun _ : Fin d => (1 : ℝ)) *
          Matrix.replicateRow Unit (fun _ : Fin d => (1 : ℝ)) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, simplexRows,
      Matrix.one_apply, ite_mul, Matrix.replicateCol, Matrix.replicateRow, add_comm]
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, add_comm]

#check Matrix.det_apply
#check Matrix.det_apply'
#check Matrix.det_zero_of_row_eq
#check Matrix.det_zero_of_row_eq_zero
#check Finset.prod_ne_zero_iff
#check Finset.sum_eq_single
#check Equiv.Perm.sign
#check Int.units_eq_one_or
#check Matrix.det_submatrix_equiv_self
#check Matrix.det_submatrix_equiv_self_trans
#check PiLp.volume_preserving_ofLp
#check PiLp.volume_preserving_toLp
#check MeasureTheory.Measure.volume_convexHull
#check MeasureTheory.volume_convexHull
#check MeasureTheory.Measure.volume_sum_le
#check convexHull_eq
#check mem_convexHull_iff_exists_finsupp
#check euclideanHausdorffMeasure_eq_volume
#check MeasureTheory.Measure.euclideanHausdorffMeasure_eq_volume



end Problem
