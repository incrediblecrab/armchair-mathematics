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


open scoped BigOperators

#check Fintype.prod_sum
#check Finset.prod_univ_sum
#check Finset.prod_sum
#check Matrix.det_permute
#check Matrix.det_permute'
#check Matrix.det_submatrix_equiv_self
#check Equiv.prod_comp
#check Equiv.sum_comp
#check Equiv.arrowCongr
#check Fintype.card_perm
#check Fintype.card_fin
#check Finset.sum_const
#check Matrix.submatrix_submatrix

theorem bg_gram_expand {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] (B : Matrix ι n ℝ) (w : ι → ℝ) :
    (B.transpose * Matrix.diagonal w * B).det =
      ∑ r : n → ι, (∏ i, w (r i) * B (r i) i) * (B.submatrix r id).det := by
  classical
  have hg (i j : n) :
      (B.transpose * Matrix.diagonal w * B) i j =
        ∑ e, (w e * B e j) * B e i := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro e _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hd (r : n → ι) :
      (B.submatrix r id).det =
        ∑ σ : Equiv.Perm n, (↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, B (r i) (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  calc
    _ = ∑ σ : Equiv.Perm n, (↑↑(Equiv.Perm.sign σ) : ℝ) *
          ∏ i, ∑ e, (w e * B e i) * B e (σ i) := by
            rw [Matrix.det_apply']
            simp_rw [hg]
    _ = ∑ σ : Equiv.Perm n, ∑ r : n → ι, (↑↑(Equiv.Perm.sign σ) : ℝ) *
          ∏ i, (w (r i) * B (r i) i) * B (r i) (σ i) := by
            simp_rw [Fintype.prod_sum, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [hd, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.prod_mul_distrib]
      ring



end Problem
