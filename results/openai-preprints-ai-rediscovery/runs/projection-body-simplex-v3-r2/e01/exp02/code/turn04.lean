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
      Matrix.one_apply, Matrix.replicateCol, Matrix.replicateRow, add_comm, eq_comm]
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, add_comm]

private theorem simplexRows_minors (d : ℕ) (r : Fin d → Option (Fin d)) :
    ((simplexRows d).submatrix r id).det = 0 ∨
      |((simplexRows d).submatrix r id).det| = 1 := by
  classical
  by_cases hr : Function.Injective r
  · let good (σ : Equiv.Perm (Fin d)) : Prop :=
      ∀ i, r (σ i) = none ∨ r (σ i) = some i
    let term (σ : Equiv.Perm (Fin d)) := ∏ i, simplexRows d (r (σ i)) i
    have pin {σ : Equiv.Perm (Fin d)} (hs : good σ) {i j : Fin d}
        (hj : r j = some i) : σ i = j := by
      have hh := hs (σ.symm j)
      rw [σ.apply_symm_apply, hj] at hh
      rcases hh with hh | hh
      · cases hh
      · rw [Option.some.inj hh, σ.apply_symm_apply]
    have uniq {σ τ : Equiv.Perm (Fin d)} (hs : good σ) (ht : good τ) : σ = τ := by
      apply Equiv.ext
      intro i
      rcases hs i with hi | hi
      · rcases ht i with hj | hj
        · exact hr (hi.trans hj.symm)
        · exact pin hs hj
      · exact (pin ht hi).symm
    have val (σ : Equiv.Perm (Fin d)) : term σ = if good σ then 1 else 0 := by
      dsimp only [term]
      split_ifs with h
      · apply Finset.prod_eq_one
        intro i _
        rcases h i with hi | hi <;> simp [hi, simplexRows]
      · change ¬ ∀ i, r (σ i) = none ∨ r (σ i) = some i at h
        push Not at h
        obtain ⟨i, hn, hs⟩ := h
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases he : r (σ i) with
        | none => exact (hn he).elim
        | some j =>
          have hji : j ≠ i := by rintro rfl; exact hs he
          simp [simplexRows, hji]
    by_cases h : ∃ σ, good σ
    · obtain ⟨σ, hs⟩ := h
      right
      have hh : ((simplexRows d).submatrix r id).det = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
        rw [Matrix.det_apply', Finset.sum_eq_single σ]
        · change _ * term σ = _
          rw [val, if_pos hs, mul_one]
        · intro τ _ hne
          change _ * term τ = 0
          rw [val, if_neg (fun ht => hne (uniq ht hs)), mul_zero]
        · simp
      rw [hh]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hz | hz <;> rw [hz] <;> norm_num
    · left
      rw [Matrix.det_apply']
      apply Finset.sum_eq_zero
      intro σ _
      change _ * term σ = 0
      rw [val, if_neg (fun hs => h ⟨σ, hs⟩), mul_zero]
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, r i = r j ∧ i ≠ j := by
      by_contra! h
      exact hr h
    left
    apply Matrix.det_zero_of_row_eq hne
    change simplexRows d (r i) = simplexRows d (r j)
    rw [hij]

private theorem simplexRows_brightness_sum {d : ℕ} (u : E d) :
    (∑ e : Option (Fin d), (1 : ℝ) * |∑ j, simplexRows d e j * u j|) =
      |∑ j, u j| + ∑ j, |u j| := by
  classical
  simp [Fintype.sum_option, simplexRows, ite_mul]

#check Finset.centerMass_mem_convexHull
#check Convex.sum_mem
#check convexHull_min
#check EuclideanSpace.single_apply
#check MeasureTheory.volume_preserving_piFinSuccAbove
#check MeasureTheory.measurePreserving_piFinSuccAbove
#check MeasurableEquiv.piFinSuccAbove
#check MeasureTheory.Measure.prod_apply
#check MeasureTheory.MeasurePreserving.measure_preimage
#check MeasureTheory.MeasurePreserving.measure_image
#check MeasureTheory.ofReal_integral_eq_lintegral_ofReal
#check intervalIntegral.integral_comp_sub_left
#check intervalIntegral.integral_of_le
#check integral_pow
#check measureReal_def
#check MeasureTheory.Measure.real_prod_apply
#check MeasureTheory.Measure.volume_pi
#check MeasureTheory.Measure.pi_of_empty



end Problem
