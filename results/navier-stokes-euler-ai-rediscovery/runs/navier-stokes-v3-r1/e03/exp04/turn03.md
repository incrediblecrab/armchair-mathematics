```lean
open Set Filter Topology
namespace Zoom

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem force_spatial_derivative_bound {f : X → ℝ → X} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t → ∀ a : X,
      ‖fderiv ℝ (f · t) x a‖ ≤ C * ‖a‖ := by
  obtain ⟨C, hC⟩ := hf.decay 1 0
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x t ht a
  let S : Set (X × ℝ) := univ ×ˢ Ici 0
  have hm : (x,t) ∈ S := ⟨mem_univ _, ht⟩
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  let D := fderivWithin ℝ (↿f) S (x,t)
  have hD : ‖D‖ ≤ C := by
    have h := hC x t ht
    rw [norm_iteratedFDerivWithin_one _ (hu _ hm)] at h
    simpa [D, S] using h
  have hd : HasFDerivWithinAt (↿f) D S (x,t) :=
    (hf.smooth.differentiableOn (by simp) _ hm).hasFDerivWithinAt
  have hi := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (show HasFDerivAt (fun _ : X => t) (0 : X →L[ℝ] ℝ) x from hasFDerivAt_const ..)
  have hmap : MapsTo (fun z : X => (z,t)) univ S := fun z _ => ⟨mem_univ _, ht⟩
  have hcomp := hd.comp (s := (univ : Set X)) x hi.hasFDerivWithinAt hmap
  have heq : fderiv ℝ (f · t) x =
      D.comp ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)) :=
    (hasFDerivWithinAt_univ.mp hcomp).fderiv
  rw [heq]
  calc
    ‖D (a,0)‖ ≤ ‖D‖ * ‖(a,(0 : ℝ))‖ := D.le_opNorm _
    _ ≤ max C 0 * ‖a‖ := by
      simpa using mul_le_mul_of_nonneg_right (hD.trans (le_max_left C 0)) (norm_nonneg a)

noncomputable def skew (g : X → X) (x a b : X) : ℝ :=
  inner ℝ b (fderiv ℝ g x a) - inner ℝ a (fderiv ℝ g x b)

theorem force_skew_bound {f : X → ℝ → X} (hf : AdmissibleForce f) (a b : X) :
    ∃ M : ℝ, ∀ x t, 0 ≤ t → |skew (f · t) x a b| ≤ M := by
  obtain ⟨C, _, hC⟩ := force_spatial_derivative_bound hf
  refine ⟨‖b‖ * (C * ‖a‖) + ‖a‖ * (C * ‖b‖), ?_⟩
  intro x t ht
  apply (abs_sub _ _).trans
  exact add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC x t ht a) (norm_nonneg b)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC x t ht b) (norm_nonneg a)))

#check abs_sub
#check norm_sub_le
#check abs_sub_le
#check hasFDerivAt_const
#check hasFDerivWithinAt_univ
#check Filter.Tendsto.congr'
#check Filter.Tendsto.eventually_const_lt
#check tendsto_atTop_add_const_right
#check Metric.tendsto_atTop
#check Real.tendsto_natCast_atTop_atTop
#check Bornology.IsBounded.bddAbove
end Zoom
```
