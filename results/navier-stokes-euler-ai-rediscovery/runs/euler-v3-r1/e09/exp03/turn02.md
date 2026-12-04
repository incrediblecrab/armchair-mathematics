```lean
open MeasureTheory Set
open scoped ContDiff

namespace EnergyFlux
abbrev X := EuclideanSpace ℝ (Fin 3)

theorem slice_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X × ℝ → F} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun x => f (x,t)) :=
  contDiffOn_univ.mp (hf.comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun x _ => ⟨mem_univ _, ht⟩))

theorem stress_bound {u : X → X} {φ : X → X} {K : ℝ}
    (hu : MemLp (fun x => ‖u x‖) 2) (hK : 0 ≤ K)
    (hb : ∀ x, ‖fderiv ℝ φ x‖ ≤ K) :
    |∫ x, Inner.inner ℝ (u x) (fderiv ℝ φ x (u x))| ≤
      K * ∫ x, ‖u x‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (hi.const_mul K) ?_)
  apply Filter.Eventually.of_forall
  intro x
  calc
    _ ≤ ‖u x‖ * ‖fderiv ℝ φ x (u x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u x‖ * (K * ‖u x‖) := by
      gcongr
      exact ((fderiv ℝ φ x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
    _ = _ := by ring

theorem div_diag (u : X → X) (x : X) :
    divR u x = ∑ i : Fin 3, (fderiv ℝ u x (EuclideanSpace.basisFun (Fin 3) ℝ i)) i := by
  change LinearMap.trace ℝ X ((fderiv ℝ u x) : X →ₗ[ℝ] X) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

theorem div_smul_at {b : X → ℝ} {u : X → X} {x : X}
    (hb : DifferentiableAt ℝ b x) (hu : DifferentiableAt ℝ u x) :
    divR (fun y => b y • u y) x = fderiv ℝ b x (u x) + b x * divR u x := by
  unfold divR
  rw [(hb.hasFDerivAt.smul hu.hasFDerivAt).fderiv]
  simp [ContinuousLinearMap.coe_add, ContinuousLinearMap.coe_smul, add_comm]

#check LinearMap.trace_smulRight
#check ContinuousLinearMap.trace
#check DifferentiableAt.hasGradientAt
#check HasGradientAt.hasFDerivAt
#check inner_gradient_left
#check inner_gradient_right
#check integral_add_right_eq_self
#check integrable_comp_add_right
#check integrable_comp_add_right_iff
#check integrable_prod_iff
#check MeasurePreserving.integrable_comp_emb
#check MeasurePreserving.integral_comp
#check measurePreserving_add_right
#check MeasurableEquiv.addRight
#check ContinuousOn.continuousOn_parametric_integral_of_continuous
#check hasDerivAt_integral_of_dominated_loc_of_deriv_le
#check ContDiffOn.continuousOn_fderivWithin
#check UniqueDiffOn.prod
#check ContinuousLinearMap.fst
#check Measure.prod_restrict
#check Measure.restrict_prod_eq_prod_univ
#check integral_indicator
#check setIntegral_eq_integral_of_forall_compl_eq_zero

section
variable (f g : X → ℝ) (e : X)
set_option maxHeartbeats 600000 in
#find (∫ x : X, fderiv ℝ f x e) = 0
set_option maxHeartbeats 600000 in
#find (∫ x : X, fderiv ℝ f x e * g x) = - ∫ x : X, _
set_option maxHeartbeats 600000 in
#find (∫ x : X, f x * fderiv ℝ g x e) = - ∫ x : X, _
end
end EnergyFlux
```
