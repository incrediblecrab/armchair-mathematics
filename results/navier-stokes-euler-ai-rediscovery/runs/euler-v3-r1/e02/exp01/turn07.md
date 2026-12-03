```lean
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace Shrink
abbrev X := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable abbrev e (i : Fin 3) : X := basis i

theorem eval_components (L : X →L[ℝ] ℝ) (z : X) :
    ∑ i, z i * L (e i) = L z := by
  have H := congrArg (fun y : X => L y) (basis.sum_repr z)
  simpa only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr, basis, e] using H

theorem div_components (B : X → X) (x : X) :
    divR B x = ∑ i, (fderiv ℝ B x (e i)) i := by
  have hcoord (z : X) (i : Fin 3) : basis.toBasis.repr z i = z i := by
    have H : basis.toBasis.equivFun z i = z i := by
      rw [OrthonormalBasis.coe_toBasis_repr]
      exact EuclideanSpace.basisFun_repr (Fin 3) ℝ z i
    simpa only [Module.Basis.equivFun_apply] using H
  unfold divR
  rw [LinearMap.trace_eq_matrix_trace ℝ basis.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, hcoord,
    OrthonormalBasis.coe_toBasis]
  rfl

theorem transport_ibp {B : X → X} {F : X → ℝ}
    (hB : Differentiable ℝ B) (hF : Differentiable ℝ F)
    (h₁ : ∀ i, Integrable (fun x => (fderiv ℝ B x (e i)) i * F x))
    (h₂ : ∀ i, Integrable (fun x => B x i * fderiv ℝ F x (e i)))
    (h₃ : ∀ i : Fin 3, Integrable (fun x => B x i * F x)) :
    (∫ x, fderiv ℝ F x (B x)) = -(∫ x, divR B x * F x) := by
  have hf (i : Fin 3) (x : X) :
      HasFDerivAt (fun y => B y i) ((EuclideanSpace.proj i).comp (fderiv ℝ B x)) x := by
    let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
    exact L.hasFDerivAt.comp x (hB x).hasFDerivAt
  have hd (i : Fin 3) (x : X) :
      fderiv ℝ (fun y => B y i) x (e i) = (fderiv ℝ B x (e i)) i := by
    rw [(hf i x).fderiv]
    rfl
  have H (i : Fin 3) :
      (∫ x, B x i * fderiv ℝ F x (e i)) = -(∫ x, (fderiv ℝ B x (e i)) i * F x) := by
    simpa only [hd] using
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := volume) (f := fun x => B x i) (g := F) (v := e i)
        (by simpa only [hd] using h₁ i) (h₂ i) (h₃ i)
        (fun x _ => (hf i x).differentiableAt) (fun x _ => hF x)
  calc
    (∫ x, fderiv ℝ F x (B x))
        = ∫ x, ∑ i, B x i * fderiv ℝ F x (e i) :=
      integral_congr_ae (Eventually.of_forall fun x => (eval_components _ _).symm)
    _ = ∑ i, ∫ x, B x i * fderiv ℝ F x (e i) :=
      integral_finsetSum _ (fun i _ => h₂ i)
    _ = -(∑ i, ∫ x, (fderiv ℝ B x (e i)) i * F x) := by
      simp only [H, Finset.sum_neg_distrib]
    _ = -(∫ x, ∑ i, (fderiv ℝ B x (e i)) i * F x) := by
      rw [integral_finsetSum _ (fun i _ => h₁ i)]
    _ = _ := by simp only [div_components, Finset.sum_mul]

def Rapid {E : Type*} [NormedAddCommGroup E] (W : X → E) : Prop :=
  ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖W x‖ ≤ C / (1 + ‖x‖) ^ K

theorem Rapid.weighted_rpow {E : Type*} [NormedAddCommGroup E] {W : X → E}
    (hw : Rapid W) (hc : Continuous W) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x => (1 + ‖x‖) * ‖W x‖ ^ p) := by
  let K := 5 / p
  have hK : K * p = 5 := div_mul_cancel₀ _ hp.ne'
  obtain ⟨C, hC⟩ := hw K
  have hC₀ : 0 ≤ C := (norm_nonneg (W 0)).trans (by simpa using hC 0)
  have hweight : Integrable (fun x : X => (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num [X, finrank_euclideanSpace])
  apply (hweight.const_mul (C ^ p)).mono'
    (((continuous_const.add continuous_norm).mul
      ((Real.continuous_rpow_const hp.le).comp hc.norm)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  let w := 1 + ‖x‖
  have hw₀ : 0 < w := by dsimp [w]; positivity
  change ‖w * ‖W x‖ ^ p‖ ≤ C ^ p * w ^ (-(4 : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw₀.le (Real.rpow_nonneg (norm_nonneg _) _))]
  calc
    w * ‖W x‖ ^ p ≤ w * (C / w ^ K) ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hC x) hp.le) hw₀.le
    _ = w * (C ^ p / w ^ (5 : ℝ)) := by
      rw [Real.div_rpow hC₀ (Real.rpow_nonneg hw₀.le _), ← Real.rpow_mul hw₀.le, hK]
    _ = C ^ p * w ^ (-(4 : ℝ)) := by
      rw [Real.rpow_neg hw₀.le, show (5 : ℝ) = (4 : ℝ) + 1 by norm_num,
        Real.rpow_add hw₀, Real.rpow_one]
      field_simp [hw₀.ne', (Real.rpow_pos_of_pos hw₀ 4).ne']

#check Continuous.clm_apply
#check norm_iteratedFDeriv_fderiv
#check norm_iteratedFDeriv_fderiv_right
#check norm_fderiv_fderiv
#check ContDiffAt.isSymmSndFDerivAt
#check IsSymmSndFDerivAt.eq
#check ContinuousLinearMap.apply
#check EuclideanSpace.norm_le_pi_norm_mul
#check PiLp.norm_le_of_forall_le
#check MeasureTheory.Integrable.bdd_mul
end Shrink
```
