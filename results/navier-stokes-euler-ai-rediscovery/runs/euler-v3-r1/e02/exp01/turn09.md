```lean
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace Shrink
abbrev X := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable abbrev e (i : Fin 3) : X := basis i
noncomputable abbrev entry (i j : Fin 3) : (X →L[ℝ] X) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ X (e j))

noncomputable def curlOp : (X →L[ℝ] X) →L[ℝ] X :=
  (entry 2 1 - entry 1 2).smulRight (e 0) +
  (entry 0 2 - entry 2 0).smulRight (e 1) +
  (entry 1 0 - entry 0 1).smulRight (e 2)

theorem curlOp_apply (A : X →L[ℝ] X) :
    curlOp A = ((A (e 1)) 2 - (A (e 2)) 1) • e 0 +
      ((A (e 2)) 0 - (A (e 0)) 2) • e 1 +
      ((A (e 0)) 1 - (A (e 1)) 0) • e 2 := rfl

theorem decompose (z : X) : z 0 • e 0 + z 1 • e 1 + z 2 • e 2 = z := by
  simpa only [Fin.sum_univ_three, EuclideanSpace.basisFun_repr, basis, e, add_assoc]
    using basis.sum_repr z

theorem apply_coord (A : X →L[ℝ] X) (v : X) (i : Fin 3) :
    (A v) i = v 0 * (A (e 0)) i + v 1 * (A (e 1)) i + v 2 * (A (e 2)) i := by
  conv_lhs => arg 1; rw [← decompose v]
  simp [map_add, map_smul]

set_option maxHeartbeats 800000 in
theorem curl_square (A : X →L[ℝ] X) (ht : (A (e 0)) 0 + (A (e 1)) 1 + (A (e 2)) 2 = 0) :
    curlOp (A.comp A) = -A (curlOp A) := by
  rw [curlOp_apply, curlOp_apply]
  simp only [map_add, map_smul, ContinuousLinearMap.comp_apply]
  ext i
  fin_cases i <;>
    simp [e, basis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply,
      apply_coord A (A (EuclideanSpace.single _ 1))] <;> first | ring | linear_combination
        ((A (EuclideanSpace.single 1 1)) 2 - (A (EuclideanSpace.single 2 1)) 1) * ht
      | linear_combination
        ((A (EuclideanSpace.single 2 1)) 0 - (A (EuclideanSpace.single 0 1)) 2) * ht
      | linear_combination
        ((A (EuclideanSpace.single 0 1)) 1 - (A (EuclideanSpace.single 1 1)) 0) * ht

noncomputable def vort (U : X → X) : X → X := fun x => curlOp (fderiv ℝ U x)

theorem vort_cinf {U : X → X} (h : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (vort U) :=
  curlOp.contDiff.comp (h.fderiv_right (by simp))

theorem vort_deriv {U : X → X} (h : ContDiff ℝ ∞ U) (x v : X) :
    fderiv ℝ (vort U) x v = curlOp (fderiv ℝ (fderiv ℝ U) x v) := by
  have H : ContDiff ℝ ∞ (fderiv ℝ U) := h.fderiv_right (by simp)
  have D := curlOp.hasFDerivAt.comp x ((H.differentiable (by simp) x).hasFDerivAt)
  exact congrArg (fun L : X →L[ℝ] X => L v) D.fderiv

theorem vort_decay {U : X → X} (h : AdmissibleInit U) (K : ℝ) :
    ∃ C : ℝ, ∀ x, ‖vort U x‖ ≤ C / (1 + ‖x‖) ^ K := by
  obtain ⟨C, hC⟩ := h.rapid_decay 1 K
  refine ⟨‖curlOp‖ * C, fun x => ?_⟩
  have hx := hC x
  rw [norm_iteratedFDeriv_one] at hx
  calc
    _ ≤ ‖curlOp‖ * ‖fderiv ℝ U x‖ := curlOp.le_opNorm _
    _ ≤ _ := by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hx (norm_nonneg curlOp)

#check HasFDerivAt.clm_apply
#check InnerProductSpace.toDual
#check gradient
#check fderiv_gradient
#check inner_gradient_left
#check HasFDerivAt.const_smul
#check ContinuousLinearMap.opNorm_comp_le
#check EuclideanSpace.single_apply
#check PiLp.add_apply
#check PiLp.smul_apply
end Shrink
```
