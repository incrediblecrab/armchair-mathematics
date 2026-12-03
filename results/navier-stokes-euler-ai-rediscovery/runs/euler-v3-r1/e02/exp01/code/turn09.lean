import Mathlib

namespace Problem

open ContDiff Set MeasureTheory

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  cinf : ContDiff ℝ ∞ u₀
  solenoidal : ∀ x, divR u₀ x = 0
  rapid_decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure EulerGlobalSol
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      -gradient (p · t) x
  incompressible : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  init : ∀ x, v x 0 = u₀ x
  v_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  p_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    AdmissibleInit u₀ → ∃ v p, EulerGlobalSol u₀ v p


-- from e01/library/l00
theorem AdmissibleInit.deriv_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (iteratedFDeriv ℝ m u₀) 2 := by
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hf := ContDiff.continuous_iteratedFDeriv hm h.cinf
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  obtain ⟨C, hC⟩ := h.rapid_decay m 2
  have hw : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace])
  apply (hw.const_mul (C ^ 2)).mono' (hf.norm.pow 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have h₂ : (1 + ‖x‖) ^ (2 : ℝ) = (1 + ‖x‖) ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 2
  have h₄ : (1 + ‖x‖) ^ (4 : ℝ) = (1 + ‖x‖) ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 4
  have hb := hC x
  rw [h₂] at hb
  change ‖‖iteratedFDeriv ℝ m u₀ x‖ ^ 2‖ ≤ C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity), h₄]
  calc
    ‖iteratedFDeriv ℝ m u₀ x‖ ^ 2 ≤ (C / (1 + ‖x‖) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := by rw [div_pow, ← pow_mul, div_eq_mul_inv]

-- from e01/library/l01
theorem AdmissibleInit.deriv_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (fun x => ‖iteratedFDeriv ℝ m u₀ x‖) 2 :=
  (h.deriv_memLp_two m).norm

-- from e01/library/l02
theorem AdmissibleInit.velocity_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : MemLp (fun x => ‖u₀ x‖) 2 := by
  simpa only [norm_iteratedFDeriv_zero] using h.deriv_norm_memLp_two 0

-- from e01/library/l03
theorem AdmissibleInit.energy_integrable
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : Integrable (fun x => ‖u₀ x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq h.cinf.continuous.norm.aestronglyMeasurable).1
    h.velocity_norm_memLp_two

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



end Problem
