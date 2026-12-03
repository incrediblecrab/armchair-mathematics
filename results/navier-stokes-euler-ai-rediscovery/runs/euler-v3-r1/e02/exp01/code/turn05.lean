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
      HasFDerivAt (fun y => B y i) ((EuclideanSpace.proj i).comp (fderiv ℝ B x)) x :=
    (EuclideanSpace.proj i).hasFDerivAt.comp x (hB x).hasFDerivAt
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

theorem admissible_derivative_bounded {U : X → X} (h : AdmissibleInit U) :
    ∃ M : ℝ, ∀ x, ‖fderiv ℝ U x‖ ≤ M := by
  obtain ⟨M, hM⟩ := h.rapid_decay 1 0
  exact ⟨M, fun x => by simpa only [norm_iteratedFDeriv_one, Real.rpow_zero, div_one] using hM x⟩

#check LinearMap.trace_id
#check LinearMap.trace_smul
#check LinearMap.trace_add
#check Real.rpow_neg
#check Real.rpow_natCast
#check Continuous.rpow_const
#check norm_integral_le_integral_norm
#check integral_mono
#check Integrable.mono'
#check PiLp.norm_apply_le
#check EuclideanSpace.norm_single
#check ContDiff.continuous_fderiv
#check ContDiff.fderiv_right
#check ContinuousLinearMap.continuous₂
end Shrink



end Problem
