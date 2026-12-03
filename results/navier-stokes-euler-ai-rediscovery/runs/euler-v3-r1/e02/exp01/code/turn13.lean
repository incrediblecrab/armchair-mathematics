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
noncomputable def vort (U : X → X) : X → X := fun x => curlOp (fderiv ℝ U x)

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

theorem curl_zero_symm {A : X →L[ℝ] X} (h : curlOp A = 0) (i j : Fin 3) :
    (A (e i)) j = (A (e j)) i := by
  have h' (k : Fin 3) := congrArg (fun z : X => z k) h
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  change (((A (e 1)) 2 - (A (e 2)) 1) • e 0 + ((A (e 2)) 0 - (A (e 0)) 2) • e 1
    + ((A (e 0)) 1 - (A (e 1)) 0) • e 2) _ = (0 : X) _ at h0 h1 h2
  simp [e, basis, EuclideanSpace.basisFun_apply] at h0 h1 h2
  fin_cases i <;> fin_cases j <;> simp only [e, basis, EuclideanSpace.basisFun_apply] <;> grind

noncomputable abbrev trOp : (X →L[ℝ] X) →L[ℝ] ℝ := entry 0 0 + entry 1 1 + entry 2 2
noncomputable abbrev col (i : Fin 3) : (X →L[ℝ] X) →L[ℝ] X :=
  ContinuousLinearMap.apply ℝ X (e i)

theorem div_col {U : X → X} (h : AdmissibleInit U) (i : Fin 3) (x : X) :
    divR (col i ∘ fderiv ℝ U) x = 0 := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ U) := h.cinf.fderiv_right (by simp)
  have D := (hD.differentiable (by simp) x).hasFDerivAt
  have ht : trOp ∘ fderiv ℝ U = fun _ => 0 := by
    funext y
    simpa only [div_components, Fin.sum_univ_three, add_assoc] using h.solenoidal y
  have Dt := trOp.hasFDerivAt.comp x D
  rw [ht] at Dt
  have Z := Dt.unique (hasFDerivAt_const 0 x)
  have H := congrArg (fun L : X →L[ℝ] ℝ => L (e i)) Z
  change (fderiv ℝ (fderiv ℝ U) x (e i) (e 0)) 0 +
    (fderiv ℝ (fderiv ℝ U) x (e i) (e 1)) 1 +
    (fderiv ℝ (fderiv ℝ U) x (e i) (e 2)) 2 = 0 at H
  have s := h.cinf.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  rw [div_components, Fin.sum_univ_three, ((col i).hasFDerivAt.comp x D).fderiv]
  change (fderiv ℝ (fderiv ℝ U) x (e 0) (e i)) 0 +
    ((fderiv ℝ (fderiv ℝ U) x (e 1) (e i)) 1 +
     (fderiv ℝ (fderiv ℝ U) x (e 2) (e i)) 2) = 0
  rwa [s.eq (e 0) (e i), s.eq (e 1) (e i), s.eq (e 2) (e i), ← add_assoc]

theorem symmetric_eval {A : X →L[ℝ] X} (h : curlOp A = 0) (i : Fin 3) :
    (A (A (e i))) i = ‖A (e i)‖ ^ 2 := by
  let v := A (e i)
  have H := congrArg (fun z : X => (A z) i) (basis.sum_repr v)
  have S : (A v) i = ∑ j, v j * (A (e j)) i := by
    simpa only [map_sum, map_smul, PiLp.sum_apply, PiLp.smul_apply, smul_eq_mul,
      basis, e, EuclideanSpace.basisFun_repr] using H.symm
  change (A v) i = ‖v‖ ^ 2
  rw [S]
  simp only [curl_zero_symm h _ i]
  exact_mod_cast (show ∑ j, v j * v j = ‖v‖ ^ 2 by
    simpa [real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      using (real_inner_self_eq_norm_sq v))

theorem transport_ibp {B : X → X} {F : X → ℝ}
    (hB : Differentiable ℝ B) (hF : Differentiable ℝ F)
    (h₁ : ∀ i, Integrable (fun x => (fderiv ℝ B x (e i)) i * F x))
    (h₂ : ∀ i, Integrable (fun x => B x i * fderiv ℝ F x (e i)))
    (h₃ : ∀ i : Fin 3, Integrable (fun x => B x i * F x)) :
    (∫ x, fderiv ℝ F x (B x)) = -(∫ x, divR B x * F x) := by sorry

theorem eval_memLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : X → E}
    (hg : Continuous g) (hm : MemLp g 2) : MemLp (L ∘ g) 2 :=
  hm.of_le_mul (L.continuous.comp hg).aestronglyMeasurable
    (Eventually.of_forall fun x => L.le_opNorm (g x))

theorem col_zero {U : X → X} (h : AdmissibleInit U) (hv : ∀ x, vort U x = 0)
    (i : Fin 3) : ∀ x, col i (fderiv ℝ U x) = 0 := by
  let F : X → ℝ := (EuclideanSpace.proj i : X →L[ℝ] ℝ) ∘ U
  let B : X → X := col i ∘ fderiv ℝ U
  have hD : ContDiff ℝ ∞ (fderiv ℝ U) := h.cinf.fderiv_right (by simp)
  have hT : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ U)) := hD.fderiv_right (by simp)
  have hB : ContDiff ℝ ∞ B := (col i).contDiff.comp hD
  have hF : ContDiff ℝ ∞ F := (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp h.cinf
  have hfm : MemLp F 2 :=
    h.velocity_norm_memLp_two.of_le hF.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [F] using PiLp.norm_apply_le (U x) i)
  have hmD : MemLp (fderiv ℝ U) 2 := (h.deriv_memLp_two 1).of_le
    hD.continuous.aestronglyMeasurable (Eventually.of_forall fun x => (norm_iteratedFDeriv_one U).ge)
  have hmT : MemLp (fderiv ℝ (fderiv ℝ U)) 2 := (h.deriv_memLp_two 2).of_le
    hT.continuous.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ U), norm_iteratedFDeriv_fderiv])
  have hmB : MemLp B 2 := eval_memLp _ hD.continuous hmD
  have hdF (x : X) : fderiv ℝ F x =
      (EuclideanSpace.proj i).comp (fderiv ℝ U x) :=
    ((EuclideanSpace.proj i : X →L[ℝ] ℝ).hasFDerivAt.comp x
      (h.cinf.differentiable (by simp) x).hasFDerivAt).fderiv
  have hdB (x : X) : fderiv ℝ B x =
      (col i).comp (fderiv ℝ (fderiv ℝ U) x) :=
    ((col i).hasFDerivAt.comp x (hD.differentiable (by simp) x).hasFDerivAt).fderiv
  have H := transport_ibp (hB.differentiable (by simp)) (hF.differentiable (by simp))
    (fun j => by
      simp only [hdB]
      let L : (X →L[ℝ] X →L[ℝ] X) →L[ℝ] ℝ :=
        (entry j i).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] X) (e j))
      exact (eval_memLp L hT.continuous hmT).integrable_mul hfm)
    (fun j => by
      simp only [hdF]
      exact (eval_memLp (EuclideanSpace.proj j) hB.continuous hmB).integrable_mul
        (eval_memLp (entry i j) hD.continuous hmD))
    (fun j => (eval_memLp (EuclideanSpace.proj j) hB.continuous hmB).integrable_mul hfm)
  have hfB (x : X) : fderiv ℝ F x (B x) = ‖B x‖ ^ 2 := by
    rw [hdF]
    exact symmetric_eval (hv x) i
  simp only [hfB, B, div_col h, zero_mul, integral_zero, neg_zero] at H
  have hI := (memLp_two_iff_integrable_sq_norm hB.continuous.aestronglyMeasurable).mp hmB
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖B x‖) hI).mp H
  have heq := ((hB.continuous.norm.pow 2).ae_eq_iff_eq volume continuous_zero).mp hz
  intro x
  have hx : ‖B x‖ ^ 2 = 0 := congrFun heq x
  exact norm_eq_zero.mp (by nlinarith only [hx])

#check hasFDerivAt_const
#check PiLp.sum_apply
#check EuclideanSpace.norm_sq_eq
#check EuclideanSpace.real_norm_sq_eq
#check EuclideanSpace.inner_eq_star_dotProduct
#check MeasureTheory.memLp_const_iff
#check MeasureTheory.memLp_const_iff_of_ne_zero
end Shrink



end Problem
