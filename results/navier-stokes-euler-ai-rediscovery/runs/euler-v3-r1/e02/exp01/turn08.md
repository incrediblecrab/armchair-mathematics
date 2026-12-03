```lean
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace Shrink
abbrev X := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable abbrev e (i : Fin 3) : X := basis i

noncomputable def reg (r δ : ℝ) (W : X → X) (x : X) : ℝ :=
  (‖W x‖ ^ 2 + δ) ^ r - δ ^ r

theorem reg_bounds {r δ : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hδ : 0 < δ)
    (W : X → X) (x : X) :
    0 ≤ reg r δ W x ∧ reg r δ W x ≤ (‖W x‖ ^ 2) ^ r := by
  unfold reg
  constructor
  · exact sub_nonneg.mpr (Real.rpow_le_rpow hδ.le (by nlinarith [sq_nonneg ‖W x‖]) hr.le)
  · linarith [Real.rpow_add_le_add_rpow (sq_nonneg ‖W x‖) hδ.le hr.le hr₁]

theorem reg_hasFDerivAt {r δ : ℝ} (hδ : 0 < δ) {W : X → X} {x : X}
    (hW : DifferentiableAt ℝ W x) :
    HasFDerivAt (reg r δ W)
      ((r * (‖W x‖ ^ 2 + δ) ^ (r - 1)) •
        ((2 : ℝ) • ((innerSL ℝ (W x)).comp (fderiv ℝ W x)))) x := by
  have H := hW.hasFDerivAt.norm_sq.add_const δ
  have R := (Real.hasDerivAt_rpow_const (p := r)
    (Or.inl (show ‖W x‖ ^ 2 + δ ≠ 0 by positivity))).comp_hasFDerivAt x H
  convert R.sub_const (δ ^ r) using 1 <;> first | rfl | ext z <;> simp

theorem growth_product {f g H : X → ℝ} {K D : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfK : ∀ x, ‖f x‖ ≤ K * (1 + ‖x‖)) (hgD : ∀ x, ‖g x‖ ≤ D * H x)
    (hi : Integrable (fun x => (1 + ‖x‖) * H x)) :
    Integrable (fun x => f x * g x) := by
  apply (hi.const_mul (K * D)).mono' (hf.mul hg).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [norm_mul]
  calc
    _ ≤ (K * (1 + ‖x‖)) * (D * H x) :=
      mul_le_mul (hfK x) (hgD x) (norm_nonneg _) ((norm_nonneg _).trans (hfK x))
    _ = _ := by ring

theorem reg_deriv_formula {r δ : ℝ} {W : X → X} (hd : 0 < δ)
    (hW : Differentiable ℝ W) (x v : X) :
    fderiv ℝ (reg r δ W) x v = (r * (‖W x‖ ^ 2 + δ) ^ (r - 1)) *
      (2 * Inner.inner ℝ (W x) (fderiv ℝ W x v)) := by
  rw [(reg_hasFDerivAt (r := r) hd (hW x)).fderiv]
  rfl

theorem reg_deriv_majorant {r δ J : ℝ} {W : X → X}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hd : 0 < δ) (hW : Differentiable ℝ W)
    (hJ : ∀ x, ‖fderiv ℝ W x‖ ≤ J) (x v : X) :
    ‖fderiv ℝ (reg r δ W) x v‖ ≤ (2 * r * δ ^ (r - 1) * J * ‖v‖) * ‖W x‖ := by
  have hw : 0 ≤ (‖W x‖ ^ 2 + δ) ^ (r - 1) := Real.rpow_nonneg (by positivity) _
  have hw' : (‖W x‖ ^ 2 + δ) ^ (r - 1) ≤ δ ^ (r - 1) :=
    Real.rpow_le_rpow_of_nonpos hd (by nlinarith [sq_nonneg ‖W x‖]) (by linarith)
  have hv := ((fderiv ℝ W x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hJ x) (norm_nonneg v))
  rw [reg_deriv_formula hd hW, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg hr.le, abs_of_nonneg hw, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  calc
    _ ≤ (r * δ ^ (r - 1)) * (2 * (‖W x‖ * (J * ‖v‖))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hw' hr.le)
        (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (by norm_num))
        (by positivity) (mul_nonneg hr.le (Real.rpow_nonneg hd.le _))
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem reg_ibp_inputs {r δ J K L : ℝ} {W B : X → X}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hd : 0 < δ) (hW : ContDiff ℝ 1 W) (hB : ContDiff ℝ 1 B)
    (hJ : ∀ x, ‖fderiv ℝ W x‖ ≤ J)
    (hK : ∀ x, ‖B x‖ ≤ K * (1 + ‖x‖)) (hL : ∀ x, ‖fderiv ℝ B x‖ ≤ L)
    (hi : Integrable (fun x => (1 + ‖x‖) * (‖W x‖ ^ 2) ^ r))
    (hi' : Integrable (fun x => (1 + ‖x‖) * ‖W x‖)) :
    (∀ i, Integrable (fun x => (fderiv ℝ B x (e i)) i * reg r δ W x)) ∧
    (∀ i, Integrable (fun x => B x i * fderiv ℝ (reg r δ W) x (e i))) ∧
    (∀ i : Fin 3, Integrable (fun x => B x i * reg r δ W x)) := by
  have hw := hW.differentiable (by norm_num)
  have hf : Continuous (reg r δ W) :=
    (show Differentiable ℝ (reg r δ W) from fun x => (reg_hasFDerivAt hd (hw x)).differentiableAt).continuous
  have hc (i : Fin 3) : Continuous (fun x => B x i) :=
    (EuclideanSpace.proj i : X →L[ℝ] ℝ).continuous.comp hB.continuous
  have hk (i : Fin 3) (x : X) : ‖B x i‖ ≤ K * (1 + ‖x‖) :=
    (PiLp.norm_apply_le (B x) i).trans (hK x)
  have hreg (x : X) : ‖reg r δ W x‖ ≤ 1 * (‖W x‖ ^ 2) ^ r := by
    obtain ⟨hl,hu⟩ := reg_bounds hr hr₁ hd W x
    rwa [Real.norm_eq_abs, abs_of_nonneg hl, one_mul]
  refine ⟨fun i => ?_, fun i => ?_, fun i => growth_product (hc i) hf (hk i) hreg hi⟩
  · have hcont : Continuous fun x => (fderiv ℝ B x (e i)) i :=
      (EuclideanSpace.proj i : X →L[ℝ] ℝ).continuous.comp
        ((hB.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    apply growth_product (K := L * ‖e i‖) hcont hf _ hreg hi
    intro x
    calc
      _ ≤ ‖fderiv ℝ B x (e i)‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖fderiv ℝ B x‖ * ‖e i‖ := (fderiv ℝ B x).le_opNorm _
      _ ≤ L * ‖e i‖ := mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _)
      _ ≤ _ := le_mul_of_one_le_right
        (mul_nonneg ((norm_nonneg _).trans (hL x)) (norm_nonneg _)) (by simp)
  · have hcont : Continuous (fun x => fderiv ℝ (reg r δ W) x (e i)) := by
      simp only [reg_deriv_formula hd hw]
      have hpow := (((hW.continuous.norm.pow 2).add (continuous_const (y := δ))).rpow_const
        (p := r - 1) (fun x => Or.inl (by dsimp; positivity)))
      have hdw := (hW.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := e i))
      exact (continuous_const.mul hpow).mul (continuous_const.mul (hW.continuous.inner ℝ hdw))
    exact growth_product (hc i) hcont (hk i)
      (fun x => reg_deriv_majorant hr hr₁ hd hw hJ x (e i)) hi'

end Shrink
```
