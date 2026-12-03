```lean
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace Shrink
abbrev X := EuclideanSpace ℝ (Fin 3)

noncomputable def reg (r δ : ℝ) (W : X → X) (x : X) : ℝ :=
  (‖W x‖ ^ 2 + δ) ^ r - δ ^ r

theorem reg_bounds {r δ : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hδ : 0 < δ)
    (W : X → X) (x : X) :
    0 ≤ reg r δ W x ∧ reg r δ W x ≤ (‖W x‖ ^ 2) ^ r := by
  unfold reg
  constructor
  · exact sub_nonneg.mpr (Real.rpow_le_rpow hδ.le (by nlinarith [sq_nonneg ‖W x‖]) hr.le)
  · linarith [Real.rpow_add_le_add_rpow (sq_nonneg ‖W x‖) hδ.le hr.le hr₁]

theorem reg_weight {r δ s : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hδ : 0 < δ)
    (hs : 0 ≤ s) : (s + δ) ^ (r - 1) * s ≤ s ^ r := by
  rcases hs.eq_or_lt with h | h
  · subst s
    simp [Real.zero_rpow hr.ne']
  · calc
      (s + δ) ^ (r - 1) * s ≤ s ^ (r - 1) * s :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos h (by linarith) (by linarith)) hs
      _ = s ^ r := by
        conv_lhs => rhs; rw [← Real.rpow_one s]
        rw [← Real.rpow_add h]
        congr 1
        ring

theorem reg_hasFDerivAt {r δ : ℝ} (hδ : 0 < δ) {W : X → X} {x : X}
    (hW : DifferentiableAt ℝ W x) :
    HasFDerivAt (reg r δ W)
      ((r * (‖W x‖ ^ 2 + δ) ^ (r - 1)) •
        ((2 : ℝ) • ((innerSL ℝ (W x)).comp (fderiv ℝ W x)))) x := by
  have H := hW.hasFDerivAt.norm_sq.add_const δ
  have R := (Real.hasDerivAt_rpow_const (p := r)
    (Or.inl (show ‖W x‖ ^ 2 + δ ≠ 0 by positivity))).comp_hasFDerivAt x H
  convert R.sub_const (δ ^ r) using 1 <;> first | rfl | ext z <;> simp [reg, Function.comp_def]

set_option maxHeartbeats 800000 in
theorem reg_transport_bound {r δ M : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hδ : 0 < δ)
    {W : X → X} {x B : X} {A : X →L[ℝ] X} (hW : DifferentiableAt ℝ W x)
    (hA : ‖A‖ ≤ M) (htr : fderiv ℝ W x B = A (W x) - W x) :
    |fderiv ℝ (reg r δ W) x B| ≤ (2 * r * (1 + M)) * (‖W x‖ ^ 2) ^ r := by
  have hM : 0 ≤ M := (norm_nonneg A).trans hA
  have hOp : ‖A (W x)‖ ≤ M * ‖W x‖ :=
    (A.le_opNorm (W x)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg (W x)))
  have h1 : ‖A (W x) - W x‖ ≤ (1 + M) * ‖W x‖ := by
    linarith only [norm_sub_le (A (W x)) (W x), hOp]
  have h2 : abs (Inner.inner ℝ (W x) (A (W x) - W x)) ≤ (1 + M) * ‖W x‖ ^ 2 := by
    calc
      _ ≤ ‖W x‖ * ‖A (W x) - W x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖W x‖ * ((1 + M) * ‖W x‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring
  have hpos : 0 ≤ (‖W x‖ ^ 2 + δ) ^ (r - 1) := Real.rpow_nonneg (by positivity) _
  rw [(reg_hasFDerivAt (r := r) hδ hW).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, htr, abs_mul, abs_of_nonneg hr.le, abs_of_nonneg hpos, abs_ofNat]
  calc
    _ ≤ (r * (‖W x‖ ^ 2 + δ) ^ (r - 1)) * (2 * ((1 + M) * ‖W x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (mul_nonneg hr.le hpos)
    _ = (2 * r * (1 + M)) * ((‖W x‖ ^ 2 + δ) ^ (r - 1) * ‖W x‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (reg_weight hr hr₁ hδ (sq_nonneg _)) (by positivity)

#check Module.Basis.equivFun_apply
#check Real.continuous_rpow_const
#check MeasureTheory.integral_eq_zero_iff_of_nonneg
#check MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
#check integral_neg
#check integral_const_mul
#check ge_of_tendsto
#check le_of_tendsto
#check Real.rpow_eq_zero_iff_of_nonneg
#check norm_iteratedFDeriv_one
end Shrink
```
