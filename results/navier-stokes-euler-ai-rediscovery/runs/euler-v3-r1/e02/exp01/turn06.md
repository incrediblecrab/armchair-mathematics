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
  convert R.sub_const (δ ^ r) using 1 <;> first | rfl | ext z <;> simp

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
    innerSL_apply_apply, htr, abs_mul, abs_of_nonneg hr.le, abs_of_nonneg hpos,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  calc
    _ ≤ (r * (‖W x‖ ^ 2 + δ) ^ (r - 1)) * (2 * ((1 + M) * ‖W x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (mul_nonneg hr.le hpos)
    _ = (2 * r * (1 + M)) * ((‖W x‖ ^ 2 + δ) ^ (r - 1) * ‖W x‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (reg_weight hr hr₁ hδ (sq_nonneg _)) (by positivity)

theorem integral_obstruction {r M c : ℝ} {W B : X → X} {A : X → X →L[ℝ] X}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hW : Differentiable ℝ W)
    (hA : ∀ x, ‖A x‖ ≤ M) (htr : ∀ x, fderiv ℝ W x (B x) = A x (W x) - W x)
    (hI : Integrable (fun x => (‖W x‖ ^ 2) ^ r))
    (hibp : ∀ δ > 0, (∫ x, fderiv ℝ (reg r δ W) x (B x)) = -(c * ∫ x, reg r δ W x)) :
    c * (∫ x, (‖W x‖ ^ 2) ^ r) ≤ (2 * r * (1 + M)) * ∫ x, (‖W x‖ ^ 2) ^ r := by
  let H : X → ℝ := fun x => (‖W x‖ ^ 2) ^ r
  let k := 2 * r * (1 + M)
  have hM : 0 ≤ M := (norm_nonneg (A 0)).trans (hA 0)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hH (x : X) : 0 ≤ H x := Real.rpow_nonneg (sq_nonneg _) _
  have bound (δ : ℝ) (hd : 0 < δ) :
      c * (∫ x, reg r δ W x) ≤ k * ∫ x, H x := by
    let T : X → ℝ := fun x => fderiv ℝ (reg r δ W) x (B x)
    have hT : -(∫ x, T x) ≤ ∫ x, k * H x := by
      by_cases ht : Integrable T
      · calc
          _ ≤ ‖∫ x, T x‖ := neg_le_abs _
          _ ≤ ∫ x, ‖T x‖ := norm_integral_le_integral_norm T
          _ ≤ _ := integral_mono ht.norm (hI.const_mul k) fun x =>
            reg_transport_bound hr hr₁ hd (hW x) (hA x) (htr x)
      · rw [integral_undef ht, neg_zero]
        exact integral_nonneg fun x => mul_nonneg hk (hH x)
    change -(∫ x, fderiv ℝ (reg r δ W) x (B x)) ≤ _ at hT
    rwa [hibp δ hd, neg_neg, integral_const_mul] at hT
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpoint (x : X) : Tendsto (fun n => reg r (d n) W x) atTop (𝓝 (H x)) := by
    have hbase : Tendsto (fun n => ‖W x‖ ^ 2 + d n) atTop (𝓝 (‖W x‖ ^ 2 + 0)) :=
      tendsto_const_nhds.add hd0
    have hc := Real.continuous_rpow_const hr.le
    simpa only [reg, H, Function.comp_def, add_zero, Real.zero_rpow hr.ne', sub_zero] using
      (hc.continuousAt.tendsto.comp hbase).sub (hc.continuousAt.tendsto.comp hd0)
  have hC (n : ℕ) : Continuous (reg r (d n) W) :=
    (show Differentiable ℝ (reg r (d n) W) from
      fun x => (reg_hasFDerivAt (hd n) (hW x)).differentiableAt).continuous
  have hlim : Tendsto (fun n => ∫ x, reg r (d n) W x) atTop (𝓝 (∫ x, H x)) := by
    apply tendsto_integral_of_dominated_convergence H
      (fun n => (hC n).aestronglyMeasurable) hI
    · exact fun n => Eventually.of_forall fun x => by
        obtain ⟨hl, hu⟩ := reg_bounds hr hr₁ (hd n) W x
        simpa only [Real.norm_eq_abs, abs_of_nonneg hl] using
          (show |reg r (d n) W x| ≤ H x by rwa [abs_of_nonneg hl])
    · exact Eventually.of_forall hpoint
  exact le_of_tendsto (tendsto_const_nhds.mul hlim)
    (Eventually.of_forall fun n => bound (d n) (hd n))

theorem zero_of_obstruction {r k c : ℝ} {W : X → X} (hr : 0 < r)
    (hW : Continuous W) (hI : Integrable (fun x => (‖W x‖ ^ 2) ^ r)) (hkc : k < c)
    (h : c * (∫ x, (‖W x‖ ^ 2) ^ r) ≤ k * ∫ x, (‖W x‖ ^ 2) ^ r) :
    ∀ x, W x = 0 := by
  let H : X → ℝ := fun x => (‖W x‖ ^ 2) ^ r
  have hpos : 0 ≤ H := fun x => Real.rpow_nonneg (sq_nonneg _) _
  have hc : Continuous H := (Real.continuous_rpow_const hr.le).comp (hW.norm.pow 2)
  have hz : (∫ x, H x) = 0 := by
    by_contra hn
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hkc
      (lt_of_le_of_ne (integral_nonneg hpos) (Ne.symm hn)))
  have heq : H = 0 := (hc.ae_eq_iff_eq volume continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hpos hI).mp hz)
  intro x
  have hx : (‖W x‖ ^ 2) ^ r = 0 := congrFun heq x
  have hx' := ((Real.rpow_eq_zero_iff_of_nonneg (sq_nonneg ‖W x‖)).mp hx).1
  exact norm_eq_zero.mp (by nlinarith only [hx'])

end Shrink
```
