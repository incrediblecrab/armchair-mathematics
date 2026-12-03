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



end Problem
