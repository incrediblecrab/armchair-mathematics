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
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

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

theorem Rapid.bounded {E : Type*} [NormedAddCommGroup E] {W : X → E} (h : Rapid W) :
    ∃ C : ℝ, ∀ x, ‖W x‖ ≤ C := by
  simpa only [Real.rpow_zero, div_one] using h 0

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

theorem reg_deriv_formula {r δ : ℝ} {W : X → X} (hd : 0 < δ)
    (hW : Differentiable ℝ W) (x v : X) :
    fderiv ℝ (reg r δ W) x v = (r * (‖W x‖ ^ 2 + δ) ^ (r - 1)) *
      (2 * Inner.inner ℝ (W x) (fderiv ℝ W x v)) := by
  rw [(reg_hasFDerivAt (r := r) hd (hW x)).fderiv]
  rfl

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
        rw [Real.norm_eq_abs, abs_of_nonneg hl]
        exact hu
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

theorem growth_product {f g H : X → ℝ} {K D : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfK : ∀ x, ‖f x‖ ≤ K * (1 + ‖x‖)) (hgD : ∀ x, ‖g x‖ ≤ D * H x)
    (hi : Integrable (fun x => (1 + ‖x‖) * H x)) :
    Integrable (fun x => f x * g x) := by
  apply (hi.const_mul (K * D)).mono' (hf.mul hg).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖f x * g x‖ ≤ (K * D) * ((1 + ‖x‖) * H x)
  rw [norm_mul]
  calc
    _ ≤ (K * (1 + ‖x‖)) * (D * H x) :=
      mul_le_mul (hfK x) (hgD x) (norm_nonneg _) ((norm_nonneg _).trans (hfK x))
    _ = _ := by ring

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
      exact (continuous_const.mul hpow).mul (continuous_const.mul (hW.continuous.inner hdw))
    exact growth_product (hc i) hcont (hk i)
      (fun x => reg_deriv_majorant hr hr₁ hd hw hJ x (e i)) hi'

theorem transport_vanish {M J K L c : ℝ} {B W : X → X} {A : X → X →L[ℝ] X}
    (hc : 0 < c) (hW : ContDiff ℝ 1 W) (hB : ContDiff ℝ 1 B) (hrapid : Rapid W)
    (hJ : ∀ x, ‖fderiv ℝ W x‖ ≤ J) (hK : ∀ x, ‖B x‖ ≤ K * (1 + ‖x‖))
    (hL : ∀ x, ‖fderiv ℝ B x‖ ≤ L) (hdiv : ∀ x, divR B x = c)
    (hA : ∀ x, ‖A x‖ ≤ M) (htr : ∀ x, fderiv ℝ W x (B x) = A x (W x) - W x) :
    ∀ x, W x = 0 := by
  have hm : 0 ≤ M := (norm_nonneg _).trans (hA 0)
  have hp : 0 < 1 + M := by positivity
  let r := min 1 (c / (4 * (1 + M)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hr₂ : r * (4 * (1 + M)) ≤ c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hw (x : X) : (‖W x‖ ^ 2) ^ r = ‖W x‖ ^ (2 * r) := by
    rw [Real.rpow_mul (norm_nonneg _)]
    norm_cast
  have hi : Integrable (fun x => (1 + ‖x‖) * (‖W x‖ ^ 2) ^ r) := by
    simp only [hw]
    exact hrapid.weighted_rpow hW.continuous (by positivity)
  have hi' : Integrable (fun x => (1 + ‖x‖) * ‖W x‖) := by
    simpa only [Real.rpow_one] using hrapid.weighted_rpow hW.continuous (p := 1) zero_lt_one
  have hI : Integrable (fun x => (‖W x‖ ^ 2) ^ r) := by
    apply hi.mono' (((Real.continuous_rpow_const hr.le).comp (hW.continuous.norm.pow 2)).aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    have H := Real.rpow_nonneg (sq_nonneg ‖W x‖) r
    change ‖(‖W x‖ ^ 2) ^ r‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg H]
    exact le_mul_of_one_le_left H (by simp)
  have hdW := hW.differentiable (by norm_num)
  apply zero_of_obstruction hr hW.continuous hI (show 2*r*(1+M) < c by linarith only [hr₂, hc])
  apply integral_obstruction hr hr₁ hdW hA htr hI
  intro δ hd
  obtain ⟨h₁,h₂,h₃⟩ := reg_ibp_inputs hr hr₁ hd hW hB hJ hK hL hi hi'
  have H := transport_ibp (hB.differentiable (by norm_num))
    (fun x => (reg_hasFDerivAt (r := r) hd (hdW x)).differentiableAt) h₁ h₂ h₃
  simpa only [hdiv, integral_const_mul] using H

theorem data_rapid {U : X → X} (h : AdmissibleInit U) :
    Rapid U ∧ Rapid (fderiv ℝ U) ∧ Rapid (fderiv ℝ (fderiv ℝ U)) := by
  refine ⟨fun K => ?_, fun K => ?_, fun K => ?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using h.rapid_decay 0 K
  · simpa only [norm_iteratedFDeriv_one] using h.rapid_decay 1 K
  · obtain ⟨C,hC⟩ := h.rapid_decay 2 K
    refine ⟨C, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact hC x

theorem profile_drift {U : X → X} (h : AdmissibleInit U) (b : ℝ) :
    let B : X → X := fun x => b • x + U x
    ContDiff ℝ 1 B ∧ (∃ K : ℝ, ∀ x, ‖B x‖ ≤ K * (1 + ‖x‖)) ∧
      (∃ L : ℝ, ∀ x, ‖fderiv ℝ B x‖ ≤ L) ∧ ∀ x, divR B x = 3*b := by
  dsimp only
  have hu := h.cinf.differentiable (by simp)
  have hd (x : X) : fderiv ℝ (fun y => b • y + U y) x =
      b • ContinuousLinearMap.id ℝ X + fderiv ℝ U x :=
    (((hasFDerivAt_id x).const_smul b).add (hu x).hasFDerivAt).fderiv
  obtain ⟨C,hC⟩ := (data_rapid h).1.bounded
  obtain ⟨D,hD⟩ := (data_rapid h).2.1.bounded
  have hC₀ := (norm_nonneg _).trans (hC 0)
  refine ⟨(contDiff_id.const_smul b).add (h.cinf.of_le (by simp)), ⟨‖b‖+C, fun x => ?_⟩,
    ⟨‖b • ContinuousLinearMap.id ℝ X‖+D, fun x => ?_⟩, fun x => ?_⟩
  · calc
      _ ≤ ‖b • x‖ + ‖U x‖ := norm_add_le _ _
      _ ≤ ‖b‖ * ‖x‖ + C := by rw [norm_smul]; exact add_le_add le_rfl (hC x)
      _ ≤ _ := by nlinarith [mul_nonneg hC₀ (norm_nonneg x), norm_nonneg b]
  · rw [hd]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hD x))
  · have H := h.solenoidal x
    rw [div_components, Fin.sum_univ_three] at H
    rw [div_components, Fin.sum_univ_three, hd]
    simp [e, basis, EuclideanSpace.basisFun_apply] at H ⊢
    linarith

theorem vort_transport_zero {U : X → X} (h : AdmissibleInit U) {b : ℝ} (hb : 0 < b)
    (htr : ∀ x, fderiv ℝ (vort U) x (b • x + U x) =
      fderiv ℝ U x (vort U x) - vort U x) : ∀ x, vort U x = 0 := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ U) := h.cinf.fderiv_right (by simp)
  have hW : ContDiff ℝ 1 (vort U) := curlOp.contDiff.comp (hD.of_le (by simp))
  obtain ⟨hB, ⟨K,hK⟩, ⟨L,hL⟩, hdiv⟩ := profile_drift h b
  obtain ⟨M,hM⟩ := (data_rapid h).2.1.bounded
  obtain ⟨J,hJ⟩ := (data_rapid h).2.2.bounded
  have hr : Rapid (vort U) := by
    intro k
    obtain ⟨C,hC⟩ := (data_rapid h).2.1 k
    refine ⟨‖curlOp‖*C, fun x => (curlOp.le_opNorm (fderiv ℝ U x)).trans ?_⟩
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (hC x) (norm_nonneg curlOp)
  have hj (x : X) : ‖fderiv ℝ (vort U) x‖ ≤ ‖curlOp‖ * J := by
    have H : fderiv ℝ (vort U) x = curlOp.comp (fderiv ℝ (fderiv ℝ U) x) :=
      (curlOp.hasFDerivAt.comp x (hD.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [H]
    exact (curlOp.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hJ x) (norm_nonneg _))
  exact transport_vanish (show 0 < 3*b by positivity) hW hB hr hj hK hL hdiv hM htr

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
    change (fderiv ℝ U y (e 0)) 0 + (fderiv ℝ U y (e 1)) 1 + (fderiv ℝ U y (e 2)) 2 = 0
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
    (fderiv ℝ (fderiv ℝ U) x (e 1) (e i)) 1 +
    (fderiv ℝ (fderiv ℝ U) x (e 2) (e i)) 2 = 0
  rwa [s.eq (e 0) (e i), s.eq (e 1) (e i), s.eq (e 2) (e i)]

theorem symmetric_eval {A : X →L[ℝ] X} (h : curlOp A = 0) (i : Fin 3) :
    (A (A (e i))) i = ‖A (e i)‖ ^ 2 := by
  let L : X →L[ℝ] ℝ := (EuclideanSpace.proj i).comp A
  calc
    _ = ∑ j, (A (e i)) j * L (e j) := (eval_components L (A (e i))).symm
    _ = ∑ j, (A (e i)) j ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      change (A (e i)) j * (A (e j)) i = _
      rw [curl_zero_symm h j i, sq]
    _ = _ := (EuclideanSpace.real_norm_sq_eq _).symm

theorem eval_memLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : X → E}
    (hg : Continuous g) (hm : MemLp g 2) : MemLp (L ∘ g) 2 :=
  hm.of_le_mul (L.continuous.comp hg).aestronglyMeasurable
    (Eventually.of_forall fun x => L.le_opNorm (g x))

theorem scalar_prod_int {f g : X → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x => f x * g x) :=
  MemLp.integrable_mul (p := 2) (q := 2) hf hg

theorem col_entry_mem {U : X → X} (h : AdmissibleInit U) (i j : Fin 3) :
    let B : X → X := col i ∘ fderiv ℝ U
    MemLp (fun x => (fderiv ℝ B x (e j)) j) 2 := by
  let B : X → X := col i ∘ fderiv ℝ U
  change MemLp (fun x => (fderiv ℝ B x (e j)) j) 2
  have hD : ContDiff ℝ ∞ (fderiv ℝ U) := h.cinf.fderiv_right (by simp)
  have hB : ContDiff ℝ ∞ B := (col i).contDiff.comp hD
  have hc : Continuous (fun x => (fderiv ℝ B x (e j)) j) :=
    (EuclideanSpace.proj j : X →L[ℝ] ℝ).continuous.comp
      ((hB.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e j)))
  have he (k : Fin 3) : ‖e k‖ = 1 := by simp [e, basis, EuclideanSpace.basisFun_apply]
  apply (h.deriv_memLp_two 2).of_le hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  have hdB : fderiv ℝ B x = (col i).comp (fderiv ℝ (fderiv ℝ U) x) :=
    ((col i).hasFDerivAt.comp x (hD.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [hdB]
  let T := fderiv ℝ (fderiv ℝ U) x
  change ‖(T (e j) (e i)) j‖ ≤ ‖iteratedFDeriv ℝ 2 U x‖
  calc
    _ ≤ ‖T (e j) (e i)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T (e j)‖ := by simpa only [he, mul_one] using (T (e j)).le_opNorm (e i)
    _ ≤ ‖T‖ := by simpa only [he, mul_one] using T.le_opNorm (e j)
    _ = _ := by
      change ‖fderiv ℝ (fderiv ℝ U) x‖ = _
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ U), norm_iteratedFDeriv_fderiv]

theorem col_zero {U : X → X} (h : AdmissibleInit U) (hv : ∀ x, vort U x = 0)
    (i : Fin 3) : ∀ x, col i (fderiv ℝ U x) = 0 := by
  let Pj (j : Fin 3) : X →L[ℝ] ℝ := EuclideanSpace.proj j
  let F : X → ℝ := Pj i ∘ U
  let B : X → X := col i ∘ fderiv ℝ U
  have hD : ContDiff ℝ ∞ (fderiv ℝ U) := h.cinf.fderiv_right (by simp)
  have hB : ContDiff ℝ ∞ B := (col i).contDiff.comp hD
  have hF : ContDiff ℝ ∞ F := (Pj i).contDiff.comp h.cinf
  have mf : MemLp F 2 :=
    h.velocity_norm_memLp_two.of_le hF.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [F, Pj] using PiLp.norm_apply_le (U x) i)
  have mD : MemLp (fderiv ℝ U) 2 := (h.deriv_memLp_two 1).of_le
    hD.continuous.aestronglyMeasurable (Eventually.of_forall fun x => (norm_iteratedFDeriv_one U).ge)
  have mB : MemLp B 2 := eval_memLp (col i) hD.continuous mD
  have hdF (x : X) : fderiv ℝ F x = (Pj i).comp (fderiv ℝ U x) :=
    ((Pj i).hasFDerivAt.comp x (h.cinf.differentiable (by simp) x).hasFDerivAt).fderiv
  have mb (j : Fin 3) : MemLp (fun x => B x j) 2 := eval_memLp (Pj j) hB.continuous mB
  have mdf (j : Fin 3) : MemLp (fun x => fderiv ℝ F x (e j)) 2 := by
    have he : (fun x => fderiv ℝ F x (e j)) = entry i j ∘ fderiv ℝ U := by
      funext x
      rw [hdF]
      rfl
    rw [he]
    exact eval_memLp (entry i j) hD.continuous mD
  have H := transport_ibp (hB.differentiable (by simp)) (hF.differentiable (by simp))
    (fun j => scalar_prod_int (col_entry_mem h i j) mf)
    (fun j => scalar_prod_int (mb j) (mdf j)) (fun j => scalar_prod_int (mb j) mf)
  have hfB (x : X) : fderiv ℝ F x (B x) = ‖B x‖ ^ 2 := by
    rw [hdF]
    exact symmetric_eval (A := fderiv ℝ U x) (hv x) i
  have hdv (x : X) : divR B x = 0 := div_col h i x
  simp only [hfB, hdv, zero_mul, integral_zero, neg_zero] at H
  have hI := (memLp_two_iff_integrable_sq_norm hB.continuous.aestronglyMeasurable).mp mB
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖B x‖) hI).mp H
  have heq := ((hB.continuous.norm.pow 2).ae_eq_iff_eq volume continuous_zero).mp hz
  intro x
  have hx : ‖B x‖ ^ 2 = 0 := congrFun heq x
  rw [sq, mul_eq_zero] at hx
  change B x = 0
  exact norm_eq_zero.mp (hx.elim id id)

theorem velocity_zero {U : X → X} (h : AdmissibleInit U) (hv : ∀ x, vort U x = 0) :
    ∀ x, U x = 0 := by
  have hA (x : X) : fderiv ℝ U x = 0 := by
    have hj (i : Fin 3) : (fderiv ℝ U x) (basis i) = 0 := col_zero h hv i x
    ext z : 1
    calc
      _ = fderiv ℝ U x (∑ i, (basis.repr z) i • basis i) :=
        congrArg (fderiv ℝ U x) (basis.sum_repr z).symm
      _ = 0 := by simp only [map_sum, map_smul, hj, smul_zero, Finset.sum_const_zero]
  have hc := is_const_of_fderiv_eq_zero (h.cinf.differentiable (by simp)) hA
  have hm : MemLp (fun _ : X => ‖U 0‖) 2 := by
    simpa only [show (fun x => ‖U x‖) = (fun _ : X => ‖U 0‖) from
      funext fun x => congrArg norm (hc x 0)] using h.velocity_norm_memLp_two
  have hz := (memLp_const_iff (by norm_num) (by norm_num)).mp hm
  have h0 : U 0 = 0 := by simpa using hz
  exact fun x => (hc x 0).trans h0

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

theorem e_coord (i j : Fin 3) : e i j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [e, basis, EuclideanSpace.basisFun_apply]

theorem curl_square (A : X →L[ℝ] X) (ht : (A (e 0)) 0 + (A (e 1)) 1 + (A (e 2)) 2 = 0) :
    curlOp (A.comp A) = -A (curlOp A) := by
  rw [curlOp_apply, curlOp_apply]
  simp only [map_add, map_smul, ContinuousLinearMap.comp_apply]
  ext i
  simp only [e, basis, EuclideanSpace.basisFun_apply] at ht
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, e_coord, smul_eq_mul,
      apply_coord A (A (e _))] <;> norm_num
  · linear_combination ((A (EuclideanSpace.single 1 1)) 2 - (A (EuclideanSpace.single 2 1)) 1) * ht
  · linear_combination ((A (EuclideanSpace.single 2 1)) 0 - (A (EuclideanSpace.single 0 1)) 2) * ht
  · linear_combination ((A (EuclideanSpace.single 0 1)) 1 - (A (EuclideanSpace.single 1 1)) 0) * ht

noncomputable def gradOp : (X →L[ℝ] ℝ) →L[ℝ] X :=
  (ContinuousLinearMap.apply ℝ ℝ (e 0)).smulRight (e 0) +
  (ContinuousLinearMap.apply ℝ ℝ (e 1)).smulRight (e 1) +
  (ContinuousLinearMap.apply ℝ ℝ (e 2)).smulRight (e 2)

theorem gradOp_coord (L : X →L[ℝ] ℝ) (i : Fin 3) : gradOp L i = L (e i) := by
  change (L (e 0) • e 0 + L (e 1) • e 1 + L (e 2) • e 2) i = _
  fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]

theorem grad_eq (p : X → ℝ) : gradient p = gradOp ∘ fderiv ℝ p := by
  funext x
  ext i
  change (gradient p x) i = gradOp (fderiv ℝ p x) i
  rw [gradOp_coord, ← inner_gradient_left, real_inner_comm]
  exact ((basis.repr_apply_apply (gradient p x) i).symm.trans
    (EuclideanSpace.basisFun_repr (Fin 3) ℝ (gradient p x) i)).symm

theorem curl_grad {p : X → ℝ} (hp : ContDiff ℝ ∞ p) (x : X) :
    curlOp (fderiv ℝ (gradient p) x) = 0 := by
  have H : ContDiff ℝ ∞ (fderiv ℝ p) := hp.fderiv_right (by simp)
  have D := gradOp.hasFDerivAt.comp x ((H.differentiable (by simp) x).hasFDerivAt)
  have S := hp.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  rw [grad_eq, D.fderiv, curlOp_apply]
  simp only [ContinuousLinearMap.comp_apply, gradOp_coord]
  rw [S.eq (e 1) (e 2), S.eq (e 2) (e 0), S.eq (e 0) (e 1)]
  simp

theorem vort_deriv {U : X → X} (h : ContDiff ℝ ∞ U) (x v : X) :
    fderiv ℝ (vort U) x v = curlOp (fderiv ℝ (fderiv ℝ U) x v) := by
  have H : ContDiff ℝ ∞ (fderiv ℝ U) := h.fderiv_right (by simp)
  have D := curlOp.hasFDerivAt.comp x ((H.differentiable (by simp) x).hasFDerivAt)
  exact congrArg (fun L : X →L[ℝ] X => L v) D.fderiv

theorem profile_transport {U : X → X} {p : X → ℝ} {a b : ℝ} (hab : a + b = 1)
    (hu : ContDiff ℝ ∞ U) (hp : ContDiff ℝ ∞ p)
    (ht : ∀ x, (fderiv ℝ U x (e 0)) 0 + (fderiv ℝ U x (e 1)) 1 + (fderiv ℝ U x (e 2)) 2 = 0)
    (heq : ∀ x, a • U x + fderiv ℝ U x (b • x + U x) = -gradient p x)
    (x : X) : fderiv ℝ (vort U) x (b • x + U x) = fderiv ℝ U x (vort U x) - vort U x := by
  let A := fderiv ℝ U x
  let T := fderiv ℝ (fderiv ℝ U) x
  let B := b • x + U x
  have hU := (hu.differentiable (by simp) x).hasFDerivAt
  have hD : ContDiff ℝ ∞ (fderiv ℝ U) := hu.fderiv_right (by simp)
  have hB := ((hasFDerivAt_id x).const_smul b).add hU
  have hL := (hU.const_smul a).add (((hD.differentiable (by simp) x).hasFDerivAt).clm_apply hB)
  have D : HasFDerivAt (fun y => -gradient p y)
      (a • A + (A.comp (b • ContinuousLinearMap.id ℝ X + A) + T.flip B)) x := by
    rw [← funext heq]
    exact hL
  have hmap := D.neg.fderiv
  change fderiv ℝ (- -(gradient p)) x =
      -(a • A + (A.comp (b • ContinuousLinearMap.id ℝ X + A) + T.flip B)) at hmap
  rw [neg_neg] at hmap
  have hc : A.comp (b • ContinuousLinearMap.id ℝ X + A) = b • A + A.comp A := by
    ext z : 1
    simp
  have hs : T.flip B = T B := by
    ext z : 1
    exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq z B
  have h := curl_grad hp x
  rw [hmap, hc, hs, map_neg, map_add, map_add, map_add, map_smul, map_smul, curl_square A (ht x)] at h
  have hsum : a • curlOp A + b • curlOp A = curlOp A := by rw [← add_smul, hab, one_smul]
  rw [vort_deriv hu]
  change curlOp (T B) = A (curlOp A) - curlOp A
  linear_combination (norm := abel) -h - hsum

theorem shrinking_profile_zero {U : X → X} {p : X → ℝ} {a b : ℝ}
    (h : AdmissibleInit U) (hp : ContDiff ℝ ∞ p) (hb : 0 < b) (hab : a + b = 1)
    (heq : ∀ x, a • U x + fderiv ℝ U x (b • x + U x) = -gradient p x) :
    ∀ x, U x = 0 := by
  apply velocity_zero h
  apply vort_transport_zero h hb
  apply profile_transport hab h.cinf hp _ heq
  intro x
  simpa only [div_components, Fin.sum_univ_three, add_assoc] using h.solenoidal x

noncomputable def ansatz (a b : ℝ) (U : X → X) (x : X) (t : ℝ) : X :=
  (1 - t) ^ (-a) • U ((1 - t) ^ (-b) • x)

theorem ansatz_time {U : X → X} (hu : Differentiable ℝ U) (a b : ℝ) (x : X) :
    HasDerivAt (ansatz a b U x) (a • U x + fderiv ℝ U x (b • x)) 0 := by
  have hpow (z : ℝ) : HasDerivAt (fun t : ℝ => (1-t) ^ (-z)) z 0 := by
    have d := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    have R := (Real.hasDerivAt_rpow_const (x := 1 - (0 : ℝ)) (p := -z)
      (Or.inl (by norm_num))).comp 0 d
    simpa [Function.comp_def] using R
  have H := (hpow b).smul_const x
  have Hux : HasDerivAt (fun t : ℝ => U ((1-t) ^ (-b) • x)) (fderiv ℝ U x (b • x)) 0 := by
    apply HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (1-t) ^ (-b) • x) 0 _ H
    simpa using (hu x).hasFDerivAt
  have D := (hpow a).smul Hux
  change HasDerivAt (ansatz a b U x)
    ((1-(0:ℝ))^(-a) • (fderiv ℝ U x (b • x)) + a • U ((1-(0:ℝ))^(-b) • x)) 0 at D
  simpa only [sub_zero, Real.one_rpow, one_smul, add_comm] using D

theorem ansatz_profile {U : X → X} (hu : Differentiable ℝ U) (a b : ℝ) {p : X → ℝ}
    (h : ∀ x, derivWithin (ansatz a b U x) (Ici 0) 0 +
      fderiv ℝ (fun y => ansatz a b U y 0) x (ansatz a b U x 0) = -gradient p x) :
    ∀ x, a • U x + fderiv ℝ U x (b • x + U x) = -gradient p x := by
  intro x
  have H := h x
  rw [(ansatz_time hu a b x).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)] at H
  simpa [ansatz, map_add, add_assoc] using H

theorem shrinking_ansatz_zero {U : X → X} {p : X → ℝ} {a b : ℝ}
    (h : AdmissibleInit U) (hp : ContDiff ℝ ∞ p) (hb : 0 < b) (hab : a + b = 1)
    (eq0 : ∀ x, derivWithin (ansatz a b U x) (Ici 0) 0 +
      fderiv ℝ (fun y => ansatz a b U y 0) x (ansatz a b U x 0) = -gradient p x) :
    ∀ x, U x = 0 :=
  shrinking_profile_zero h hp hb hab
    (ansatz_profile (h.cinf.differentiable (by simp)) a b eq0)

end Shrink



end Problem
