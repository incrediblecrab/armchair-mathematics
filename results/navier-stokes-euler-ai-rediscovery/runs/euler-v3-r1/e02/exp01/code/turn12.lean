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
def Rapid {E : Type*} [NormedAddCommGroup E] (W : X → E) : Prop :=
  ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖W x‖ ≤ C / (1 + ‖x‖) ^ K

theorem Rapid.bounded {E : Type*} [NormedAddCommGroup E] {W : X → E} (h : Rapid W) :
    ∃ C : ℝ, ∀ x, ‖W x‖ ≤ C := by
  simpa only [Real.rpow_zero, div_one] using h 0

noncomputable def reg (r δ : ℝ) (W : X → X) (x : X) : ℝ :=
  (‖W x‖ ^ 2 + δ) ^ r - δ ^ r

-- Signatures from earlier blocks; only the assembly is being tested here.
theorem Rapid.weighted_rpow {E : Type*} [NormedAddCommGroup E] {W : X → E}
    (hw : Rapid W) (hc : Continuous W) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x => (1 + ‖x‖) * ‖W x‖ ^ p) := by sorry

theorem reg_hasFDerivAt {r δ : ℝ} (hδ : 0 < δ) {W : X → X} {x : X}
    (hW : DifferentiableAt ℝ W x) :
    HasFDerivAt (reg r δ W)
      ((r * (‖W x‖ ^ 2 + δ) ^ (r - 1)) •
        ((2 : ℝ) • ((innerSL ℝ (W x)).comp (fderiv ℝ W x)))) x := by sorry

theorem integral_obstruction {r M c : ℝ} {W B : X → X} {A : X → X →L[ℝ] X}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hW : Differentiable ℝ W)
    (hA : ∀ x, ‖A x‖ ≤ M) (htr : ∀ x, fderiv ℝ W x (B x) = A x (W x) - W x)
    (hI : Integrable (fun x => (‖W x‖ ^ 2) ^ r))
    (hibp : ∀ δ > 0, (∫ x, fderiv ℝ (reg r δ W) x (B x)) = -(c * ∫ x, reg r δ W x)) :
    c * (∫ x, (‖W x‖ ^ 2) ^ r) ≤ (2 * r * (1 + M)) * ∫ x, (‖W x‖ ^ 2) ^ r := by sorry

theorem zero_of_obstruction {r k c : ℝ} {W : X → X} (hr : 0 < r)
    (hW : Continuous W) (hI : Integrable (fun x => (‖W x‖ ^ 2) ^ r)) (hkc : k < c)
    (h : c * (∫ x, (‖W x‖ ^ 2) ^ r) ≤ k * ∫ x, (‖W x‖ ^ 2) ^ r) :
    ∀ x, W x = 0 := by sorry

theorem transport_ibp {B : X → X} {F : X → ℝ}
    (hB : Differentiable ℝ B) (hF : Differentiable ℝ F)
    (h₁ : ∀ i, Integrable (fun x => (fderiv ℝ B x (e i)) i * F x))
    (h₂ : ∀ i, Integrable (fun x => B x i * fderiv ℝ F x (e i)))
    (h₃ : ∀ i : Fin 3, Integrable (fun x => B x i * F x)) :
    (∫ x, fderiv ℝ F x (B x)) = -(∫ x, divR B x * F x) := by sorry

theorem reg_ibp_inputs {r δ J K L : ℝ} {W B : X → X}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hd : 0 < δ) (hW : ContDiff ℝ 1 W) (hB : ContDiff ℝ 1 B)
    (hJ : ∀ x, ‖fderiv ℝ W x‖ ≤ J)
    (hK : ∀ x, ‖B x‖ ≤ K * (1 + ‖x‖)) (hL : ∀ x, ‖fderiv ℝ B x‖ ≤ L)
    (hi : Integrable (fun x => (1 + ‖x‖) * (‖W x‖ ^ 2) ^ r))
    (hi' : Integrable (fun x => (1 + ‖x‖) * ‖W x‖)) :
    (∀ i, Integrable (fun x => (fderiv ℝ B x (e i)) i * reg r δ W x)) ∧
    (∀ i, Integrable (fun x => B x i * fderiv ℝ (reg r δ W) x (e i))) ∧
    (∀ i : Fin 3, Integrable (fun x => B x i * reg r δ W x)) := by sorry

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

theorem div_components (B : X → X) (x : X) :
    divR B x = ∑ i, (fderiv ℝ B x (e i)) i := by sorry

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
      _ ≤ ‖b‖ * ‖x‖ + C := by rw [norm_smul]; exact add_le_add_left (hC x) _
      _ ≤ _ := by nlinarith [mul_nonneg hC₀ (norm_nonneg x), norm_nonneg b]
  · rw [hd]
    exact (norm_add_le _ _).trans (add_le_add_left (hD x) _)
  · have H := h.solenoidal x
    rw [div_components, Fin.sum_univ_three] at H
    rw [div_components, Fin.sum_univ_three, hd]
    simp [e, basis, EuclideanSpace.basisFun_apply] at H ⊢
    linarith

#check MeasureTheory.MemLp.integrable_mul
#check MeasureTheory.MemLp.of_le
#check MeasureTheory.MemLp.of_le_mul
#check is_const_of_fderiv_eq_zero
#check Convex.is_const_of_fderivWithin_eq_zero
#check Differentiable.apply_eq_of_fderiv_eq_zero
#check HasFDerivAt.fun_inner
#check HasFDerivAt.inner
#check HasDerivAt.congr_of_eventuallyEq
end Shrink



end Problem
