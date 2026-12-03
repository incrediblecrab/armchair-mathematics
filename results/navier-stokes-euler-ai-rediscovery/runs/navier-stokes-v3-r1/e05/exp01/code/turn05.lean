import Mathlib

namespace Problem

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ u₀
  div_free : ∀ x, divR u₀ x = 0
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure AdmissibleForce
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiffOn ℝ ∞ (↿f) (Set.univ ×ˢ Set.Ici 0)
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ∀ t ≥ 0,
    ‖iteratedFDerivWithin ℝ m (↿f) (Set.univ ×ˢ Set.Ici 0) (x, t)‖ ≤ C / (1 + ‖x‖ + t) ^ K

structure NSGlobalSol (nu : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x + f x t
  div_free : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u₀ x
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ nu : ℝ, nu > 0 →
    ∀ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
    AdmissibleInit u₀ → AdmissibleForce f → ∃ v p, NSGlobalSol nu u₀ f v p


-- from e01/library/l00
namespace Problem

open ContDiff Set InnerProductSpace MeasureTheory

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

theorem force_slice_pointwise {f : Space3 → ℝ → Space3} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t →
      ‖f x t‖ ≤ C / (1 + t)^3 / (1 + ‖x‖)^3 := by
  obtain ⟨C, hC⟩ := hf.decay 0 6
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x t ht
  have h₀ : ‖(↿f) (x,t)‖ ≤ C / (1 + ‖x‖ + t) ^ (6 : ℝ) := by
    simpa using hC x t ht
  change ‖f x t‖ ≤ C / (1 + ‖x‖ + t) ^ (6 : ℝ) at h₀
  rw [Real.rpow_ofNat] at h₀
  have h₁ : 1 + t ≤ 1 + ‖x‖ + t := by linarith [norm_nonneg x]
  have h₂ : 1 + ‖x‖ ≤ 1 + ‖x‖ + t := by linarith
  have hd : (1 + t)^3 * (1 + ‖x‖)^3 ≤ (1 + ‖x‖ + t)^6 := calc
    _ ≤ (1 + ‖x‖ + t)^3 * (1 + ‖x‖ + t)^3 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
        (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity) (by positivity)
    _ = _ := by ring
  calc
    ‖f x t‖ ≤ C / (1 + ‖x‖ + t)^6 := h₀
    _ ≤ max C 0 / (1 + ‖x‖ + t)^6 :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 / ((1 + t)^3 * (1 + ‖x‖)^3) :=
      div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hd
    _ = _ := by rw [div_div]

theorem force_slice_continuous {f : Space3 → ℝ → Space3}
    (hf : AdmissibleForce f) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => f x t) := by
  have hm : MapsTo (fun x : Space3 => (x, t)) univ (univ ×ˢ Ici 0) :=
    fun x _ => ⟨mem_univ x, ht⟩
  exact continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hm)

private noncomputable def spatialWeight (x : Space3) : ℝ := ((1 + ‖x‖)^3)⁻¹

private theorem spatialWeight_nonneg (x : Space3) : 0 ≤ spatialWeight x := by
  unfold spatialWeight
  positivity

private theorem spatialWeight_memLp : MemLp spatialWeight 2 := by
  have hw : Continuous spatialWeight := by
    have h : Continuous (fun x : Space3 => (1 + ‖x‖)^3) := by fun_prop
    exact h.inv₀ (fun x => by dsimp; positivity)
  apply (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).2
  have hi : Integrable (fun x : Space3 => (1 + ‖x‖) ^ (-(6 : ℝ))) :=
    integrable_one_add_norm (by norm_num [Space3])
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-(6 : ℝ)) = ‖spatialWeight x‖^2
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, Real.norm_eq_abs,
    abs_of_nonneg (spatialWeight_nonneg x)]
  unfold spatialWeight
  rw [inv_pow, ← pow_mul]

set_option maxHeartbeats 2000000 in
theorem force_slice_L2_bound {f : Space3 → ℝ → Space3} (hf : AdmissibleForce f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, 0 ≤ t →
      MemLp (fun x => f x t) 2 ∧
      (eLpNorm (fun x => f x t) 2).toReal ≤ A / (1+t)^3 := by
  obtain ⟨C, hC, hbound⟩ := force_slice_pointwise hf
  let W : ℝ := (eLpNorm spatialWeight 2).toReal
  refine ⟨C * W, mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro t ht
  let c : ℝ := C / (1+t)^3
  have hc : 0 ≤ c := div_nonneg hC (by positivity)
  have hmajor : ∀ᵐ x ∂volume, ‖f x t‖ ≤ ‖(c • spatialWeight) x‖ :=
    Filter.Eventually.of_forall fun x => by
      change ‖f x t‖ ≤ ‖c * spatialWeight x‖
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (spatialWeight_nonneg x))]
      simpa only [c, spatialWeight, div_eq_mul_inv] using hbound x t ht
  have hg : MemLp (c • spatialWeight) 2 volume := spatialWeight_memLp.const_smul c
  have hfmeas := (force_slice_continuous hf ht).aestronglyMeasurable (μ := volume)
  refine ⟨hg.mono hfmeas hmajor, ?_⟩
  calc
    _ ≤ (eLpNorm (c • spatialWeight) 2 volume).toReal :=
      ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_ae hmajor)
    _ = c * W := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul]
      simp [W, Real.norm_eq_abs, abs_of_nonneg hc]
    _ = _ := by change C / (1+t)^3 * W = C * W / (1+t)^3; ring

theorem scalar_energy_bound {A : ℝ} (hA : 0 ≤ A) {E : ℝ → ℝ}
    (hn : ∀ t ≥ 0, 0 ≤ E t) (hc : ContinuousOn E (Ici 0))
    (hd : ∀ t > 0, DifferentiableAt ℝ E t)
    (he : ∀ t > 0, deriv E t ≤ 2 * (A / (1+t)^3) * Real.sqrt (E t)) :
    ∀ t ≥ 0, 1 + E t ≤ (1 + E 0) * Real.exp (A / 2) := by
  let B : ℝ → ℝ := fun t => (A / 2) / (1+t)^2
  let F : ℝ → ℝ := fun t => (1 + E t) * Real.exp (B t)
  have hB (x : ℝ) (hx : 0 ≤ x) : HasDerivAt B (-(A / (1+x)^3)) x := by
    have hp : 0 < 1 + x := by linarith
    have hden := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    change HasDerivAt (fun s : ℝ => 1 + s) ((0 : ℝ) + 1) x at hden
    rw [zero_add] at hden
    have hq := (hasDerivAt_const x (A / 2)).div (hden.pow 2) (pow_ne_zero 2 hp.ne')
    change HasDerivAt B _ x at hq
    convert hq using 1 <;> first
      | rfl
      | (try norm_num [Pi.pow_apply]) <;> field_simp [hp.ne'] <;> ring
  have hF (x : ℝ) (hx : 0 < x) :
      HasDerivAt F (Real.exp (B x) * (deriv E x - A / (1+x)^3 * (1 + E x))) x := by
    have hu := (hasDerivAt_const x (1 : ℝ)).add (hd x hx).hasDerivAt
    change HasDerivAt (fun s : ℝ => 1 + E s) (0 + deriv E x) x at hu
    rw [zero_add] at hu
    have hprod := hu.mul ((Real.hasDerivAt_exp (B x)).comp x (hB x hx.le))
    change HasDerivAt F _ x at hprod
    convert hprod using 1 <;> first
      | rfl
      | (try dsimp only [Function.comp_apply]) <;> ring
  have hcB : ContinuousOn B (Ici 0) :=
    fun x hx => (hB x hx).continuousAt.continuousWithinAt
  have hcF : ContinuousOn F (Ici 0) :=
    (continuousOn_const.add hc).mul (Real.continuous_exp.comp_continuousOn hcB)
  have hanti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hcF
    · intro x hx
      rw [interior_Ici] at hx
      exact (hF x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      rw [(hF x hx').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      apply sub_nonpos.mpr
      have hs : 2 * Real.sqrt (E x) ≤ 1 + E x := by
        nlinarith [Real.sq_sqrt (hn x hx'.le), sq_nonneg (Real.sqrt (E x) - 1)]
      calc
        deriv E x ≤ 2 * (A / (1+x)^3) * Real.sqrt (E x) := he x hx'
        _ = A / (1+x)^3 * (2 * Real.sqrt (E x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  intro t ht
  have hexp : 1 ≤ Real.exp (B t) := calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [B]; positivity)
  calc
    1 + E t ≤ F t := by
      simpa only [F, mul_one] using
        mul_le_mul_of_nonneg_left hexp (show 0 ≤ 1 + E t by linarith [hn t ht])
    _ ≤ F 0 := hanti (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht) ht
    _ = _ := by simp [F, B]

noncomputable def kineticEnergy (v : Space3 → ℝ → Space3) (t : ℝ) : ℝ :=
  ∫ x : Space3, ‖v x t‖ ^ 2

theorem bounded_energy_of_energy_inequality {f v : Space3 → ℝ → Space3}
    (hf : AdmissibleForce f)
    (hc : ContinuousOn (kineticEnergy v) (Ici 0))
    (hd : ∀ t > 0, DifferentiableAt ℝ (kineticEnergy v) t)
    (he : ∀ t > 0, deriv (kineticEnergy v) t ≤
      2 * (eLpNorm (fun x => f x t) 2).toReal * Real.sqrt (kineticEnergy v t)) :
    ∃ M : ℝ, ∀ t ≥ 0, (∫ x : Space3, ‖v x t‖ ^ 2) < M := by
  obtain ⟨A, hA, hforce⟩ := force_slice_L2_bound hf
  have hn (t : ℝ) (_ht : 0 ≤ t) : 0 ≤ kineticEnergy v t := by
    unfold kineticEnergy
    exact integral_nonneg fun x => sq_nonneg _
  have heA (t : ℝ) (ht : 0 < t) :
      deriv (kineticEnergy v) t ≤ 2 * (A / (1+t)^3) * Real.sqrt (kineticEnergy v t) :=
    (he t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hforce t ht.le).2 (by norm_num)) (Real.sqrt_nonneg _))
  refine ⟨(1 + kineticEnergy v 0) * Real.exp (A / 2), ?_⟩
  intro t ht
  change kineticEnergy v t < _
  linarith only [scalar_energy_bound hA hn hc hd heA t ht]

end Problem

open Set MeasureTheory
open scoped ENNReal

namespace FiniteRestart

noncomputable def pulse (ν r s : ℝ) : ℝ → ℝ :=
  (Ioi s).indicator (fun t => r * Real.exp (-(ν * r^2) * (t - s)))

theorem pulse_nonneg {r : ℝ} (hr : 0 ≤ r) (ν s t : ℝ) : 0 ≤ pulse ν r s t := by
  by_cases ht : t ∈ Ioi s
  · simpa only [pulse, indicator_of_mem ht] using
      mul_nonneg hr (Real.exp_pos (-(ν * r^2) * (t - s))).le
  · simp [pulse, ht]

theorem pulse_joint {α : Type*} [MeasurableSpace α] (ν : ℝ)
    {r s : α → ℝ} (hr : Measurable r) (hs : Measurable s) :
    Measurable (fun z : α × ℝ => pulse ν (r z.1) (s z.1) z.2) := by
  let S := {z : α × ℝ | s z.1 < z.2}
  have hS : MeasurableSet S := measurableSet_lt (hs.comp measurable_fst) measurable_snd
  let g := fun z : α × ℝ =>
    r z.1 * Real.exp (-(ν * (r z.1)^2) * (z.2 - s z.1))
  have hg : Measurable g := by dsimp [g]; fun_prop
  have heq : (fun z : α × ℝ => pulse ν (r z.1) (s z.1) z.2) = S.indicator g := by
    funext z
    by_cases hz : s z.1 < z.2 <;> simp [pulse, S, g, Set.mem_Ioi, hz]
  rw [heq]
  exact hg.indicator hS

theorem pulse_sq_integral {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) (s : ℝ) :
    Integrable (fun t => (pulse ν r s t)^2) ∧
    (∫ t : ℝ, (pulse ν r s t)^2) = 1 / (2 * ν) := by
  let c := -(2 * ν * r^2)
  have hc : c < 0 := by
    dsimp [c]
    exact neg_lt_zero.mpr (by positivity)
  have hind : (fun t => (pulse ν r s t)^2) =
      (Ioi s).indicator (fun t => (r^2 * Real.exp (-(c*s))) * Real.exp (c*t)) := by
    funext t
    by_cases ht : t ∈ Ioi s
    · simp only [pulse, indicator_of_mem ht]
      have hex : -(ν*r^2)*(t-s) + -(ν*r^2)*(t-s) = -(c*s) + c*t := by
        dsimp [c]
        ring
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, hex, Real.exp_add, mul_assoc (r^2)]
    · simp [pulse, ht]
  rw [hind]
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_exp_mul_Ioi hc s).const_mul _)
  · rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_mul_Ioi hc]
    calc
      _ = -(r^2 * (Real.exp (-(c*s)) * Real.exp (c*s))) / c := by ring
      _ = _ := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        dsimp [c]
        field_simp [hν.ne', hr.ne']

theorem pulse_pair_integral {ν r q : ℝ} (hν : 0 < ν) (hr : 0 < r) (hq : 0 < q)
    (s b : ℝ) :
    Integrable (fun t => pulse ν r s t * pulse ν q b t) ∧
    (∫ t : ℝ, pulse ν r s t * pulse ν q b t) ≤ 1 / (2 * ν) := by
  obtain ⟨hi, hv⟩ := pulse_sq_integral hν hr s
  obtain ⟨hj, hw⟩ := pulse_sq_integral hν hq b
  have hm (r s : ℝ) : Measurable (pulse ν r s) := by
    unfold pulse
    exact (show Continuous (fun t : ℝ => r * Real.exp (-(ν*r^2)*(t-s))) by
      fun_prop).measurable.indicator measurableSet_Ioi
  have hdom (t : ℝ) : pulse ν r s t * pulse ν q b t ≤
      (1/2 : ℝ) * ((pulse ν r s t)^2 + (pulse ν q b t)^2) := by
    nlinarith only [sq_nonneg (pulse ν r s t - pulse ν q b t)]
  have hi' : Integrable
      (fun t => (1/2 : ℝ) * ((pulse ν r s t)^2 + (pulse ν q b t)^2)) :=
    (hi.add hj).const_mul _
  have hp : Integrable (fun t => pulse ν r s t * pulse ν q b t) := by
    apply hi'.mono' ((hm r s).mul (hm q b)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro t
    change ‖pulse ν r s t * pulse ν q b t‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pulse_nonneg hr.le ν s t) (pulse_nonneg hq.le ν b t))]
    exact hdom t
  refine ⟨hp, ?_⟩
  calc
    _ ≤ _ := integral_mono hp hi' hdom
    _ = _ := by rw [integral_const_mul, integral_add hi hj, hv, hw]; ring

theorem mixture_sq_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (F : α → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) (c : ℝ≥0∞)
    (hp : ∀ x y, (∫⁻ t : ℝ, F x t * F y t) ≤ c) :
    (∫⁻ t : ℝ, (∫⁻ x, F x t ∂μ)^2) ≤ c * (μ univ)^2 := by
  let J := fun t => ∫⁻ x, F x t ∂μ
  have hswap : Measurable (fun z : ℝ × α => F z.2 z.1) :=
    hF.comp (measurable_snd.prodMk measurable_fst)
  have hrow (t : ℝ) : Measurable (fun x => F x t) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hcol (x : α) : Measurable (F x) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hJ : Measurable J := hswap.lintegral_prod_right'
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ x, F x t * J t ∂μ := by
      apply lintegral_congr
      intro t
      rw [lintegral_mul_const _ (hrow t), pow_two]
    _ = ∫⁻ x, ∫⁻ t : ℝ, F x t * J t ∂volume ∂μ :=
      lintegral_lintegral_swap (f := fun t x => F x t * J t)
        (hswap.mul (hJ.comp measurable_fst)).aemeasurable
    _ ≤ ∫⁻ _x, ∫⁻ _y, c ∂μ ∂μ := by
      apply lintegral_mono
      intro x
      calc
        _ = ∫⁻ t : ℝ, ∫⁻ y, F x t * F y t ∂μ := by
          apply lintegral_congr
          intro t
          exact (lintegral_const_mul _ (hrow t)).symm
        _ = ∫⁻ y, ∫⁻ t : ℝ, F x t * F y t ∂volume ∂μ :=
          lintegral_lintegral_swap (f := fun t y => F x t * F y t)
            (((hcol x).comp measurable_fst).mul hswap).aemeasurable
        _ ≤ _ := lintegral_mono (hp x)
    _ = _ := by simp [pow_two, mul_assoc]

theorem infinite_restart_cost_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {ν : ℝ} (hν : 0 < ν)
    {r s : α → ℝ} (hr : Measurable r) (hs : Measurable s) (hpos : ∀ x, 0 < r x) :
    (∫⁻ t : ℝ, (∫⁻ x, ENNReal.ofReal (pulse ν (r x) (s x) t) ∂μ)^2) ≤
      ENNReal.ofReal (1 / (2 * ν)) * (μ univ)^2 := by
  refine mixture_sq_bound μ (fun x t => ENNReal.ofReal (pulse ν (r x) (s x) t)) ?_ _ ?_
  · exact ENNReal.measurable_ofReal.comp (pulse_joint ν hr hs)
  intro x y
  obtain ⟨hi, hle⟩ := pulse_pair_integral hν (hpos x) (hpos y) (s x) (s y)
  let U := pulse ν (r x) (s x)
  let V := pulse ν (r y) (s y)
  have hu (t : ℝ) : 0 ≤ U t := pulse_nonneg (hpos x).le ν (s x) t
  have hv (t : ℝ) : 0 ≤ V t := pulse_nonneg (hpos y).le ν (s y) t
  calc
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (U t * V t) :=
      lintegral_congr fun t => (ENNReal.ofReal_mul (hu t)).symm
    _ = ENNReal.ofReal (∫ t : ℝ, U t * V t) :=
      (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun t => mul_nonneg (hu t) (hv t))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hle

end FiniteRestart



end Problem
