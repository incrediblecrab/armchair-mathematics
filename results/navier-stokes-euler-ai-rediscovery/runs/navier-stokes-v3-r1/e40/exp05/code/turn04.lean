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

open MeasureTheory Set

namespace ResponseAudit

set_option maxHeartbeats 2400000 in
theorem schur_row_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (k : α × α → ℝ) (a : α → ℝ) (κ : ℝ)
    (hkm : Measurable k) (ham : Measurable a)
    (hk : ∀ p, 0 ≤ k p) (ha : ∀ x, 0 ≤ a x)
    (hs : ∀ x y, k (y,x) = k (x,y))
    (hrowI : ∀ x, Integrable (fun y => k (x,y)) μ)
    (hrow : ∀ x, (∫ y, k (x,y) ∂μ) ≤ κ)
    (hmass : Integrable (fun x => (a x)^2) μ) :
    Integrable (fun p : α × α => k p * (a p.1 * a p.2)) (μ.prod μ) ∧
    (∫ p : α × α, k p * (a p.1 * a p.2) ∂μ.prod μ) ≤ (∫ x, (a x)^2 ∂μ) * κ := by
  let row : α → ℝ := fun x => ∫ y, k (x,y) ∂μ
  let L : α × α → ℝ := fun p => (a p.1)^2 * k p
  let Ls : α × α → ℝ := L ∘ Prod.swap
  let J : α × α → ℝ := fun p => k p * (a p.1 * a p.2)
  have hLm : Measurable L :=
    ((ham.comp measurable_fst).pow_const (2 : ℕ)).mul hkm
  have hJm : Measurable J :=
    hkm.mul ((ham.comp measurable_fst).mul (ham.comp measurable_snd))
  have hLn (p : α × α) : 0 ≤ L p := mul_nonneg (sq_nonneg _) (hk p)
  have hJn (p : α × α) : 0 ≤ J p := mul_nonneg (hk p) (mul_nonneg (ha _) (ha _))
  have hrm : Measurable row := hkm.stronglyMeasurable.integral_prod_right'.measurable
  have hrn (x : α) : 0 ≤ row x := integral_nonneg fun y => hk (x,y)
  have hri : Integrable (fun x => (a x)^2 * row x) μ := by
    refine (hmass.mul_const κ).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((ham.pow_const (2 : ℕ)).mul hrm).stronglyMeasurable.aestronglyMeasurable
    · change ‖(a x)^2 * row x‖ ≤ (a x)^2 * κ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hrn x))]
      exact mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _)
  have hraw (x : α) : (∫ y, L (x,y) ∂μ) = (a x)^2 * row x :=
    integral_const_mul ((a x)^2) (fun y => k (x,y))
  have hinner (x : α) : (∫ y, ‖L (x,y)‖ ∂μ) = (a x)^2 * row x := calc
    _ = ∫ y, L (x,y) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun y =>
      (Real.norm_eq_abs _).trans (abs_of_nonneg (hLn (x,y))))
    _ = _ := hraw x
  have hLI : Integrable L (μ.prod μ) := by
    apply (integrable_prod_iff hLm.stronglyMeasurable.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall (fun x => (hrowI x).const_mul ((a x)^2)), ?_⟩
    rw [show (fun x => ∫ y, ‖L (x,y)‖ ∂μ) = (fun x => (a x)^2 * row x) from funext hinner]
    exact hri
  have hLsI : Integrable Ls (μ.prod μ) := hLI.swap
  have hswap : (∫ p, Ls p ∂μ.prod μ) = ∫ p, L p ∂μ.prod μ :=
    integral_prod_swap L
  have hLb : (∫ p, L p ∂μ.prod μ) ≤ (∫ x, (a x)^2 ∂μ) * κ := calc
    _ = ∫ x, (a x)^2 * row x ∂μ := by
      rw [integral_prod L hLI]
      exact integral_congr_ae (Filter.Eventually.of_forall hraw)
    _ ≤ ∫ x, (a x)^2 * κ ∂μ := integral_mono hri (hmass.mul_const κ)
      (fun x => mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _))
    _ = _ := integral_mul_const _ _
  have hpt (p : α × α) : 2 * J p ≤ L p + Ls p := by
    obtain ⟨x,y⟩ := p
    change 2 * (k (x,y) * (a x * a y)) ≤ (a x)^2 * k (x,y) + (a y)^2 * k (y,x)
    rw [hs x y]
    nlinarith only [mul_nonneg (hk (x,y)) (sq_nonneg (a x - a y))]
  have hJI : Integrable J (μ.prod μ) := by
    refine (hLI.add hLsI).mono' hJm.stronglyMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    change ‖J p‖ ≤ L p + Ls p
    rw [Real.norm_eq_abs, abs_of_nonneg (hJn p)]
    linarith only [hpt p, hJn p]
  refine ⟨hJI, ?_⟩
  have hh : (∫ p, 2 * J p ∂μ.prod μ) ≤ ∫ p, L p + Ls p ∂μ.prod μ :=
    integral_mono (hJI.const_mul 2) (hLI.add hLsI) hpt
  rw [integral_const_mul, integral_add hLI hLsI, hswap] at hh
  change (∫ p, J p ∂μ.prod μ) ≤ _
  linarith only [hh, hLb]

theorem absorb_quarter {ν κ E dE Y q R : ℝ} (hν : 0 < ν) (hk : κ ≤ ν/4)
    (he : dE/2 + ν*Y^2 ≤ q*E + κ*Y^2 + R*Y) :
    dE + ν*Y^2 ≤ 2*q*E + 2*(R^2/ν) := by
  have hy : R * Y - ν/4 * Y^2 ≤ R^2/ν := (le_div_iff₀ hν).2 (by
    nlinarith only [sq_nonneg (ν*Y - 2*R)])
  nlinarith only [he, hy, mul_le_mul_of_nonneg_right hk (sq_nonneg Y)]

theorem enstrophy_absorb {ν η dD L a Y F : ℝ} (hν : 0 < ν) (hη : η ≤ ν/4)
    (he : dD/2 + ν*L^2 ≤ η*L^2 + (a*Y + F)*L) :
    dD + ν*L^2 ≤ (4/ν) * (a^2 * Y^2 + F^2) := by
  have h := absorb_quarter (E := 0) (q := 0) hν hη (by simpa using he)
  have hs : (a*Y + F)^2 / ν ≤ (2*a^2*Y^2 + 2*F^2) / ν :=
    div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (a*Y-F)]) hν.le
  calc
    _ ≤ 2*((a*Y+F)^2/ν) := by simpa using h
    _ ≤ 2*((2*a^2*Y^2 + 2*F^2)/ν) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by ring

end ResponseAudit

#check exists_deriv_eq_slope
#check monotoneOn_of_deriv_nonneg
#check antitoneOn_of_deriv_nonpos
#check le_of_deriv_le
#check Convex.norm_image_sub_le_of_norm_deriv_le
#check ContinuousOn.exists_isMinOn
#check intervalIntegral.integral_const
#check intervalIntegral.integral_mono_on



end Problem
