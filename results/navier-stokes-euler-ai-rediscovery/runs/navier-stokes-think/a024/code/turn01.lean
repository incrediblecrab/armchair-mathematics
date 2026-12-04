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

-- library carried over from navier-stokes-v3-r1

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

/-- A finite-horizon small-data criterion. The force majorant `hforce` is supplied
by `force_slice_L2_bound`. The two differential inequalities are hypotheses. -/
theorem finite_horizon_enstrophy_barrier
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {A T ν κ b δ : ℝ} {E X : ℝ → ℝ}
    (hA : 0 ≤ A) (hν : 0 < ν) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hforce : ∀ t ≥ 0, (eLpNorm (fun x => f x t) 2).toReal ≤ A / (1+t)^3)
    (hcE : ContinuousOn E (Icc 0 T)) (hcX : ContinuousOn X (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ E t ∧ 0 ≤ X t)
    (hode : ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ E t ∧ DifferentiableAt ℝ X t ∧
      deriv E t + 2 * ν * X t ≤
        2 * (eLpNorm (fun x => f x t) 2).toReal * Real.sqrt (E t) ∧
      deriv X t ≤ κ * (X t)^3 + b * ((eLpNorm (fun x => f x t) 2).toReal)^2) :
    let j := 1 / (X 0 + δ + b * A^2 / 5) -
      κ / (2*ν) * (Real.sqrt (E 0 + δ) + A / 2)^2
    0 < j → ∀ t ∈ Icc 0 T, X t ≤ 1 / j := by
  dsimp only
  let F : ℝ → ℝ := fun t => A / (1+t)^3
  let B : ℝ → ℝ := fun t => (A / 2) / (1+t)^2
  let G : ℝ → ℝ := fun t => (b * A^2 / 5) / (1+t)^5
  let S : ℝ → ℝ := fun t => Real.sqrt (E t + δ)
  let W : ℝ → ℝ := fun t => (S t + B t)^2
  let Y : ℝ → ℝ := fun t => X t + δ + G t
  let J : ℝ → ℝ := fun t => 1 / Y t - κ / (2*ν) * W t
  have hlin (t : ℝ) : HasDerivAt (fun r : ℝ => 1+r) 1 t := by
    have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    change HasDerivAt (fun r : ℝ => 1+r) (0+1 : ℝ) t at h
    simpa only [zero_add] using h
  have hB (t : ℝ) (ht : 0 ≤ t) : HasDerivAt B (-F t) t := by
    have hp : 0 < 1+t := by linarith
    have h := (hasDerivAt_const t (A / 2)).div ((hlin t).pow 2) (pow_ne_zero 2 hp.ne')
    change HasDerivAt B _ t at h
    convert h using 1 <;> first
      | rfl
      | norm_num [F, Pi.pow_apply] <;> field_simp [hp.ne'] <;> ring
  have hG (t : ℝ) (ht : 0 ≤ t) : HasDerivAt G (-(b * (F t)^2)) t := by
    have hp : 0 < 1+t := by linarith
    have h := (hasDerivAt_const t (b * A^2 / 5)).div ((hlin t).pow 5)
      (pow_ne_zero 5 hp.ne')
    change HasDerivAt G _ t at h
    convert h using 1 <;> first
      | rfl
      | norm_num [F, Pi.pow_apply] <;> field_simp [hp.ne'] <;> ring
  have hB0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ B t := by dsimp [B]; positivity
  have hG0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ G t := by dsimp [G]; positivity
  have hXY (t : ℝ) (ht : 0 ≤ t) : X t ≤ Y t := by
    dsimp only [Y]
    linarith only [hδ, hG0 t ht]
  have hYpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < Y t := by
    dsimp only [Y]
    linarith only [(hn t ht).2, hδ, hG0 t ht.1]
  have hcB : ContinuousOn B (Icc 0 T) :=
    fun t ht => (hB t ht.1).continuousAt.continuousWithinAt
  have hcG : ContinuousOn G (Icc 0 T) :=
    fun t ht => (hG t ht.1).continuousAt.continuousWithinAt
  have hcS : ContinuousOn S (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn (hcE.add continuousOn_const)
  have hcY : ContinuousOn Y (Icc 0 T) := (hcX.add continuousOn_const).add hcG
  have hcJ : ContinuousOn J (Icc 0 T) :=
    (continuousOn_const.div hcY (fun t ht => (hYpos t ht).ne')).sub
      (continuousOn_const.mul ((hcS.add hcB).pow 2))
  have hdJ (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ d : ℝ, HasDerivAt J d t ∧ 0 ≤ d := by
    have ht0 : 0 ≤ t := ht.1.le
    have hi : t ∈ Icc 0 T := ⟨ht0, ht.2.le⟩
    obtain ⟨he0, hx0⟩ := hn t hi
    obtain ⟨hde, hdx, he, hx⟩ := hode t ht
    have hsp : 0 < S t := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos he0 hδ)
    have hsl : Real.sqrt (E t) ≤ S t :=
      Real.sqrt_le_sqrt (by linarith : E t ≤ E t + δ)
    have hf0 : 0 ≤ (eLpNorm (fun x => f x t) 2).toReal := ENNReal.toReal_nonneg
    have hf1 : (eLpNorm (fun x => f x t) 2).toReal ≤ F t := hforce t ht0
    have he' : deriv E t + 2 * ν * X t ≤ 2 * F t * S t :=
      he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by norm_num)) hsl
        (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (hf0.trans hf1)))
    have hx' : deriv X t - b * (F t)^2 ≤ κ * (X t)^3 := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf0 hf1 2) hb
      linarith only [hx, hh]
    have hse : HasDerivAt (fun r => E r + δ) (deriv E t) t := by
      have hh := hde.hasDerivAt.add (hasDerivAt_const t δ)
      change HasDerivAt (fun r => E r + δ) (deriv E t + 0) t at hh
      simpa only [add_zero] using hh
    have hsd : HasDerivAt S (deriv E t / (2 * S t)) t := by
      have hne : E t + δ ≠ 0 := by linarith
      first
      | exact hse.sqrt hne
      | convert (Real.hasDerivAt_sqrt hne).comp t hse using 1 <;>
          first | rfl | simp [S, div_eq_mul_inv, mul_comm]
    let w' := 2 * (S t + B t) * (deriv E t / (2 * S t) - F t)
    have hwd : HasDerivAt W w' t := by
      have hh := (hsd.add (hB t ht0)).pow 2
      change HasDerivAt W _ t at hh
      convert hh using 1 <;> first | rfl | norm_num [w'] <;> ring
    have hneg : deriv E t / (2 * S t) - F t ≤ 0 := by
      apply sub_nonpos.mpr
      apply (div_le_iff₀ (by positivity : 0 < 2 * S t)).2
      linarith only [he', mul_nonneg hν.le hx0]
    have hwle : w' ≤ -(2 * ν * X t) := calc
      w' ≤ 2 * S t * (deriv E t / (2 * S t) - F t) :=
        mul_le_mul_of_nonpos_right (by linarith only [hB0 t ht0]) hneg
      _ = deriv E t - 2 * S t * F t := by field_simp [hsp.ne'] <;> ring
      _ ≤ _ := by linarith only [he']
    let y' := deriv X t - b * (F t)^2
    have hyd : HasDerivAt Y y' t := by
      have hh := (hdx.hasDerivAt.add (hasDerivAt_const t δ)).add (hG t ht0)
      change HasDerivAt Y _ t at hh
      simpa only [y', add_zero, sub_eq_add_neg] using hh
    have hcub : κ * (X t)^3 ≤ (κ * X t) * (Y t)^2 := calc
      _ = (κ * X t) * (X t)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (hXY t ht0) 2)
        (mul_nonneg hκ hx0)
    have hyp := hYpos t hi
    have hinv : -(κ * X t) ≤ -y' / (Y t)^2 := by
      apply (le_div_iff₀ (by positivity : 0 < (Y t)^2)).2
      dsimp only [y']
      linarith only [hx'.trans hcub]
    have hm := mul_le_mul_of_nonneg_left hwle (div_nonneg hκ (by positivity : 0 ≤ 2*ν))
    have hcancel : κ / (2*ν) * -(2 * ν * X t) = -(κ * X t) := by
      field_simp [hν.ne'] <;> ring
    rw [hcancel] at hm
    have hjd := ((hasDerivAt_const t (1 : ℝ)).div hyd hyp.ne').sub
      ((hasDerivAt_const t (κ / (2*ν))).mul hwd)
    change HasDerivAt J _ t at hjd
    refine ⟨_, hjd, ?_⟩
    simpa only [zero_mul, mul_zero, one_mul, mul_one, zero_sub, zero_add, add_zero]
      using sub_nonneg.mpr (hm.trans hinv)
  have hmono : MonotoneOn J (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcJ
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, _⟩ := hdJ t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hd0⟩ := hdJ t ht
      rwa [hd.deriv]
  intro hj t ht
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hjpos : 0 < J 0 := by simpa [J, Y, W, S, B, G] using hj
  have hw0 : 0 ≤ κ / (2*ν) * W t :=
    mul_nonneg (div_nonneg hκ (by positivity)) (sq_nonneg _)
  have hle : J 0 ≤ 1 / Y t := (hmono hz ht ht.1).trans (sub_le_self _ hw0)
  have hy : Y t ≤ 1 / J 0 := (le_div_iff₀ hjpos).2 (by
    linarith only [(le_div_iff₀ (hYpos t ht)).1 hle])
  simpa [J, Y, W, S, B, G] using (hXY t ht.1).trans hy



end Problem
