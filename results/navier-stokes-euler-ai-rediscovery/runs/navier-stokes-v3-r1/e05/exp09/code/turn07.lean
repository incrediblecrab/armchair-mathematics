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

open MeasureTheory Set Filter
open scoped InnerProductSpace BigOperators Interval

namespace GaussianFlux

abbrev X := EuclideanSpace ℝ (Fin 3)
noncomputable def axis (i : Fin 3) : X := EuclideanSpace.single i 1
noncomputable def weight (ν : ℝ) (y : X) := Real.exp (-‖y‖^2 / (4 * ν))
noncomputable def dens (v : X) := ‖v‖^2 / 2

noncomputable def current (ν : ℝ) (i : Fin 3) (y v u : X) (q : ℝ) :=
  weight ν y * (ν * ⟪v,u⟫_ℝ - (q + dens v) * v i)

noncomputable def currentSlope (ν : ℝ) (i : Fin 3) (y v u w : X) (q qi : ℝ) :=
  weight ν y * (ν * ‖u‖^2 +
    (ν * ⟪v,w⟫_ℝ - (v i + y i / 2) * ⟪v,u⟫_ℝ - qi * v i) -
    (q + dens v) * u i + ((q + dens v) / (2 * ν)) * (y i * v i))

theorem current_hasDerivAt {ν : ℝ} (hν : ν ≠ 0) (i : Fin 3)
    {z V U : ℝ → X} {Q : ℝ → ℝ} {a qi : ℝ} {w : X}
    (hz : HasDerivAt z (axis i) a) (hv : HasDerivAt V (U a) a)
    (hu : HasDerivAt U w a) (hq : HasDerivAt Q qi a) :
    HasDerivAt (fun r => current ν i (z r) (V r) (U r) (Q r))
      (currentSlope ν i (z a) (V a) (U a) w (Q a) qi) a := by
  have he : HasDerivAt (fun r => dens (V r)) ⟪V a,U a⟫_ℝ a := by
    convert (hv.norm_sq.div_const 2) using 1 <;> first | rfl | ring
  have hw : HasDerivAt (fun r => weight ν (z r))
      (weight ν (z a) * (-(z a i / (2*ν)))) a := by
    convert ((hz.norm_sq.neg.div_const (4*ν)).exp) using 1 <;> first
      | rfl
      | (simp [axis, weight, EuclideanSpace.inner_single_right] <;> field_simp [hν] <;> ring)
  have hc : HasDerivAt (fun r => V r i) (U a i) a :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt a hv
  have h := hw.fun_mul (((HasDerivAt.inner ℝ hv hu).const_mul ν).sub
    ((hq.add he).fun_mul hc))
  convert h using 1 <;> first
    | rfl
    | (simp only [currentSlope, Pi.sub_apply, Pi.add_apply, real_inner_self_eq_norm_sq] <;>
        field_simp [hν] <;> ring)

theorem local_balance (ν q : ℝ) (y v vt : X) (u w : Fin 3 → X) (qi : Fin 3 → ℝ)
    (hpde : vt + (1 / 2 : ℝ) • v = ∑ i, (ν • w i -
      (v i + y i / 2) • u i - qi i • axis i))
    (hdiv : ∑ i, u i i = 0) :
    (∑ i, currentSlope ν i y v (u i) (w i) q (qi i)) =
      weight ν y * (⟪v,vt⟫_ℝ + dens v + ν * ∑ i, ‖u i‖^2) +
      weight ν y * ((q + dens v) / (2 * ν)) * ∑ i, y i * v i := by
  have hvel : ⟪v,vt⟫_ℝ + dens v = ∑ i,
      (ν * ⟪v,w i⟫_ℝ - (v i + y i / 2) * ⟪v,u i⟫_ℝ - qi i * v i) := by
    have h := congrArg (fun z : X => ⟪v,z⟫_ℝ) hpde
    simpa [axis, dens, inner_add_right, inner_sub_right, inner_sum, inner_smul_right,
      EuclideanSpace.inner_single_right, real_inner_self_eq_norm_sq, div_eq_mul_inv,
      mul_comm] using h
  unfold currentSlope
  rw [← Finset.mul_sum, hvel]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiv]
  ring

set_option maxHeartbeats 800000 in
theorem integral_directional_zero {J S : X → ℝ} (w : X)
    (hJ : Integrable J) (hcS : Continuous S) (hS : Integrable S)
    (hl : ∀ y r, HasDerivAt (fun a : ℝ => J (y + a • w)) (S (y + r • w)) r) :
    (∫ y, S y) = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let g : ℝ × X → ℝ := fun z => S (z.2 + z.1 • w)
  have hg : Continuous g := hcS.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hnorm (r : ℝ) : (∫ y, ‖g (r,y)‖) = ∫ y, ‖S y‖ :=
    integral_add_right_eq_self (fun y => ‖S y‖) (r • w)
  have hshift (H : X → ℝ) (hH : Integrable H) (z : X) : Integrable (fun y => H (y+z)) :=
    ((measurePreserving_add_right volume z).integrable_comp hH.aestronglyMeasurable).mpr hH
  have hgi : Integrable g (μ.prod volume) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall (fun r => hshift S hS (r • w)), ?_⟩
    simp only [hnorm]
    change IntegrableOn (fun _ : ℝ => ∫ y, ‖S y‖) (Ioc 0 1) volume
    exact integrableOn_const (by simp)
  have hFTC (y : X) : (∫ r, g (r,y) ∂μ) = J (y+w) - J y := by
    change (∫ r in Ioc (0:ℝ) 1, S (y+r • w)) = _
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    have hc : Continuous (fun r : ℝ => S (y+r • w)) :=
      hcS.comp (continuous_const.add (continuous_id.smul continuous_const))
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := 1) (fun r _ => hl y r) (hc.intervalIntegrable 0 1)
  have htr (r : ℝ) : (∫ y, g (r,y)) = ∫ y, S y :=
    integral_add_right_eq_self (μ := volume) S (r • w)
  have heq := integral_integral_swap (μ := μ) (ν := volume) (f := fun r y => g (r,y)) hgi
  simp only [htr, hFTC] at heq
  rw [integral_sub (hshift J hJ w) hJ, integral_add_right_eq_self J w, sub_self] at heq
  change (∫ r in Ioc (0:ℝ) 1, (∫ y, S y)) = 0 at heq
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)] at heq
  simpa using heq

theorem slice_budget {ν : ℝ} (w : Fin 3 → X) (J S : Fin 3 → X → ℝ)
    (d e diss flux : X → ℝ)
    (hJ : ∀ i, Integrable (J i)) (hcS : ∀ i, Continuous (S i))
    (hS : ∀ i, Integrable (S i))
    (hl : ∀ i y r, HasDerivAt (fun a : ℝ => J i (y + a • w i)) (S i (y + r • w i)) r)
    (hd : Integrable d) (he : Integrable e) (hdis : Integrable diss) (hf : Integrable flux)
    (hbal : ∀ y, ∑ i, S i y = d y + e y + ν * diss y - flux y) :
    (∫ y, d y) = (∫ y, flux y) - ((∫ y, e y) + ν * ∫ y, diss y) := by
  have hz : (∫ y, ∑ i, S i y) = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ => hS i)]
    exact Finset.sum_eq_zero fun i _ => integral_directional_zero (w i) (hJ i) (hcS i) (hS i) (hl i)
  simp_rw [hbal] at hz
  have hνd : Integrable (fun y => ν * diss y) := hdis.const_mul ν
  have hde : Integrable (fun y => d y + e y) := hd.add he
  have hded : Integrable (fun y => d y + e y + ν * diss y) := hde.add hνd
  rw [integral_sub hded hf, integral_add hde hνd, integral_add hd he, integral_const_mul] at hz
  linarith

noncomputable def energyDensity (ν : ℝ) (v : X → X) (y : X) := weight ν y * dens (v y)
noncomputable def energyRate (ν : ℝ) (v vt : X → X) (y : X) := weight ν y * ⟪v y,vt y⟫_ℝ
noncomputable def dissDensity (ν : ℝ) (u : Fin 3 → X → X) (y : X) :=
  weight ν y * ∑ i, ‖u i y‖^2
noncomputable def fluxDensity (ν : ℝ) (v : X → X) (q : X → ℝ) (y : X) :=
  -(weight ν y * ((q y + dens (v y)) / (2 * ν)) * ∑ i, y i * v y i)
noncomputable def Jfield (ν : ℝ) (v : X → X) (u : Fin 3 → X → X)
    (q : X → ℝ) (i : Fin 3) (y : X) := current ν i y (v y) (u i y) (q y)
noncomputable def Sfield (ν : ℝ) (v : X → X) (u w : Fin 3 → X → X)
    (q : X → ℝ) (qi : Fin 3 → X → ℝ) (i : Fin 3) (y : X) :=
  currentSlope ν i y (v y) (u i y) (w i y) (q y) (qi i y)

set_option maxHeartbeats 1200000 in
theorem gaussian_energy_balance {ν t₀ : ℝ} (hν : ν ≠ 0)
    (V Vt : ℝ → X → X) (u w : Fin 3 → X → X) (q : X → ℝ) (qi : Fin 3 → X → ℝ)
    (hvx : ∀ i y r, HasDerivAt (fun a : ℝ => V t₀ (y+a • axis i)) (u i (y+r • axis i)) r)
    (hux : ∀ i y r, HasDerivAt (fun a : ℝ => u i (y+a • axis i)) (w i (y+r • axis i)) r)
    (hqx : ∀ i y r, HasDerivAt (fun a : ℝ => q (y+a • axis i)) (qi i (y+r • axis i)) r)
    (hpde : ∀ y, Vt t₀ y + (1 / 2 : ℝ) • V t₀ y =
      ∑ i, (ν • w i y - (V t₀ y i + y i / 2) • u i y - qi i y • axis i))
    (hdiv : ∀ y, ∑ i, u i y i = 0)
    (hJ : ∀ i, Integrable (Jfield ν (V t₀) u q i))
    (hcS : ∀ i, Continuous (Sfield ν (V t₀) u w q qi i))
    (hS : ∀ i, Integrable (Sfield ν (V t₀) u w q qi i))
    (he : Integrable (energyDensity ν (V t₀))) (hdis : Integrable (dissDensity ν u))
    (hf : Integrable (fluxDensity ν (V t₀) q))
    {I : Set ℝ} (hI : I ∈ nhds t₀) {G : X → ℝ} (hG : Integrable G)
    (hmeas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (energyDensity ν (V t)) volume)
    (hdmeas : AEStronglyMeasurable (energyRate ν (V t₀) (Vt t₀)) volume)
    (hbound : ∀ᵐ y ∂volume, ∀ t ∈ I, ‖energyRate ν (V t) (Vt t) y‖ ≤ G y)
    (htime : ∀ y t, t ∈ I → HasDerivAt (fun s => V s y) (Vt t y) t) :
    HasDerivAt (fun t => ∫ y, energyDensity ν (V t) y)
      ((∫ y, fluxDensity ν (V t₀) q y) -
        ((∫ y, energyDensity ν (V t₀) y) + ν * ∫ y, dissDensity ν u y)) t₀ := by
  have hdt (y : X) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s => energyDensity ν (V s) y) (energyRate ν (V t) (Vt t) y) t := by
    have hden : HasDerivAt (fun s => dens (V s y)) ⟪V t y,Vt t y⟫_ℝ t := by
      convert ((htime y t ht).norm_sq.div_const 2) using 1 <;> first | rfl | ring
    exact hden.const_mul (weight ν y)
  obtain ⟨hd, hE⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => energyDensity ν (V t)) (F' := fun t => energyRate ν (V t) (Vt t))
    hI hmeas he hdmeas hbound hG (Filter.Eventually.of_forall hdt)
  have hline (i : Fin 3) (y : X) (r : ℝ) :
      HasDerivAt (fun a : ℝ => Jfield ν (V t₀) u q i (y+a • axis i))
        (Sfield ν (V t₀) u w q qi i (y+r • axis i)) r := by
    have hx : HasDerivAt (fun a : ℝ => y + a • axis i) (axis i) r := by
      simpa using (hasDerivAt_const r y).add ((hasDerivAt_id r).smul_const (axis i))
    exact current_hasDerivAt (z := fun a => y+a • axis i) (V := fun a => V t₀ (y+a • axis i))
      (U := fun a => u i (y+a • axis i)) (Q := fun a => q (y+a • axis i))
      hν i hx (hvx i y r) (hux i y r) (hqx i y r)
  have hbal (y : X) : ∑ i, Sfield ν (V t₀) u w q qi i y =
      energyRate ν (V t₀) (Vt t₀) y + energyDensity ν (V t₀) y +
        ν * dissDensity ν u y - fluxDensity ν (V t₀) q y := by
    calc
      _ = weight ν y * (⟪V t₀ y,Vt t₀ y⟫_ℝ + dens (V t₀ y) + ν * ∑ i, ‖u i y‖^2) +
          weight ν y * ((q y + dens (V t₀ y)) / (2 * ν)) * ∑ i, y i * V t₀ y i :=
        local_balance ν (q y) y (V t₀ y) (Vt t₀ y) (fun i => u i y) (fun i => w i y)
          (fun i => qi i y) (hpde y) (hdiv y)
      _ = _ := by unfold energyRate energyDensity dissDensity fluxDensity; ring
  have hb := slice_budget (ν := ν) axis (Jfield ν (V t₀) u q) (Sfield ν (V t₀) u w q qi)
    (energyRate ν (V t₀) (Vt t₀)) (energyDensity ν (V t₀)) (dissDensity ν u)
    (fluxDensity ν (V t₀) q) hJ hcS hS hline hd he hdis hf hbal
  rw [← hb]
  exact hE

end GaussianFlux



end Problem
