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

open MeasureTheory

private theorem cutoff_flux_scalar_aux {a L r s d : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) (hd : |d| ≤ L * s) :
    |2 * r ^ 3 * s ^ 2 * d| ≤
      (3 / 2 : ℝ) * a * s ^ 2 + L ^ 4 / (2 * a ^ 3) * (r ^ 2 * s) ^ 6 := by
  let y : ℝ := L * r ^ 3 * s
  have hquart : 4 * a ^ 3 * y ≤ 3 * a ^ 4 + y ^ 4 := by
    apply sub_nonneg.mp
    calc
      0 ≤ (a - y) ^ 2 * ((a + y) ^ 2 + 2 * a ^ 2) := by positivity
      _ = 3 * a ^ 4 + y ^ 4 - 4 * a ^ 3 * y := by ring
  have hp : 0 ≤ 2 * r ^ 3 * s ^ 2 := by positivity
  calc
    |2 * r ^ 3 * s ^ 2 * d| = (2 * r ^ 3 * s ^ 2) * |d| := by
      rw [abs_mul, abs_of_nonneg hp]
    _ ≤ (2 * r ^ 3 * s ^ 2) * (L * s) := mul_le_mul_of_nonneg_left hd hp
    _ = 2 * s ^ 2 * y := by dsimp only [y]; ring
    _ ≤ (3 * a ^ 4 * s ^ 2 + L ^ 4 * (r ^ 2 * s) ^ 6) / (2 * a ^ 3) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * a ^ 3)).2
      calc
        _ = s ^ 2 * (4 * a ^ 3 * y) := by ring
        _ ≤ s ^ 2 * (3 * a ^ 4 + y ^ 4) := mul_le_mul_of_nonneg_left hquart (sq_nonneg s)
        _ = _ := by dsimp only [y]; ring
    _ = _ := by field_simp [ha.ne'] <;> ring

private theorem cutoff_flux_integral_aux
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r s d : X → ℝ} {L B δ : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hr : ∀ x, 0 ≤ r x)
    (hd : ∀ x, |d x| ≤ L * s x)
    (hU : Integrable (fun x => s x ^ 2) μ)
    (hV : Integrable (fun x => (r x ^ 2 * s x) ^ 6) μ)
    (hmeas : AEStronglyMeasurable (fun x => |2 * r x ^ 3 * s x ^ 2 * d x|) μ)
    (hlocal : (∫ x, (r x ^ 2 * s x) ^ 6 ∂μ) ≤ B ^ 3) :
    Integrable (fun x => |2 * r x ^ 3 * s x ^ 2 * d x|) μ ∧
    (∫ x, |2 * r x ^ 3 * s x ^ 2 * d x| ∂μ) ≤
      (3 / 2 : ℝ) * δ * B * (∫ x, s x ^ 2 ∂μ) + L ^ 4 / (2 * δ ^ 3) := by
  let U : X → ℝ := fun x => s x ^ 2
  let V : X → ℝ := fun x => (r x ^ 2 * s x) ^ 6
  let J : X → ℝ := fun x => |2 * r x ^ 3 * s x ^ 2 * d x|
  let a : ℝ := δ * B
  let c : ℝ := (3 / 2 : ℝ) * a
  let b : ℝ := L ^ 4 / (2 * a ^ 3)
  have ha : 0 < a := mul_pos hδ hB
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hm (x : X) : J x ≤ c * U x + b * V x :=
    cutoff_flux_scalar_aux ha (hr x) (hd x)
  have h₁ : Integrable (fun x => c * U x) μ := hU.const_mul c
  have h₂ : Integrable (fun x => b * V x) μ := hV.const_mul b
  have hJ : Integrable J μ := by
    apply (h₁.add h₂).mono' hmeas
    apply Filter.Eventually.of_forall
    intro x
    change ‖J x‖ ≤ c * U x + b * V x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ J x from abs_nonneg _)]
    exact hm x
  have hcoef : b * B ^ 3 = L ^ 4 / (2 * δ ^ 3) := by
    dsimp only [b, a]
    field_simp [hB.ne', hδ.ne'] <;> ring
  refine ⟨hJ, ?_⟩
  calc
    (∫ x, J x ∂μ) ≤ ∫ x, (c * U x + b * V x) ∂μ :=
      integral_mono hJ (h₁.add h₂) hm
    _ = c * (∫ x, U x ∂μ) + b * (∫ x, V x ∂μ) := by
      rw [integral_add h₁ h₂]
      simp only [integral_const_mul]
    _ ≤ c * (∫ x, U x ∂μ) + b * B ^ 3 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hlocal hb)
    _ = _ := by simp only [hcoef, c, a, U, mul_assoc (3 / 2 : ℝ) δ B]

private abbrev FluxSpace := EuclideanSpace ℝ (Fin 3)

private theorem cutoff_sixth_integrable_aux {φ s : FluxSpace → ℝ}
    (hc : HasCompactSupport φ) (hφ : Continuous φ) (hs : Continuous s) :
    Integrable (fun x => (φ x ^ 2 * s x) ^ 6) := by
  have h : Continuous (fun x => (φ x ^ 2 * s x) ^ 6) :=
    ((hφ.pow 2).mul hs).pow 6
  apply h.integrable_of_hasCompactSupport
  change IsCompact (closure (Function.support (fun x => (φ x ^ 2 * s x) ^ 6)))
  apply IsCompact.of_isClosed_subset
    (show IsCompact (closure (Function.support φ)) from hc) isClosed_closure
  apply closure_mono
  intro x hx hz
  exact hx (by simp [hz])

set_option maxHeartbeats 800000 in
theorem quartic_cutoff_kinetic_flux_absorption
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : Continuous u) (hu₂ : Integrable (fun x => ‖u x‖ ^ 2))
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hφ₀ : ∀ x, 0 ≤ φ x)
    {L B δ : ℝ} (hL : 0 ≤ L) (hB : 0 < B) (hδ : 0 < δ)
    (hslope : ∀ x, ‖fderiv ℝ φ x‖ ≤ L)
    (hlocal : (∫ x, (φ x ^ 2 * ‖u x‖) ^ 6) ≤ B ^ 3) :
    Integrable (fun x => |2 * φ x ^ 3 * ‖u x‖ ^ 2 * (fderiv ℝ φ x) (u x)|) ∧
    (∫ x, |2 * φ x ^ 3 * ‖u x‖ ^ 2 * (fderiv ℝ φ x) (u x)|) ≤
      (3 / 2 : ℝ) * δ * B * (∫ x, ‖u x‖ ^ 2) + L ^ 4 / (2 * δ ^ 3) := by
  let d : FluxSpace → ℝ := fun x => (fderiv ℝ φ x) (u x)
  have hcD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hcd : Continuous d := by
    change Continuous (fun x => (fderiv ℝ φ x) (u x))
    first | exact hcD.clm_apply hu | fun_prop
  have htwo : Continuous (fun _ : FluxSpace => (2 : ℝ)) := continuous_const
  have hJ : Continuous (fun x => |2 * φ x ^ 3 * ‖u x‖ ^ 2 * d x|) :=
    (((htwo.mul (hφ.continuous.pow 3)).mul (hu.norm.pow 2)).mul hcd).abs
  apply cutoff_flux_integral_aux (μ := volume) (r := φ) (s := fun x => ‖u x‖)
    (d := d) (L := L) (B := B) (δ := δ) hB hδ hφ₀ _ hu₂
    (cutoff_sixth_integrable_aux hc hφ.continuous hu.norm) hJ.aestronglyMeasurable hlocal
  intro x
  change |(fderiv ℝ φ x) (u x)| ≤ L * ‖u x‖
  simpa only [Real.norm_eq_abs] using
    ((fderiv ℝ φ x).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right (hslope x) (norm_nonneg (u x)))



end Problem
