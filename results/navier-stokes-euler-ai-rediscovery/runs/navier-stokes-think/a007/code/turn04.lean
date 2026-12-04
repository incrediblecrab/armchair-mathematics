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

section

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian RealInnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
theorem NSGlobalSol.hasDerivWithinAt_cutoff_energy
    {ν : ℝ} {u₀ : V₃ → V₃} {f v : V₃ → ℝ → V₃} {p : V₃ → ℝ → ℝ}
    (h : NSGlobalSol ν u₀ f v p) {φ : V₃ → ℝ} {x : V₃}
    (hφ : DifferentiableAt ℝ φ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => φ x * (‖v x s‖ ^ 2 / 2))
      (φ x * (ν * ⟪v x t, Δ (v · t) x⟫_ℝ + ⟪v x t, f x t⟫_ℝ) +
        (‖v x t‖ ^ 2 / 2 + p x t) * fderiv ℝ φ x (v x t) -
        divR (fun y => (φ y * (‖v y t‖ ^ 2 / 2 + p y t)) • v y t) x)
      (Ici 0) t := by
  classical
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {a : V₃ → ℝ → F} (ha : ContDiffOn ℝ ∞ (↿a) (univ ×ˢ Ici 0)) :
      DifferentiableAt ℝ (a · t) x := by
    have hm : MapsTo (fun y : V₃ => (y, t)) univ (univ ×ˢ Ici 0) :=
      fun y _ => ⟨mem_univ y, ht⟩
    exact (contDiffOn_univ.mp (ha.comp (by fun_prop) hm)).differentiable (by simp) x
  have dv := slice h.velocity_smooth
  have dp := slice h.pressure_smooth
  have hm : MapsTo (fun s : ℝ => (x, s)) (Ici 0) (univ ×ˢ Ici 0) :=
    fun _ hs => ⟨mem_univ x, hs⟩
  have dt : DifferentiableWithinAt ℝ (v x) (Ici 0) t :=
    (h.velocity_smooth.comp (by fun_prop) hm).differentiableOn (by simp) t ht
  let Q : V₃ → ℝ := fun z => ‖z‖ ^ 2 / 2
  have hQ (z : V₃) : HasFDerivAt Q (innerSL ℝ z) z := by
    have hs : HasFDerivAt (fun y : V₃ => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
      first
      | exact hasFDerivAt_norm_sq z
      | simpa [two_smul] using (hasFDerivAt_norm_sq z)
      | simpa [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    convert hs.const_smul ((2 : ℝ)⁻¹) using 1
    · funext y
      change ‖y‖ ^ 2 / 2 = (2 : ℝ)⁻¹ * ‖y‖ ^ 2
      ring
    · norm_num [smul_smul]
  let w := v x t
  let H : V₃ → ℝ := fun y => Q (v y t) + p y t
  let g : V₃ → ℝ := fun y => φ y * H y
  have dH := ((hQ w).comp x dv.hasFDerivAt).add dp.hasFDerivAt
  have dg := hφ.hasFDerivAt.mul dH
  have hgw : fderiv ℝ g x w =
      φ x * (⟪w, fderiv ℝ (v · t) x w⟫_ℝ + fderiv ℝ (p · t) x w) +
        H x * fderiv ℝ φ x w := by
    rw [show fderiv ℝ g x = _ from dg.fderiv]
    simp [H, Function.comp_apply, smul_eq_mul, add_comm] <;> ring
  have hdiv : divR (fun y => g y • v y t) x = fderiv ℝ g x w := by
    have hz : LinearMap.trace ℝ V₃ (fderiv ℝ (v · t) x).toLinearMap = 0 :=
      h.div_free x t ht
    have hr : LinearMap.trace ℝ V₃ ((fderiv ℝ g x).toLinearMap.smulRight w) =
        fderiv ℝ g x w := by simp
    have hg : DifferentiableAt ℝ g x := dg.differentiableAt
    change LinearMap.trace ℝ V₃
      (fderiv ℝ (g • (fun y : V₃ => v y t)) x).toLinearMap = fderiv ℝ g x w
    rw [(hg.hasFDerivAt.smul dv.hasFDerivAt).fderiv]
    change LinearMap.trace ℝ V₃
      (g x • (fderiv ℝ (v · t) x).toLinearMap +
        (fderiv ℝ g x).toLinearMap.smulRight w) = _
    simp only [map_add, map_smul, hz, hr, smul_zero, zero_add]
  have hpwork : fderiv ℝ (p · t) x w = ⟪w, gradient (p · t) x⟫_ℝ := by
    rw [← real_inner_comm w]
    symm
    change ((InnerProductSpace.toDual ℝ V₃) (gradient (p · t) x)) w = _
    simp [gradient]
  have he :
      ⟪w, derivWithin (v x) (Ici 0) t⟫_ℝ + ⟪w, fderiv ℝ (v · t) x w⟫_ℝ =
        ν * ⟪w, Δ (v · t) x⟫_ℝ - ⟪w, gradient (p · t) x⟫_ℝ + ⟪w, f x t⟫_ℝ := by
    simpa only [inner_add_right, inner_sub_right, real_inner_smul_right] using
      congrArg (fun z : V₃ => ⟪w, z⟫_ℝ) (h.equation x t ht)
  have hk : HasDerivWithinAt (fun s => Q (v x s))
      ⟪w, derivWithin (v x) (Ici 0) t⟫_ℝ (Ici 0) t :=
    (hQ w).comp_hasDerivWithinAt t dt.hasDerivWithinAt
  change HasDerivWithinAt (fun s => φ x * Q (v x s))
    (φ x * (ν * ⟪w, Δ (v · t) x⟫_ℝ + ⟪w, f x t⟫_ℝ) +
      H x * fderiv ℝ φ x w - divR (fun y => g y • v y t) x) (Ici 0) t
  rw [hdiv, hgw, hpwork]
  convert hk.const_mul (φ x) using 1
  linear_combination -(φ x) * he

set_option maxHeartbeats 2000000 in
private theorem cutoff_time_derivative_continuous {U J : V₃ × ℝ → ℝ}
    (hU : ContDiffOn ℝ ∞ U (univ ×ˢ Ici 0))
    (hpt : ∀ x s, 0 ≤ s →
      HasDerivWithinAt (fun r => U (x,r)) (J (x,s)) (Ici 0) s) :
    ContinuousOn J (univ ×ˢ Ici 0) := by
  let S : Set (V₃ × ℝ) := univ ×ˢ Ici 0
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := by
    first | exact uniqueDiffOn_Ici _ | exact uniqueDiffOn_Ici _ _ | exact?
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hDU : ContinuousOn (fderivWithin ℝ U S) S := by
    first
    | exact hU.continuousOn_fderivWithin hS (by simp)
    | exact hU.continuousOn_fderivWithin (by simp) hS
  have hJ₀ : ContinuousOn (fun z => fderivWithin ℝ U S z ((0 : V₃),(1 : ℝ))) S := by
    first | exact hDU.clm_apply continuousOn_const | fun_prop
  apply hJ₀.congr
  rintro ⟨x,s⟩ hz
  have hs : 0 ≤ s := hz.2
  have hl : HasDerivAt (fun r : ℝ => (x,r)) ((0 : V₃),(1 : ℝ)) s := by
    first
    | exact (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    | exact (hasDerivAt_const s x).prod (hasDerivAt_id s)
    | fun_prop
  have hm : MapsTo (fun r : ℝ => (x,r)) (Ici 0) S :=
    fun _ hr => ⟨mem_univ _, hr⟩
  have d := (hU.differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have d' : HasDerivWithinAt (fun r => U (x,r))
      (fderivWithin ℝ U S (x,s) (0,1)) (Ici 0) s := by
    first
    | exact d.comp_hasDerivWithinAt s hl.hasDerivWithinAt hm
    | exact d.comp_hasDerivWithinAt s hm hl.hasDerivWithinAt
  have he := ((hpt x s hs).derivWithin (hu s hs)).symm.trans (d'.derivWithin (hu s hs))
  first | exact he | exact he.symm

set_option maxHeartbeats 3000000 in
private theorem cutoff_time_integral {U J : V₃ × ℝ → ℝ}
    (hU : ContinuousOn U (univ ×ˢ Ici 0)) (hJ : ContinuousOn J (univ ×ˢ Ici 0))
    (hpt : ∀ x s, 0 ≤ s →
      HasDerivWithinAt (fun r => U (x,r)) (J (x,s)) (Ici 0) s)
    {K : Set V₃} (hK : IsCompact K) {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Icc 0 T, ∫ x in K, J (x,s)) =
      (∫ x in K, U (x,T)) - ∫ x in K, U (x,0) := by
  classical
  have hrect : ContinuousOn J (K ×ˢ Icc 0 T) :=
    hJ.mono (fun z hz => ⟨mem_univ _, hz.2.1⟩)
  have hi₀ : IntegrableOn J (K ×ˢ Icc 0 T)
      ((volume : Measure V₃).prod (volume : Measure ℝ)) := by
    first
    | exact hrect.integrableOn_compact (hK.prod isCompact_Icc)
    | exact (hK.prod isCompact_Icc).integrableOn_of_continuousOn hrect
  have hi : Integrable J ((volume.restrict K).prod (volume.restrict (Icc 0 T))) := by
    first
    | simpa only [Measure.prod_restrict, IntegrableOn] using hi₀
    | rw [Measure.prod_restrict hK.measurableSet measurableSet_Icc]; exact hi₀
    | simpa only [IntegrableOn, Measure.restrict_prod_eq_prod_restrict] using hi₀
    | convert hi₀ using 1 <;> exact?
  have htime (x : V₃) :
      (∫ s in Icc 0 T, J (x,s)) = U (x,T) - U (x,0) := by
    have path : Continuous (fun s : ℝ => (x,s)) := by fun_prop
    have hm : MapsTo (fun s : ℝ => (x,s)) (Icc 0 T) (univ ×ˢ Ici 0) :=
      fun _ hs => ⟨mem_univ _, hs.1⟩
    have hc : ContinuousOn (fun s => U (x,s)) (Icc 0 T) :=
      hU.comp path.continuousOn hm
    have hc' : ContinuousOn (fun s => J (x,s)) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact hJ.comp path.continuousOn hm
    have hint : IntervalIntegrable (fun s => J (x,s)) volume 0 T := by
      first | exact hc'.intervalIntegrable | exact hc'.intervalIntegrable volume
    have he : (∫ s in (0 : ℝ)..T, J (x,s)) = U (x,T) - U (x,0) := by
      first
      | refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hc ?_ hint
        intro s hs
        have hs0 : 0 ≤ s := by first | exact hs.1 | exact le_of_lt hs.1
        apply (hpt x s hs0).mono
        intro r hr
        first | exact hs0.trans (le_of_lt hr) | exact hs0.trans hr | exact hr.1
      | refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc ?_ hint
        intro s hs
        exact (hpt x s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    rw [intervalIntegral.integral_of_le hT] at he
    simpa only [integral_Icc_eq_integral_Ioc] using he
  have hslice (s : ℝ) (hs : 0 ≤ s) : IntegrableOn (fun x => U (x,s)) K := by
    have path : Continuous (fun x : V₃ => (x,s)) := by fun_prop
    have hm : MapsTo (fun x : V₃ => (x,s)) K (univ ×ˢ Ici 0) :=
      fun x _ => ⟨mem_univ x, hs⟩
    have hc : ContinuousOn (fun x => U (x,s)) K := hU.comp path.continuousOn hm
    first | exact hc.integrableOn_compact hK | exact hK.integrableOn_of_continuousOn hc
  calc
    _ = ∫ x in K, ∫ s in Icc 0 T, J (x,s) := by
      first
      | exact (integral_integral_swap (f := fun x s => J (x,s)) hi).symm
      | exact integral_integral_swap (f := fun x s => J (x,s)) hi
    _ = ∫ x in K, (U (x,T) - U (x,0)) := by simp_rw [htime]
    _ = _ := integral_sub (hslice T hT) (hslice 0 le_rfl)

set_option maxHeartbeats 2000000 in
theorem NSGlobalSol.integral_cutoff_energy_balance
    {ν : ℝ} {u₀ : V₃ → V₃} {f v : V₃ → ℝ → V₃} {p : V₃ → ℝ → ℝ}
    (h : NSGlobalSol ν u₀ f v p) {φ : V₃ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {K : Set V₃} (hK : IsCompact K) {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Icc 0 T, ∫ x in K,
      (φ x * (ν * ⟪v x s, Δ (v · s) x⟫_ℝ + ⟪v x s, f x s⟫_ℝ) +
        (‖v x s‖ ^ 2 / 2 + p x s) * fderiv ℝ φ x (v x s) -
        divR (fun y => (φ y * (‖v y s‖ ^ 2 / 2 + p y s)) • v y s) x)) =
      (∫ x in K, φ x * (‖v x T‖ ^ 2 / 2)) -
        ∫ x in K, φ x * (‖u₀ x‖ ^ 2 / 2) := by
  let S : Set (V₃ × ℝ) := univ ×ˢ Ici 0
  let U : V₃ × ℝ → ℝ := fun z => φ z.1 * (‖v z.1 z.2‖ ^ 2 / 2)
  let J : V₃ × ℝ → ℝ := fun (x,s) =>
    φ x * (ν * ⟪v x s, Δ (v · s) x⟫_ℝ + ⟪v x s, f x s⟫_ℝ) +
      (‖v x s‖ ^ 2 / 2 + p x s) * fderiv ℝ φ x (v x s) -
      divR (fun y => (φ y * (‖v y s‖ ^ 2 / 2 + p y s)) • v y s) x
  have hpt (x : V₃) (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun r => U (x,r)) (J (x,s)) (Ici 0) s :=
    h.hasDerivWithinAt_cutoff_energy (hφ.differentiable (by simp) x) hs
  have hU : ContDiffOn ℝ ∞ U S := by
    have hv : ContDiffOn ℝ ∞ (fun z : V₃ × ℝ => v z.1 z.2) S := h.velocity_smooth
    have hn : ContDiff ℝ ∞ (fun w : V₃ => ‖w‖ ^ 2) := by
      first
      | exact contDiff_norm_sq
      | exact contDiff_norm_sq ℝ
      | simpa only [real_inner_self_eq_norm_sq] using
          (show ContDiff ℝ ∞ (fun w : V₃ => ⟪w,w⟫_ℝ) by fun_prop)
    have hn' : ContDiffOn ℝ ∞ (fun z : V₃ × ℝ => ‖v z.1 z.2‖ ^ 2) S :=
      hn.comp_contDiffOn hv
    have hφ' : ContDiffOn ℝ ∞ (fun z : V₃ × ℝ => φ z.1) S :=
      (hφ.comp contDiff_fst).contDiffOn
    simpa only [U, div_eq_mul_inv] using
      hφ'.mul (hn'.mul (show ContDiffOn ℝ ∞ (fun _ : V₃ × ℝ => (2 : ℝ)⁻¹) S
        from contDiffOn_const))
  have hJ : ContinuousOn J S := cutoff_time_derivative_continuous hU hpt
  have he := cutoff_time_integral (U := U) (J := J) hU.continuousOn hJ hpt hK hT
  simpa only [J, U, h.initial_condition] using he

end



end Problem
