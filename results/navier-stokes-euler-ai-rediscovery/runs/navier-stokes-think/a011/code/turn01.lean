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

local notation "FluxSpace" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 2400000 in
theorem septic_shifted_flux_absorption
    {v : FluxSpace → FluxSpace} {χ k : FluxSpace → ℝ}
    (hv : Continuous v) (hχ : Continuous χ)
    (hk : Integrable k) (hk₀ : ∀ z, 0 ≤ k z)
    {E D : ℝ} (hE : 0 < E) (hD : 0 ≤ D)
    (hu : Integrable (fun y => ‖v y‖ ^ 2))
    (he : (∫ y, ‖v y‖ ^ 2) ≤ E)
    (hw : Integrable (fun y => (χ y ^ 4 * ‖v y‖) ^ 6))
    (hd : (∫ y, (χ y ^ 4 * ‖v y‖) ^ 6) ≤ D ^ 3) :
    let J := fun z : FluxSpace =>
      ∫ y : FluxSpace, ‖v (y + z)‖ * ‖v y‖ ^ 2 * χ y ^ 6
    Integrable (fun z => k z * J z) ∧
      ∀ ε : ℝ, 0 < ε →
        (∫ z, k z * J z) ≤ ε * D + (∫ z, k z) ^ 4 * E ^ 3 / ε ^ 3 := by
  classical
  let U := fun y : FluxSpace => ‖v y‖ ^ 2
  let W := fun y : FluxSpace => (χ y ^ 4 * ‖v y‖) ^ 6
  let F := fun z y : FluxSpace => ‖v (y + z)‖ * ‖v y‖ ^ 2 * χ y ^ 6
  let J := fun z : FluxSpace => ∫ y, F z y
  change Integrable (fun z => k z * J z) ∧ ∀ ε : ℝ, 0 < ε →
    (∫ z, k z * J z) ≤ ε * D + (∫ z, k z) ^ 4 * E ^ 3 / ε ^ 3
  have hU : Integrable U := hu
  have hW : Integrable W := hw
  have htr (z : FluxSpace) : Integrable (fun y => U (y + z)) := by
    first
    | exact hU.comp_add_right z
    | exact (measurePreserving_add_right volume z).integrable_comp_of_integrable hU
    | exact (measurePreserving_add_right (μ := volume) z).integrable_comp_of_integrable hU
    | exact (integrable_add_right_iff (μ := volume)).2 hU
    | exact?
  have hshift (z : FluxSpace) : (∫ y, U (y + z)) = ∫ y, U y := by
    first
    | exact integral_add_right_eq_self U z
    | exact integral_add_right_eq_self volume U z
    | simpa only [integral_add_right_eq_self]
  have hF₀ (z y : FluxSpace) : 0 ≤ F z y := by dsimp [F]; positivity
  -- Two completed squares give the weighted Hölder estimate without dividing
  -- by the sixth moment, which can vanish even when the velocity is nonzero.
  have point (z y : FluxSpace) (a b : ℝ) :
      (4 * a ^ 3 * b) * F z y ≤
        (2 * a ^ 4) * U (y + z) + a ^ 4 * U y + b ^ 4 * W y := by
    dsimp [F, U, W]
    nlinarith only
      [sq_nonneg (a ^ 2 * ‖v (y + z)‖ - a * b * ‖v y‖ ^ 2 * χ y ^ 6),
       sq_nonneg (a ^ 2 * ‖v y‖ - b ^ 2 * (χ y ^ 4 * ‖v y‖) ^ 3)]
  have major (z : FluxSpace) (a b : ℝ) :
      Integrable (fun y => (2 * a ^ 4) * U (y + z) + a ^ 4 * U y + b ^ 4 * W y) :=
    (((htr z).const_mul (2 * a ^ 4)).add (hU.const_mul (a ^ 4))).add
      (hW.const_mul (b ^ 4))
  have hF (z : FluxSpace) : Integrable (F z) := by
    have hc : Continuous (F z) := by dsimp [F]; fun_prop
    refine (major z 1 1).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ z y)]
    linarith only [point z y 1 1, hF₀ z y]
  have weighted (z : FluxSpace) (a b : ℝ) :
      (4 * a ^ 3 * b) * J z ≤ (3 * a ^ 4) * E + b ^ 4 * D ^ 3 := by
    have h₁ := (htr z).const_mul (2 * a ^ 4)
    have h₂ := hU.const_mul (a ^ 4)
    have h₃ := hW.const_mul (b ^ 4)
    have h₁₂ : Integrable (fun y => (2 * a ^ 4) * U (y + z) + a ^ 4 * U y) :=
      h₁.add h₂
    calc
      _ = ∫ y, (4 * a ^ 3 * b) * F z y := by simp only [J, integral_const_mul]
      _ ≤ ∫ y, (2 * a ^ 4) * U (y + z) + a ^ 4 * U y + b ^ 4 * W y :=
        integral_mono ((hF z).const_mul _) (major z a b) (fun y => point z y a b)
      _ = (3 * a ^ 4) * (∫ y, U y) + b ^ 4 * (∫ y, W y) := by
        rw [integral_add h₁₂ h₃, integral_add h₁ h₂]
        simp only [integral_const_mul, hshift]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
        (mul_le_mul_of_nonneg_left hd (by positivity))
  have quartic (z : FluxSpace) : J z ^ 4 ≤ E ^ 3 * D ^ 3 := by
    by_contra! h
    have hpos := mul_pos hE (sub_pos.mpr h)
    nlinarith only [weighted z (J z) E, hpos]
  have unpow {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) : a ≤ b := by
    by_contra! hlt
    apply (not_lt_of_ge h)
    gcongr
  let B := Real.sqrt (Real.sqrt (E ^ 3 * D ^ 3))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB₄ : B ^ 4 = E ^ 3 * D ^ 3 := calc
    _ = (B ^ 2) ^ 2 := by ring
    _ = _ := by
      rw [show B ^ 2 = Real.sqrt (E ^ 3 * D ^ 3) from Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
  have hJB (z : FluxSpace) : J z ≤ B := unpow hB (hB₄ ▸ quartic z)
  have hJ₀ (z : FluxSpace) : 0 ≤ J z := integral_nonneg (hF₀ z)
  have hJm : AEStronglyMeasurable J volume := by
    have hc : Continuous (fun q : FluxSpace × FluxSpace => F q.1 q.2) := by
      dsimp [F]; fun_prop
    first
    | exact hc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    | exact hc.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    | exact hc.aestronglyMeasurable.integral_prod_right'
    | exact hc.aestronglyMeasurable.integral_prod_right
    | dsimp [J, F]; fun_prop
  have hKi : Integrable (fun z => k z * J z) := by
    refine (hk.mul_const B).mono' (hk.aestronglyMeasurable.mul hJm)
      (Filter.Eventually.of_forall ?_)
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk₀ z) (hJ₀ z))]
    exact mul_le_mul_of_nonneg_left (hJB z) (hk₀ z)
  refine ⟨hKi, ?_⟩
  intro ε hε
  let m := ∫ z, k z
  let r := m ^ 4 * E ^ 3 / ε ^ 3
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpow : (m * B) ^ 4 ≤ (ε * D + r) ^ 4 := calc
    (m * B) ^ 4 = (ε * D) ^ 3 * r := by
      rw [mul_pow, hB₄]
      dsimp only [r]
      field_simp [hε.ne'] <;> ring
    _ ≤ (ε * D + r) ^ 3 * (ε * D + r) :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg hε.le hD) (le_add_of_nonneg_right hr) 3)
        (le_add_of_nonneg_left (mul_nonneg hε.le hD)) hr (by positivity)
    _ = _ := by ring
  calc
    (∫ z, k z * J z) ≤ ∫ z, k z * B :=
      integral_mono hKi (hk.mul_const B) (fun z => mul_le_mul_of_nonneg_left (hJB z) (hk₀ z))
    _ = m * B := by simp only [m, integral_mul_const]
    _ ≤ ε * D + r := unpow (add_nonneg (mul_nonneg hε.le hD) hr) hpow



end Problem
