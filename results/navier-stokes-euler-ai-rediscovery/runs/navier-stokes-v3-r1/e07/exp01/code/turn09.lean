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

open MeasureTheory Filter Set
open scoped Topology

private abbrev PressureSpace := EuclideanSpace ℝ (Fin 3)

private theorem remote_kernel_bound {x y : PressureSpace} {R C k : ℝ}
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R/2) (hy : R ≤ ‖y‖)
    (hk : |k| * ‖x-y‖^3 ≤ C) :
    |k| ≤ (32*C/R) * ((1 + ‖y‖)^2)⁻¹ := by
  have hd := norm_sub_norm_le y x
  rw [norm_sub_rev] at hd
  have hdist : ‖y‖ ≤ 2*‖x-y‖ := by linarith
  have hgeom : R*(1 + ‖y‖)^2 ≤ 32*‖x-y‖^3 := calc
    _ ≤ ‖y‖*(2*‖y‖)^2 :=
      mul_le_mul hy (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (sq_nonneg _) (norm_nonneg y)
    _ = 4*‖y‖^3 := by ring
    _ ≤ 4*(2*‖x-y‖)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 3) (by norm_num)
    _ = _ := by ring
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by linarith : 0 < R)]
  nlinarith only [mul_le_mul_of_nonneg_left hgeom (abs_nonneg k), hk]

private theorem remote_weight_integrable :
    Integrable (fun y : PressureSpace => (((1 + ‖y‖)^2)⁻¹)^2) := by
  have hi : Integrable (fun y : PressureSpace => (1 + ‖y‖)^(-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num [PressureSpace])
  refine hi.congr (Eventually.of_forall fun y => ?_)
  change (1 + ‖y‖)^(-(4 : ℝ)) = (((1 + ‖y‖)^2)⁻¹)^2
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, inv_pow, ← pow_mul]

theorem pressure_remote_tail {x : PressureSpace} {R C : ℝ}
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R/2) (hC : 0 ≤ C)
    (A B k g : PressureSpace → ℝ)
    (hA : Integrable (fun y => A y^4)) (hB : Integrable (fun y => B y^2))
    (hg : AEStronglyMeasurable g volume)
    (hk : ∀ y, R ≤ ‖y‖ → |k y| * ‖x-y‖^3 ≤ C)
    (hprod : ∀ y, R ≤ ‖y‖ → ‖g y‖ ≤ |k y| * (A y + B y)^2) :
    ‖∫ y in {y | R ≤ ‖y‖}, g y‖ ≤
      (32*C/R) * ∫ y, (((1 + ‖y‖)^2)⁻¹)^2 + A y^4 + 2*B y^2 := by
  let s := {y : PressureSpace | R ≤ ‖y‖}
  let w (y : PressureSpace) : ℝ := ((1 + ‖y‖)^2)⁻¹
  let m (y : PressureSpace) := (32*C/R)*(w y^2 + A y^4 + 2*B y^2)
  have hc : 0 ≤ 32*C/R := div_nonneg (by positivity) (by linarith)
  have hm : Integrable m :=
    ((remote_weight_integrable.add hA).add (hB.const_mul 2)).const_mul _
  have hs : MeasurableSet s := measurableSet_le measurable_const continuous_norm.measurable
  have hdom : ∀ᵐ y ∂volume.restrict s, ‖g y‖ ≤ m y := by
    filter_upwards [ae_restrict_mem (μ := volume) hs] with y hy
    have hy' : R ≤ ‖y‖ := hy
    have hw₀ : 0 ≤ w y := by dsimp [w]; positivity
    have hw₁ : w y ≤ 1 := by
      change ((1 + ‖y‖)^2)⁻¹ ≤ 1
      apply inv_le_one_of_one_le₀
      nlinarith only [norm_nonneg y, sq_nonneg ‖y‖]
    have hsq : w y * (A y + B y)^2 ≤ w y^2 + A y^4 + 2*B y^2 := by
      nlinarith only [mul_nonneg hw₀ (sq_nonneg (A y - B y)), sq_nonneg (w y - A y^2),
        mul_le_mul_of_nonneg_right hw₁ (sq_nonneg (B y))]
    calc
      ‖g y‖ ≤ |k y| * (A y + B y)^2 := hprod y hy'
      _ ≤ ((32*C/R)*w y) * (A y + B y)^2 :=
        mul_le_mul_of_nonneg_right (remote_kernel_bound hR hx hy' (hk y hy')) (sq_nonneg _)
      _ = (32*C/R)*(w y * (A y + B y)^2) := mul_assoc _ _ _
      _ ≤ m y := mul_le_mul_of_nonneg_left hsq hc
  have hi : Integrable g (volume.restrict s) := hm.integrableOn.mono' hg.restrict hdom
  calc
    _ ≤ ∫ y in s, ‖g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in s, m y := integral_mono_ae hi.norm hm.integrableOn hdom
    _ ≤ ∫ y, m y := setIntegral_le_integral hm (Eventually.of_forall fun y => by
      dsimp [m]; exact mul_nonneg hc (by positivity))
    _ = _ := by unfold m w; rw [integral_const_mul]

theorem transfer_terminal_test_trace
    {F : ℕ → ℝ → ℝ} {U ω : ℝ → ℝ}
    (hU : ∀ t ∈ Ioo (-1 : ℝ) 0, Tendsto (fun n => F n t) atTop (𝓝 (U t)))
    (hend : Tendsto (fun n => F n 0) atTop (𝓝 0))
    (hmod : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ᶠ n in atTop, |F n t - F n 0| ≤ ω t)
    (hω : Tendsto ω (𝓝[<] 0) (𝓝 0)) :
    Tendsto U (𝓝[<] 0) (𝓝 0) := by
  have hpoint (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 0) : |U t| ≤ ω t := by
    have h := le_of_tendsto ((hU t ht).sub hend).abs (hmod t ht)
    simpa only [sub_zero] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlo : Ioi (-1 : ℝ) ∈ 𝓝[<] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [hlo, self_mem_nhdsWithin, hω.eventually_lt_const hε] with t hl hr he
  simpa only [Real.dist_eq, sub_zero] using (hpoint t ⟨hl, hr⟩).trans_lt he

#check MeasureTheory.integral_comp_smul
#check MeasureTheory.integral_add_left_eq_self
#check MeasureTheory.Measure.addHaar_smul



end Problem
