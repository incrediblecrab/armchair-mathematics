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

open MeasureTheory Set ContDiff InnerProductSpace
open scoped Laplacian

private abbrev X := EuclideanSpace ℝ (Fin 3)

theorem normalization_spatial_scale (u : X → X) (hu : Continuous u)
    (a b : ℝ) (hb : 0 < b) :
    (eLpNorm (fun x : X => a • u (b • x)) 2 volume).toReal =
      |a| / (b * Real.sqrt b) * (eLpNorm u 2 volume).toReal := by
  have hdim : Module.finrank ℝ X = 3 := by simp [X]
  have hm : AEMeasurable (fun x : X => b • x) volume := by fun_prop
  have hc : ENNReal.ofReal ((b ^ 3)⁻¹) ≠ 0 := by positivity
  have hroot : ((b ^ 3)⁻¹) ^ (1 / 2 : ℝ) = (b * Real.sqrt b)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, show b ^ 3 = b ^ 2 * b by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]
  change (eLpNorm (a • (u ∘ (fun x : X => b • x))) 2 volume).toReal = _
  rw [eLpNorm_const_smul, ← eLpNorm_map_measure hu.aestronglyMeasurable hm,
    Measure.map_addHaar_smul volume hb.ne', hdim, abs_of_pos (inv_pos.mpr (pow_pos hb 3)),
    eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    show (1 / (2 : ENNReal)).toReal = 1 / 2 by norm_num,
    ENNReal.toReal_ofReal (by positivity), hroot]
  simp [Real.norm_eq_abs, div_eq_mul_inv, mul_assoc]

theorem normalization_force_scale {f : X → ℝ → X} (hf : AdmissibleForce f)
    (a b k : ℝ) (hb : 0 < b) (hk : 0 < k) :
    (∫ s in Ici (0 : ℝ), (eLpNorm (fun x : X => a • f (b • x) (k*s)) 2 volume).toReal) =
    |a| / (b * Real.sqrt b) / k *
      ∫ t in Ici (0 : ℝ), (eLpNorm (fun x => f x t) 2 volume).toReal := by
  simp only [integral_Ici_eq_integral_Ioi]
  calc
    _ = ∫ s in Ioi (0 : ℝ), |a| / (b * Real.sqrt b) *
          (eLpNorm (fun x => f x (k*s)) 2 volume).toReal := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      exact normalization_spatial_scale _
        (Problem.force_slice_continuous hf (mul_nonneg hk.le (le_of_lt hs))) a b hb
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi
        (fun t => (eLpNorm (fun x => f x t) 2 volume).toReal) 0 hk, mul_zero, smul_eq_mul]
      ring

noncomputable def normalizationBudget (u : X → X) (f : X → ℝ → X) : ℝ :=
  (eLpNorm u 2 volume).toReal + ∫ t in Ici (0 : ℝ), (eLpNorm (fun x => f x t) 2 volume).toReal

theorem normalization_budget_scale {u : X → X} {f : X → ℝ → X}
    (hu : AdmissibleInit u) (hf : AdmissibleForce f) {ν b : ℝ} (hν : 0 < ν) (hb : 0 < b) :
    normalizationBudget (fun x => (b/ν) • u (b • x))
        (fun x s => (b^3/ν^2) • f (b • x) (b^2/ν*s)) =
      normalizationBudget u f / (ν * Real.sqrt b) := by
  unfold normalizationBudget
  rw [normalization_spatial_scale u hu.smooth.continuous _ _ hb,
    normalization_force_scale hf _ _ _ hb (div_pos (by positivity) hν),
    abs_of_pos (div_pos hb hν), abs_of_pos (div_pos (pow_pos hb 3) (pow_pos hν 2))]
  field_simp [hν.ne', hb.ne', (Real.sqrt_pos.2 hb).ne']

theorem normalization_select_data_dilation {u : X → X} {f : X → ℝ → X}
    (hu : AdmissibleInit u) (hf : AdmissibleForce f) {ν : ℝ} (hν : 0 < ν) :
    ∃ b : ℝ, 1 ≤ b ∧ 1 ≤ b^2/ν ∧
      normalizationBudget (fun x => (b/ν) • u (b • x))
        (fun x s => (b^3/ν^2) • f (b • x) (b^2/ν*s)) ≤ 1 := by
  let D := normalizationBudget u f
  let c := 1 + ν + |D| / ν
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [div_nonneg (abs_nonneg D) hν.le]
  have hcν : ν ≤ c := by dsimp [c]; linarith [div_nonneg (abs_nonneg D) hν.le]
  have hc : 0 < c := by linarith
  have hcs : c ≤ c^2 := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc1)]
  refine ⟨c^2, hc1.trans hcs, (le_div_iff₀ hν).2 ?_, ?_⟩
  · have hs : 1 ≤ c^2 := hc1.trans hcs
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hs)]
  · rw [normalization_budget_scale hu hf hν (sq_pos_of_pos hc), Real.sqrt_sq hc.le,
      div_le_one (mul_pos hν hc)]
    change D ≤ ν * c
    have he : ν * c = ν + ν^2 + |D| := by dsimp [c]; field_simp
    rw [he]
    linarith [sq_nonneg ν, le_abs_self D]

private noncomputable def dilEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (hb : b ≠ 0) : E ≃L[ℝ] E where
  toFun := fun x => b • x
  invFun := fun x => b⁻¹ • x
  map_add' := smul_add b
  map_smul' := fun r x => smul_comm b r x
  left_inv := fun x => by simp [smul_smul, hb]
  right_inv := fun x => by simp [smul_smul, hb]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem dilDecay {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] E) (M : F →L[ℝ] F) (s : Set E) (hs : UniqueDiffOn ℝ s)
    (hLs : L ⁻¹' s = s) (ρ : E → ℝ) (hρ : ∀ x ∈ s, 1 ≤ ρ x)
    (hinc : ∀ x ∈ s, ρ x ≤ ρ (L x)) (f : E → F) (hf : ContDiffOn ℝ ∞ f s)
    (hd : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ m f s x‖ ≤ C / ρ x ^ K)
    (m : ℕ) (K : ℝ) : ∃ C : ℝ, ∀ x ∈ s,
      ‖iteratedFDerivWithin ℝ m (M ∘ f ∘ L) s x‖ ≤ C / ρ x ^ K := by
  have hm : MapsTo L s s := fun x hx => show x ∈ L ⁻¹' s by rwa [hLs]
  have hfL := hf.comp L.contDiff.contDiffOn hm
  obtain ⟨C,hC⟩ := hd m (max K 0)
  let J := ‖M‖ * ‖L.toContinuousLinearMap‖ ^ m
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨J * max C 0, ?_⟩
  intro x hx
  have hxρ : 0 < ρ x := lt_of_lt_of_le zero_lt_one (hρ x hx)
  have hLρ : 0 < ρ (L x) := hxρ.trans_le (hinc x hx)
  have hdρ : ρ x ^ K ≤ ρ (L x) ^ max K 0 :=
    (Real.rpow_le_rpow_of_exponent_le (hρ x hx) (le_max_left K 0)).trans
      (Real.rpow_le_rpow hxρ.le (hinc x hx) (le_max_right _ _))
  have hd' := (hC (L x) (hm hx)).trans
    ((div_le_div_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hLρ.le _)).trans
      (div_le_div_of_nonneg_left (le_max_right _ _) (Real.rpow_pos_of_pos hxρ _) hdρ))
  have he := L.iteratedFDerivWithin_comp_right f hs (hm hx) m
  rw [hLs] at he
  rw [M.iteratedFDerivWithin_comp_left (hfL x hx) hs hx (by simp), he]
  calc
    _ ≤ ‖M‖ * _ := M.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖M‖ * (‖iteratedFDerivWithin ℝ m f s (L x)‖ *
          ∏ _i : Fin m, ‖L.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left
        (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _)
    _ = J * ‖iteratedFDerivWithin ℝ m f s (L x)‖ := by simp [J]; ring
    _ ≤ J * (max C 0 / ρ x ^ K) := mul_le_mul_of_nonneg_left hd' hJ
    _ = _ := by ring

private theorem dilFDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (a b : ℝ) (x : E) (hu : DifferentiableAt ℝ u (b • x)) :
    fderiv ℝ (fun y : E => a • u (b • y)) x = (a*b) • fderiv ℝ u (b • x) := by
  let L := b • ContinuousLinearMap.id ℝ E
  let M := a • ContinuousLinearMap.id ℝ F
  refine (M.hasFDerivAt.comp x (hu.hasFDerivAt.comp x L.hasFDerivAt)).fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro z
  change a • ((fderiv ℝ u (b • x)) (b • z)) = (a*b) • ((fderiv ℝ u (b • x)) z)
  rw [map_smul, smul_smul]

private theorem withinU {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (m : ℕ) (x : E) :
    iteratedFDerivWithin ℝ m g univ x = iteratedFDeriv ℝ m g x := by
  first | rw [iteratedFDerivWithin_univ] | rfl | exact?

theorem normalization_init_scaled {u : X → X} (hu : AdmissibleInit u)
    (a b : ℝ) (hb : 1 ≤ b) : AdmissibleInit (fun x => a • u (b • x)) := by
  have hbp : 0 < b := zero_lt_one.trans_le hb
  let L := dilEquiv X b hbp.ne'
  let M := a • ContinuousLinearMap.id ℝ X
  constructor
  · exact M.contDiff.comp (hu.smooth.comp L.contDiff)
  · intro x
    unfold divR
    rw [dilFDeriv _ _ _ _ (hu.smooth.differentiable (by simp) _)]
    change LinearMap.trace ℝ X ((a*b) • (fderiv ℝ u (b • x)).toLinearMap) = 0
    rw [map_smul]
    change (a*b) • divR u (b • x) = 0
    rw [hu.div_free, smul_zero]
  · intro m K
    have h := dilDecay L M univ uniqueDiffOn_univ rfl (fun x => 1 + ‖x‖)
      (fun x _ => by linarith [norm_nonneg x])
      (fun x _ => by
        change 1 + ‖x‖ ≤ 1 + ‖b • x‖
        rw [norm_smul, Real.norm_of_nonneg hbp.le]
        nlinarith [mul_nonneg (sub_nonneg.mpr hb) (norm_nonneg x)])
      u hu.smooth.contDiffOn (by simpa [withinU] using hu.decay) m K
    simpa [withinU] using h

theorem normalization_force_scaled {f : X → ℝ → X} (hf : AdmissibleForce f)
    (a b k : ℝ) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    AdmissibleForce (fun x t => a • f (b • x) (k*t)) := by
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have hkp : 0 < k := zero_lt_one.trans_le hk
  let S : Set (X × ℝ) := univ ×ˢ Ici 0
  let L := (dilEquiv X b hbp.ne').prodCongr (dilEquiv ℝ k hkp.ne')
  let M := a • ContinuousLinearMap.id ℝ X
  have hLs : L ⁻¹' S = S := by
    ext z
    change (True ∧ 0 ≤ k*z.2) ↔ (True ∧ 0 ≤ z.2)
    simp [mul_nonneg_iff_of_pos_left hkp]
  have hm : MapsTo L S S := fun x hx => show x ∈ L ⁻¹' S by rwa [hLs]
  constructor
  · exact M.contDiff.comp_contDiffOn (hf.smooth.comp L.contDiff.contDiffOn hm)
  · intro m K
    obtain ⟨C,hC⟩ := dilDecay L M S (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)) hLs
      (fun z => 1 + ‖z.1‖ + z.2)
      (fun z hz => by have h := (show 0 ≤ z.2 from hz.2); linarith [norm_nonneg z.1])
      (fun z hz => by
        change 1 + ‖z.1‖ + z.2 ≤ 1 + ‖b • z.1‖ + k*z.2
        rw [norm_smul, Real.norm_of_nonneg hbp.le]
        nlinarith [mul_nonneg (sub_nonneg.mpr hb) (norm_nonneg z.1),
          mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ z.2 from hz.2)])
      (↿f) hf.smooth (fun i e => by
        obtain ⟨C,hC⟩ := hf.decay i e
        exact ⟨C,fun z hz => hC z.1 z.2 hz.2⟩) m K
    exact ⟨C, fun x t ht => hC (x,t) ⟨mem_univ _,ht⟩⟩

theorem normalization_admissible_budget {u : X → X} {f : X → ℝ → X}
    (hu : AdmissibleInit u) (hf : AdmissibleForce f) {ν : ℝ} (hν : 0 < ν) :
    ∃ b : ℝ, 0 < b ∧ AdmissibleInit (fun x => (b/ν) • u (b • x)) ∧
      AdmissibleForce (fun x s => (b^3/ν^2) • f (b • x) (b^2/ν*s)) ∧
      normalizationBudget (fun x => (b/ν) • u (b • x))
        (fun x s => (b^3/ν^2) • f (b • x) (b^2/ν*s)) ≤ 1 := by
  obtain ⟨b,hb,hk,hD⟩ := normalization_select_data_dilation hu hf hν
  exact ⟨b,zero_lt_one.trans_le hb,normalization_init_scaled hu _ _ hb,
    normalization_force_scaled hf _ _ _ hb hk,hD⟩

private abbrev Half := (univ : Set X) ×ˢ Ici (0 : ℝ)

private theorem sliceCD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : X → ℝ → F} (hv : ContDiffOn ℝ ∞ (↿v) Half) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x => v x t) := by
  have hm : MapsTo (fun x : X => (x,t)) univ Half := fun x _ => ⟨mem_univ x,ht⟩
  exact contDiffOn_univ.mp (hv.comp (by fun_prop) hm)

private theorem dilSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : X → ℝ → F} (hv : ContDiffOn ℝ ∞ (↿v) Half)
    (a b k : ℝ) (hk : 0 ≤ k) :
    ContDiffOn ℝ ∞ (fun z : X × ℝ => a • v (b • z.1) (k*z.2)) Half := by
  have hm : MapsTo (fun z : X × ℝ => (b • z.1, k*z.2)) Half Half :=
    fun z hz => ⟨mem_univ _,show 0 ≤ k*z.2 from mul_nonneg hk hz.2⟩
  exact (a • ContinuousLinearMap.id ℝ F).contDiff.comp_contDiffOn (hv.comp (by fun_prop) hm)

private theorem dilTime {v : X → ℝ → X} (hv : ContDiffOn ℝ ∞ (↿v) Half)
    (x : X) (a k t : ℝ) (ht : 0 ≤ t) (hk : 0 ≤ k) :
    derivWithin (fun s => a • v x (k*s)) (Ici 0) t =
      (a*k) • derivWithin (v x) (Ici 0) (k*t) := by
  have hm : MapsTo (fun s : ℝ => (x,s)) (Ici 0) Half := fun _ hs => ⟨mem_univ _,hs⟩
  have hc : ContDiffOn ℝ ∞ (v x) (Ici 0) := hv.comp (by fun_prop) hm
  have hu := (hc.differentiableOn (by simp) (k*t) (mul_nonneg hk ht)).hasDerivWithinAt
  have hh : HasDerivWithinAt (fun s : ℝ => k*s) k (Ici 0) t := by
    simpa using ((hasDerivAt_id t).const_mul k).hasDerivWithinAt (s := Ici 0)
  have hmap : MapsTo (fun s : ℝ => k*s) (Ici 0) (Ici 0) :=
    fun s hs => show 0 ≤ k*s from mul_nonneg hk hs
  have h := (hu.scomp t hh hmap).const_smul a
  simpa [Function.comp_def,smul_smul] using h.derivWithin (uniqueDiffOn_Ici 0 t ht)

private theorem dilGradient (p : X → ℝ) (a b : ℝ) (x : X)
    (hp : DifferentiableAt ℝ p (b • x)) :
    gradient (fun y : X => a • p (b • y)) x = (a*b) • gradient p (b • x) := by
  unfold gradient
  rw [dilFDeriv _ _ _ _ hp]
  simp

private theorem dilSecond (u : X → X) (hu : ContDiff ℝ ∞ u) (a b : ℝ) (hb : 0 < b)
    (x : X) (V : Fin 2 → X) :
    iteratedFDeriv ℝ 2 (fun y => a • u (b • y)) x V =
    (a*b^2) • iteratedFDeriv ℝ 2 u (b • x) V := by
  let L := dilEquiv X b hb.ne'
  let M := a • ContinuousLinearMap.id ℝ X
  have he := L.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ (mem_univ (L x)) 2
  simp only [preimage_univ,withinU] at he
  change iteratedFDeriv ℝ 2 (M ∘ u ∘ L) x V = _
  rw [M.iteratedFDeriv_comp_left ((hu.comp L.contDiff).contDiffAt) (by simp), he]
  change a • (iteratedFDeriv ℝ 2 u (b • x) fun i => b • V i) = _
  rw [(iteratedFDeriv ℝ 2 u (b • x)).map_smul_univ (fun _ => b) V]
  simp [smul_smul]

private theorem lapSum (u : X → X) (x : X) (hu : ContDiff ℝ ∞ u) :
    Δ u x = ∑ i, iteratedFDeriv ℝ 2 u x (fun _ => stdOrthonormalBasis ℝ X i) := by
  let B := stdOrthonormalBasis ℝ X
  first
  | rfl
  | exact?
  | apply congrFun (g := fun y => ∑ i, iteratedFDeriv ℝ 2 u y (fun _ => B i))
    exact?
  | have h : Δ u x = ∑ i, iteratedFDeriv ℝ 2 u x ![B i, B i] := by first | rfl | exact?
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    apply congrArg (iteratedFDeriv ℝ 2 u x)
    funext j
    fin_cases j <;> rfl

private theorem dilLap (u : X → X) (hu : ContDiff ℝ ∞ u) (a b : ℝ) (hb : 0 < b)
    (x : X) :
    Δ (fun y => a • u (b • y)) x = (a*b^2) • Δ u (b • x) := by
  have hc : ContDiff ℝ ∞ (fun y : X => a • u (b • y)) :=
    (a • ContinuousLinearMap.id ℝ X).contDiff.comp (hu.comp (dilEquiv X b hb.ne').contDiff)
  rw [lapSum _ _ hc, lapSum _ _ hu, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => dilSecond u hu a b hb x _)

private theorem dilSquare (u : X → X) (hu : Continuous u)
    (hLp : MemLp (fun x => ‖u x‖) 2 volume) (a b : ℝ) (hb : 0 < b) :
    MemLp (fun x : X => ‖a • u (b • x)‖) 2 volume := by
  have hm : AEMeasurable (fun x : X => b • x) volume := by fun_prop
  have hs : MemLp (fun x => ‖u x‖) 2 (Measure.map (fun x : X => b • x) volume) := by
    rw [Measure.map_addHaar_smul volume hb.ne']
    first | exact hLp.smul_measure ENNReal.ofReal_ne_top | apply hLp.smul_measure <;> simp
  have hp := (memLp_map_measure_iff hu.norm.aestronglyMeasurable hm).mp hs
  simpa only [Pi.smul_apply,Function.comp_apply,norm_smul,smul_eq_mul] using hp.const_smul ‖a‖

private theorem dilEnergy (u : X → X) (hu : Continuous u) (a b : ℝ) (hb : 0 < b) :
    (∫ x : X, ‖a • u (b • x)‖^2) = (‖a‖^2 * (b^3)⁻¹) * ∫ x : X, ‖u x‖^2 := by
  have hm : AEMeasurable (fun x : X => b • x) volume := by fun_prop
  have hd : Module.finrank ℝ X = 3 := by simp [X]
  have he := integral_map hm (hu.norm.pow 2).aestronglyMeasurable
  simp_rw [norm_smul,mul_pow]
  rw [integral_const_mul, ← he, Measure.map_addHaar_smul volume hb.ne', hd,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr (pow_pos hb 3)), smul_eq_mul, mul_assoc]

theorem normalization_transport_solution {ν μ : ℝ} {u : X → X} {f v : X → ℝ → X}
    {p : X → ℝ → ℝ} (h : NSGlobalSol ν u f v p)
    (a b k : ℝ) (hb : 0 < b) (hk : 0 < k) (hc : a*b = k) (hμ : μ*b^2 = ν*k) :
    NSGlobalSol μ (fun x => a • u (b • x)) (fun x s => (a*k) • f (b • x) (k*s))
      (fun x s => a • v (b • x) (k*s)) (fun x s => a^2 • p (b • x) (k*s)) := by
  constructor
  · intro x t ht
    have hkt := mul_nonneg hk.le ht
    let U := fun y => v y (k*t)
    let Q := fun y => p y (k*t)
    have hU : ContDiff ℝ ∞ U := sliceCD h.velocity_smooth hkt
    have hQ : ContDiff ℝ ∞ Q := sliceCD h.pressure_smooth hkt
    have he₁ : (a*b)*a = a*k := by rw [hc,mul_comm]
    have he₂ : μ*(a*b^2) = (a*k)*ν := by calc
      _ = a*(μ*b^2) := by ring
      _ = _ := by rw [hμ]; ring
    have he₃ : a^2*b = a*k := by rw [← hc]; ring
    change derivWithin (fun s => a • v (b • x) (k*s)) (Ici 0) t +
      (fderiv ℝ (fun y : X => a • U (b • y)) x) (a • U (b • x)) =
      μ • Δ (fun y : X => a • U (b • y)) x -
        gradient (fun y : X => a^2 • Q (b • y)) x + (a*k) • f (b • x) (k*t)
    rw [dilTime h.velocity_smooth _ _ _ _ ht hk.le,
      dilFDeriv _ _ _ _ (hU.differentiable (by simp) _),
      ContinuousLinearMap.smul_apply, map_smul,smul_smul,he₁,
      dilLap U hU _ _ hb, dilGradient _ _ _ _ (hQ.differentiable (by simp) _),
      he₃,smul_smul,he₂,← smul_smul]
    simpa only [smul_add,smul_sub] using
      congrArg (fun z : X => (a*k) • z) (h.equation (b • x) (k*t) hkt)
  · intro x t ht
    have hkt := mul_nonneg hk.le ht
    let U := fun y => v y (k*t)
    have hU : ContDiff ℝ ∞ U := sliceCD h.velocity_smooth hkt
    change divR (fun y : X => a • U (b • y)) x = 0
    unfold divR
    rw [dilFDeriv _ _ _ _ (hU.differentiable (by simp) _)]
    change LinearMap.trace ℝ X ((a*b) • (fderiv ℝ U (b • x)).toLinearMap) = 0
    rw [map_smul]
    change (a*b) • divR (v · (k*t)) (b • x) = 0
    rw [h.div_free _ _ hkt,smul_zero]
  · intro x
    simp [h.initial_condition]
  · exact dilSmooth h.velocity_smooth _ _ _ hk.le
  · exact dilSmooth h.pressure_smooth _ _ _ hk.le
  · intro t ht
    have hkt := mul_nonneg hk.le ht
    exact dilSquare _ (sliceCD h.velocity_smooth hkt).continuous (h.square_integrable _ hkt) a b hb
  · obtain ⟨E,hE⟩ := h.bounded_energy
    let c := ‖a‖^2 * (b^3)⁻¹
    have hc₀ : 0 ≤ c := by dsimp [c]; positivity
    refine ⟨c*E + 1, ?_⟩
    intro t ht
    have hkt := mul_nonneg hk.le ht
    rw [dilEnergy (fun x => v x (k*t)) (sliceCD h.velocity_smooth hkt).continuous _ _ hb]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hE _ hkt).le hc₀) (lt_add_one _)

def NormalizedP : Prop :=
  ∀ (u : X → X) (f : X → ℝ → X), AdmissibleInit u → AdmissibleForce f →
    normalizationBudget u f ≤ 1 → ∃ v p, NSGlobalSol 1 u f v p

theorem normalization_equivalence : P ↔ NormalizedP := by
  refine ⟨fun h u f hu hf _ => h 1 zero_lt_one u f hu hf, ?_⟩
  intro H ν hν u f hu hf
  obtain ⟨b,hb,hu',hf',hD⟩ := normalization_admissible_budget hu hf hν
  obtain ⟨w,q,hw⟩ := H _ _ hu' hf' hD
  have hi := normalization_transport_solution (μ := ν) hw
    (ν/b) b⁻¹ (ν/b^2) (inv_pos.mpr hb) (div_pos hν (pow_pos hb 2))
    (by field_simp [hb.ne']) (by field_simp [hb.ne'])
  have ha : (ν/b)*(b/ν) = 1 := by field_simp
  have hf₁ : ((ν/b)*(ν/b^2))*(b^3/ν^2) = 1 := by field_simp <;> ring
  have ht₁ : b^2/ν*(ν/b^2) = 1 := by field_simp
  have hx (x : X) : b • (b⁻¹ • x) = x := by simp [smul_smul,hb.ne']
  have ht (s : ℝ) : b^2/ν*((ν/b^2)*s) = s := by rw [← mul_assoc,ht₁,one_mul]
  refine ⟨_,_,?_⟩
  simpa only [hx,ht,smul_smul,ha,hf₁,one_smul] using hi



end Problem
