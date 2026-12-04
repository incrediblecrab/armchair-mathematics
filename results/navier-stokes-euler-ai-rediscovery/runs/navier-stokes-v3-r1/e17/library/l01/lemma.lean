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

namespace Problem

open MeasureTheory Set Filter

private abbrev RestartSpace := EuclideanSpace ℝ (Fin 3)

private noncomputable def restartWeight (x : RestartSpace) : ℝ :=
  (1 + ‖x‖) ^ (-(9 : ℝ))

private theorem restartWeight_int : Integrable restartWeight :=
  integrable_one_add_norm (by norm_num [RestartSpace])

private theorem restartWeight_nn (x : RestartSpace) : 0 ≤ restartWeight x :=
  Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖x‖) _

set_option maxHeartbeats 1600000 in
private theorem restart_force_L3 {f : RestartSpace → ℝ → RestartSpace}
    (hf : AdmissibleForce f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0,
      Integrable (fun x => ‖f x t‖^3) ∧
      lpNorm (fun x => f x t) 3 volume ≤ B / (1+t)^3 := by
  obtain ⟨C, hC, hpt⟩ := Problem.force_slice_pointwise hf
  let W := (∫ x, restartWeight x) ^ ((3:ℝ)⁻¹)
  have hw0 : 0 ≤ ∫ x, restartWeight x := integral_nonneg restartWeight_nn
  refine ⟨C*W, mul_nonneg hC (Real.rpow_nonneg hw0 _), ?_⟩
  intro t ht
  let d := C / (1+t)^3
  have hd : 0 ≤ d := div_nonneg hC (by positivity)
  have hm (x : RestartSpace) : ‖f x t‖^3 ≤ d^3 * restartWeight x := calc
    _ ≤ (d / (1+‖x‖)^3)^3 := pow_le_pow_left₀ (norm_nonneg _) (hpt x t ht) 3
    _ = _ := by
      unfold restartWeight
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, div_pow, ← pow_mul]
      norm_num [div_eq_mul_inv]
  have hfc := Problem.force_slice_continuous hf ht
  have hg := restartWeight_int.const_mul (d^3)
  have hi : Integrable (fun x => ‖f x t‖^3) := by
    apply hg.mono' (hfc.norm.pow 3).aestronglyMeasurable
    filter_upwards with x
    change ‖‖f x t‖ ^ 3‖ ≤ d^3 * restartWeight x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    exact hm x
  refine ⟨hi, ?_⟩
  have hI : (∫ x, ‖f x t‖^3) ≤ d^3 * ∫ x, restartWeight x := calc
    _ ≤ ∫ x, d^3 * restartWeight x := integral_mono hi hg hm
    _ = _ := integral_const_mul _ _
  have hroot : (d^3) ^ ((3:ℝ)⁻¹) = d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd]
    norm_num
  have h3 : (3 : ENNReal).toReal = (3:ℝ) := by norm_num
  calc
    _ = (∫ x, ‖f x t‖^3) ^ ((3:ℝ)⁻¹) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
        hfc.aestronglyMeasurable, h3]
      simp only [Real.rpow_ofNat]
    _ ≤ (d^3 * ∫ x, restartWeight x) ^ ((3:ℝ)⁻¹) :=
      Real.rpow_le_rpow (integral_nonneg fun x => pow_nonneg (norm_nonneg _) 3) hI (by positivity)
    _ = d * W := by rw [Real.mul_rpow (pow_nonneg hd _) hw0, hroot]
    _ = _ := by dsimp only [d]; ring

private theorem restart_time_weight {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => 1 / (1+t)^3) (Ioi a) ∧
    (∫ t in Ioi a, 1 / (1+t)^3) = 1 / (2 * (1+a)^2) := by
  let G := (Ioi (1+a)).indicator (fun y : ℝ => y ^ (-(3:ℝ)))
  have hp : 0 < 1+a := by linarith
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hp)
  have hshift : (Ioi a).indicator (fun t : ℝ => 1 / (1+t)^3) =
      G ∘ (fun t : ℝ => 1+t) := by
    funext t
    by_cases ht : a < t
    · have h₁ : t ∈ Ioi a := ht
      have h₂ : 1+t ∈ Ioi (1+a) := by change 1+a < 1+t; linarith
      simp only [G, Function.comp_apply, indicator_of_mem h₁, indicator_of_mem h₂]
      rw [Real.rpow_neg (by linarith : 0 ≤ 1+t), Real.rpow_ofNat, one_div]
    · have h₁ : t ∉ Ioi a := ht
      have h₂ : 1+t ∉ Ioi (1+a) := fun h => ht (lt_of_add_lt_add_left h)
      simp only [G, Function.comp_apply, indicator_of_notMem h₁, indicator_of_notMem h₂]
  constructor
  · apply (integrable_indicator_iff measurableSet_Ioi).mp
    rw [hshift]
    exact ((measurePreserving_add_left volume (1:ℝ)).integrable_comp_emb
      (MeasurableEquiv.addLeft (1:ℝ)).measurableEmbedding).mpr hG
  · rw [← integral_indicator measurableSet_Ioi, hshift]
    calc
      _ = ∫ y, G y := integral_add_left_eq_self G 1
      _ = ∫ y in Ioi (1+a), y ^ (-(3:ℝ)) := integral_indicator measurableSet_Ioi
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) hp,
          show -(3:ℝ)+1 = -(2:ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_ofNat]
        field_simp [hp.ne'] <;> ring

private theorem restart_projected_tail {f : RestartSpace → ℝ → RestartSpace}
    (hf : AdmissibleForce f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (D a : ℝ) (g : ℝ → ℝ), 0 ≤ D → 0 ≤ a →
      AEStronglyMeasurable g (volume.restrict (Ioi a)) →
      (∀ t > a, 0 ≤ g t ∧ g t ≤ D * lpNorm (fun x => f x t) 3 volume) →
      IntegrableOn g (Ioi a) ∧ (∫ t in Ioi a, g t) ≤ D*B / (2 * (1+a)^2) := by
  obtain ⟨B,hB,hf3⟩ := restart_force_L3 hf
  refine ⟨B,hB,?_⟩
  intro D a g hD ha hg hb
  obtain ⟨hi,he⟩ := restart_time_weight ha
  have hmaj : ∀ᵐ t ∂volume.restrict (Ioi a), ‖g t‖ ≤ (D*B) * (1/(1+t)^3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh := hb t ht
    rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
    calc
      _ ≤ D * (B / (1+t)^3) := hh.2.trans
        (mul_le_mul_of_nonneg_left (hf3 t (ha.trans (le_of_lt ht))).2 hD)
      _ = _ := by ring
  have hi' := hi.const_mul (D*B)
  have hgi : IntegrableOn g (Ioi a) := hi'.mono' hg hmaj
  refine ⟨hgi, ?_⟩
  calc
    _ ≤ ∫ t in Ioi a, (D*B) * (1/(1+t)^3) := integral_mono_ae hgi hi'
      (hmaj.mono fun t h => (le_abs_self (g t)).trans h)
    _ = _ := by rw [integral_const_mul, he]; ring

end Problem


end Problem
