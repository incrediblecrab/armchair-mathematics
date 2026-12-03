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

namespace WindowMoments

open scoped RealInnerProductSpace Topology
open InnerProductSpace MeasureTheory Filter Set

abbrev X := EuclideanSpace ℝ (Fin 3)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {q w : Ω → X}

theorem cross_integrable (hq : AEStronglyMeasurable q μ)
    (hw : AEStronglyMeasurable w μ) (hi : Integrable (fun z => ‖q z‖ * ‖w z‖) μ)
    (n : X) : Integrable (fun z => ⟪q z, n⟫_ℝ • w z) μ := by
  apply (hi.mul_const ‖n‖).mono'
  · fun_prop
  · filter_upwards with z
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (‖q z‖ * ‖n‖) * ‖w z‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = _ := by ring

noncomputable def crossMap (hq : AEStronglyMeasurable q μ)
    (hw : AEStronglyMeasurable w μ) (hi : Integrable (fun z => ‖q z‖ * ‖w z‖) μ) :
    X →ₗ[ℝ] X where
  toFun n := ∫ z, ⟪q z, n⟫_ℝ • w z ∂μ
  map_add' n m := by
    simp only [inner_add_right, add_smul]
    exact integral_add (cross_integrable hq hw hi n) (cross_integrable hq hw hi m)
  map_smul' c n := by
    simp only [real_inner_smul_right, mul_smul, RingHom.id_apply]
    exact integral_smul c _

theorem stress_pair (hw : AEStronglyMeasurable w μ)
    (hi : Integrable (fun z => ‖w z‖ * ‖w z‖) μ) (n m : X) :
    ⟪m, (crossMap hw hw hi) n⟫_ℝ = ∫ z, ⟪w z,n⟫_ℝ * ⟪w z,m⟫_ℝ ∂μ := by
  calc
    _ = ∫ z, ⟪m, ⟪w z,n⟫_ℝ • w z⟫_ℝ ∂μ :=
      ((innerSL ℝ m).integral_comp_comm (cross_integrable hw hw hi n)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [real_inner_smul_right]
      exact congrArg (fun t : ℝ => ⟪w z,n⟫_ℝ * t) (real_inner_comm _ _)

theorem stress_symmetric (hw : AEStronglyMeasurable w μ)
    (hi : Integrable (fun z => ‖w z‖ * ‖w z‖) μ) :
    (crossMap hw hw hi).IsSymmetric := by
  intro n m
  calc
    ⟪(crossMap hw hw hi) n,m⟫_ℝ = ⟪m,(crossMap hw hw hi) n⟫_ℝ := real_inner_comm _ _
    _ = _ := stress_pair hw hi n m
    _ = ∫ z, ⟪w z,m⟫_ℝ * ⟪w z,n⟫_ℝ ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      exact mul_comm _ _
    _ = _ := (stress_pair hw hi m n).symm

theorem weighted_cross_limit (hq : AEStronglyMeasurable q μ)
    (hw : AEStronglyMeasurable w μ) (hi : Integrable (fun z => ‖q z‖ * ‖w z‖) μ)
    (n : X) (k : ℝ → Ω → ℝ)
    (hm : ∀ r, AEStronglyMeasurable (k r) μ)
    (hb : ∀ r, ∀ᵐ z ∂μ, |k r z| ≤ 1)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun r => k r z) (𝓝 0) (𝓝 1)) :
    Tendsto (fun r => ∫ z, k r z • (⟪q z, n⟫_ℝ • w z) ∂μ)
      (𝓝 0) (𝓝 (crossMap hq hw hi n)) := by
  let g : Ω → X := fun z => ⟪q z, n⟫_ℝ • w z
  have hg : Integrable g μ := cross_integrable hq hw hi n
  change Tendsto (fun r => ∫ z, k r z • g z ∂μ) (𝓝 0) (𝓝 (∫ z, g z ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖)
  · exact Eventually.of_forall fun r => (hm r).smul hg.aestronglyMeasurable
  · apply Eventually.of_forall
    intro r
    filter_upwards [hb r] with z hz
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  · exact hg.norm
  · filter_upwards [hl] with z hz
    simpa only [one_smul] using hz.smul
      (show Tendsto (fun _ : ℝ => g z) (𝓝 0) (𝓝 (g z)) from tendsto_const_nhds)

noncomputable def sineRay (v : X → X) (n : X) (r : ℝ) : X :=
  ∫ x, Real.sin (r * ⟪x,n⟫_ℝ) • v x

noncomputable def moment {v : X → X} (hv : AEStronglyMeasurable v volume)
    (hi : Integrable (fun x => ‖x‖ * ‖v x‖)) : X →ₗ[ℝ] X :=
  crossMap (q := id) continuous_id.aestronglyMeasurable hv hi

theorem sineRay_limit {v : X → X} (hv : AEStronglyMeasurable v volume)
    (hi : Integrable (fun x => ‖x‖ * ‖v x‖)) (n : X) :
    Tendsto (fun r : ℝ => r⁻¹ • sineRay v n r) (𝓝[>] 0) (𝓝 (moment hv hi n)) := by
  let k := fun (r : ℝ) (x : X) => Real.sinc (r * ⟪x,n⟫_ℝ)
  have hm (r : ℝ) : AEStronglyMeasurable (k r) volume :=
    (Real.continuous_sinc.comp (by fun_prop : Continuous (fun x : X => r * ⟪x,n⟫_ℝ))).aestronglyMeasurable
  have hb (r : ℝ) : ∀ᵐ x ∂volume, |k r x| ≤ 1 :=
    Eventually.of_forall fun x => Real.abs_sinc_le_one _
  have hl : ∀ᵐ x ∂volume, Tendsto (fun r => k r x) (𝓝 0) (𝓝 1) := by
    filter_upwards with x
    have hc := Real.continuous_sinc.comp
      (by fun_prop : Continuous (fun r : ℝ => r * ⟪x,n⟫_ℝ))
    simpa [k, Function.comp_def] using hc.tendsto (0 : ℝ)
  have H := weighted_cross_limit (q := id) continuous_id.aestronglyMeasurable hv hi n k hm hb hl
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with r hr
  have hr' : r ≠ 0 := (mem_Ioi.mp hr).ne'
  rw [sineRay, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [id_eq, k, smul_smul]
  congr 1
  by_cases h : ⟪x,n⟫_ℝ = 0
  · simp [h]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hr' h)]
    field_simp [hr', h] <;> ring

noncomputable def perp (n z : X) := z - ⟪z,n⟫_ℝ • n

noncomputable def stressRay (μ : Measure Ω) (y w : Ω → X) (d : Ω → ℝ)
    (n : X) (r : ℝ) : X :=
  ∫ z, (Real.exp (-d z * r^2) * Real.cos (r * ⟪y z,n⟫_ℝ)) •
    (⟪w z,n⟫_ℝ • w z) ∂μ

theorem stressRay_limit {y : Ω → X} {d : Ω → ℝ} (hy : AEStronglyMeasurable y μ)
    (hd : AEStronglyMeasurable d μ) (hd0 : ∀ᵐ z ∂μ, 0 ≤ d z)
    (hw : AEStronglyMeasurable w μ) (hi : Integrable (fun z => ‖w z‖ * ‖w z‖) μ)
    (n : X) : Tendsto (stressRay μ y w d n) (𝓝 0) (𝓝 (crossMap hw hw hi n)) := by
  apply weighted_cross_limit hw hw hi
  · intro r
    apply AEStronglyMeasurable.mul
    · apply Real.continuous_exp.comp_aestronglyMeasurable
      exact hd.neg.mul aestronglyMeasurable_const
    · apply Real.continuous_cos.comp_aestronglyMeasurable
      exact aestronglyMeasurable_const.mul (hy.inner aestronglyMeasurable_const)
  · intro r
    filter_upwards [hd0] with z hz
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-d z * r^2) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ ≤ 1 := by rw [mul_one, Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (sq_nonneg _)
  · filter_upwards with z
    have hc : Continuous (fun r : ℝ => Real.exp (-d z * r^2) * Real.cos (r * ⟪y z,n⟫_ℝ)) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)

theorem scalar_of_linear_projection (S L : X →ₗ[ℝ] X) (hs : S.IsSymmetric)
    (h : ∀ n : X, ‖n‖ = 1 → L n = perp n (S n)) :
    S = (LinearMap.trace ℝ X S / 3) • LinearMap.id := by
  have hd : Module.finrank ℝ X = 3 := by norm_num [X]
  let b := hs.eigenvectorBasis hd
  have hev (j : Fin 3) : S (b j) = hs.eigenvalues hd j • b j :=
    hs.apply_eigenvectorBasis hd j
  have hb (j : Fin 3) : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
  have hL : L = 0 := by
    apply b.toBasis.ext
    intro j
    change L (b j) = 0
    rw [h _ (hb j), perp, hev, real_inner_smul_left, real_inner_self_eq_norm_sq, hb]
    simp
  have line (x : X) : ∃ c : ℝ, S x = c • x := by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let n := ‖x‖⁻¹ • x
    have hn : ‖n‖ = 1 := by simp [n, norm_smul, hr]
    have hxn : ‖x‖ • n = x := by simp [n, smul_smul, hr]
    have hp := h n hn
    rw [hL] at hp
    have hSn : S n = ⟪S n,n⟫_ℝ • n := sub_eq_zero.mp hp.symm
    refine ⟨⟪S n,n⟫_ℝ, ?_⟩
    calc
      S x = S (‖x‖ • n) := congrArg S hxn.symm
      _ = ‖x‖ • S n := map_smul S _ _
      _ = ‖x‖ • (⟪S n,n⟫_ℝ • n) := congrArg (fun z : X => ‖x‖ • z) hSn
      _ = _ := by rw [smul_comm ‖x‖, hxn]
  let u : X := ∑ j, b j
  obtain ⟨c, hc⟩ := line u
  have hu (j : Fin 3) : ⟪u,b j⟫_ℝ = 1 := by
    simp [u, sum_inner, orthonormal_iff_ite.mp b.orthonormal]
  have hec (j : Fin 3) : c = hs.eigenvalues hd j := by
    have eq := hs u (b j)
    simpa only [hc, hev, real_inner_smul_left, real_inner_smul_right, hu, mul_one] using eq
  have hSc : S = c • LinearMap.id := by
    apply b.toBasis.ext
    intro j
    change S (b j) = c • b j
    rw [hev, ← hec]
  have ht : LinearMap.trace ℝ X S = c * 3 := by simp [hSc, LinearMap.trace_id, hd]
  rw [ht, show c * 3 / 3 = c by ring]
  exact hSc

theorem two_slice_isotropy {a b : X → X} {y : Ω → X} {d : Ω → ℝ} (D : ℝ)
    (ha : AEStronglyMeasurable a volume) (ha1 : Integrable (fun x => ‖x‖ * ‖a x‖))
    (hb : AEStronglyMeasurable b volume) (hb1 : Integrable (fun x => ‖x‖ * ‖b x‖))
    (hy : AEStronglyMeasurable y μ) (hd : AEStronglyMeasurable d μ)
    (hd0 : ∀ᵐ z ∂μ, 0 ≤ d z) (hw : AEStronglyMeasurable w μ)
    (hi : Integrable (fun z => ‖w z‖ * ‖w z‖) μ)
    (heq : ∀ n : X, ‖n‖ = 1 → ∀ r : ℝ, 0 < r →
      sineRay b n r = Real.exp (-D*r^2) • sineRay a n r +
        r • perp n (stressRay μ y w d n r)) :
    crossMap hw hw hi = (LinearMap.trace ℝ X (crossMap hw hw hi) / 3) • LinearMap.id := by
  apply scalar_of_linear_projection _ (moment hb hb1 - moment ha ha1) (stress_symmetric hw hi)
  intro n hn
  have hc : Continuous (fun r : ℝ => Real.exp (-D * r^2)) := by fun_prop
  have he : Tendsto (fun r : ℝ => Real.exp (-D * r^2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl := (sineRay_limit hb hb1 n).sub (he.smul (sineRay_limit ha ha1 n))
  rw [one_smul] at hl
  apply tendsto_nhds_unique hl
  have hp : Continuous (perp n) := by unfold perp; fun_prop
  have H := (hp.tendsto _).comp ((stressRay_limit hy hd hd0 hw hi n).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  apply H.congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with r hr
  have hr' := mem_Ioi.mp hr
  simp only [Function.comp_apply, heq n hn r hr', smul_add,
    smul_comm r⁻¹ (Real.exp _), smul_smul r⁻¹ r, inv_mul_cancel₀ hr'.ne', one_smul,
    add_sub_cancel_left] <;> abel

end WindowMoments



end Problem
