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
open scoped ENNReal Topology

abbrev ProfileX := EuclideanSpace ℝ (Fin 3)
abbrev ProfileZ := ProfileX × ℝ

noncomputable def profilePull (r : ℝ) : ProfileZ → ProfileZ :=
  Prod.map (fun x : ProfileX => r⁻¹ • x) (fun t : ℝ => (r ^ 2)⁻¹ • t)

theorem profile_map_inverse_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a : ℝ} (ha : 0 < a) :
    Measure.map (fun x : E => a⁻¹ • x) μ =
      ENNReal.ofReal (a ^ Module.finrank ℝ E) • μ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.addHaar_preimage_smul μ (inv_ne_zero ha.ne') s, smul_apply]
  simp [inv_pow, abs_of_nonneg (pow_nonneg ha.le _), smul_eq_mul]

theorem profile_map_volume {r : ℝ} (hr : 0 < r) :
    Measure.map (profilePull r) volume = ENNReal.ofReal (r ^ 5) • volume := by
  let μ : Measure ProfileX := volume
  let η : Measure ℝ := volume
  have hx : Measure.map (fun x : ProfileX => r⁻¹ • x) μ =
      ENNReal.ofReal (r ^ 3) • μ := by
    simpa [ProfileX, μ] using profile_map_inverse_smul (volume : Measure ProfileX) hr
  have ht : Measure.map (fun t : ℝ => (r ^ 2)⁻¹ • t) η =
      ENNReal.ofReal (r ^ 2) • η := by
    simpa [η] using profile_map_inverse_smul (volume : Measure ℝ) (sq_pos_of_pos hr)
  have mx : Measurable (fun x : ProfileX => r⁻¹ • x) := by fun_prop
  have mt : Measurable (fun t : ℝ => (r ^ 2)⁻¹ • t) := by fun_prop
  change Measure.map (Prod.map _ _) (μ.prod η) = _ • μ.prod η
  rw [← Measure.map_prod_map μ η mx mt, hx, ht, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (show 0 ≤ r ^ 3 by positivity),
    show r ^ 3 * r ^ 2 = r ^ 5 by ring]

noncomputable def profileMass (r : ℝ) (g : ProfileZ → ℝ) (z : ProfileZ) : ℝ :=
  (r ^ 5)⁻¹ * g (profilePull r z)

theorem profile_integral_mass {r : ℝ} (hr : 0 < r) {g : ProfileZ → ℝ}
    (hg : StronglyMeasurable g) :
    (∫ z, profileMass r g z) = ∫ z, g z := by
  have hm : Measurable (profilePull r) := by unfold profilePull; fun_prop
  simp only [profileMass, integral_const_mul]
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, profile_map_volume hr,
    integral_smul_measure]
  simp [ENNReal.toReal_ofReal (show 0 ≤ r ^ 5 by positivity), smul_eq_mul, hr.ne']

theorem profile_mass_integrable {r : ℝ} (hr : 0 < r) {h : ProfileZ → ℝ}
    (hh : Integrable h) (hm : StronglyMeasurable h) : Integrable (profileMass r h) := by
  have hm' : Measurable (profilePull r) := by unfold profilePull; fun_prop
  have hmapped : Integrable h (Measure.map (profilePull r) volume) := by
    rw [profile_map_volume hr]
    exact hh.smul_measure ENNReal.ofReal_ne_top
  exact ((integrable_map_measure hm.aestronglyMeasurable hm'.aemeasurable).mp hmapped).const_mul _

theorem profile_integral_cut_vanish {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Filter ι} [l.IsCountablyGenerated] {g : Ω → ℝ} (hg : Integrable g μ)
    {S : ι → Set Ω} (hm : ∀ i, MeasurableSet (S i))
    (he : ∀ x, ∀ᶠ i in l, x ∉ S i) :
    Tendsto (fun i => ∫ x, (S i).indicator g x ∂μ) l (𝓝 0) := by
  have hz : (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 := by simp
  rw [← hz]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
  · exact .of_forall fun i => (hg.indicator (hm i)).aestronglyMeasurable
  · refine .of_forall fun i => .of_forall fun x => ?_
    by_cases hx : x ∈ S i <;> simp [hx]
  · exact hg.norm
  · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [he x] with i hi
    simp [hi]

def profileEarly (a : ℝ) : Set ProfileZ := {z | 0 < z.2 ∧ z.2 ≤ a}
def profileLate (a : ℝ) : Set ProfileZ := {z | a < z.2}

theorem profileEarly_meas (a : ℝ) : MeasurableSet (profileEarly a) := by
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ)))
    (measurable_snd : Measurable (Prod.snd : ProfileZ → ℝ))).inter
      (measurableSet_le measurable_snd (measurable_const (a := a)))

theorem profileLate_meas (a : ℝ) : MeasurableSet (profileLate a) := by
  exact measurableSet_lt (measurable_const (a := a))
    (measurable_snd : Measurable (Prod.snd : ProfileZ → ℝ))

theorem profile_time_tails {g : ProfileZ → ℝ} (hg : Integrable g) :
    Tendsto (fun a : ℝ => ∫ z, (profileEarly a).indicator g z) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun a : ℝ => ∫ z, (profileLate a).indicator g z) atTop (𝓝 0) := by
  constructor
  · apply profile_integral_cut_vanish hg profileEarly_meas
    intro z
    by_cases hz : 0 < z.2
    · filter_upwards [gt_mem_nhds hz] with a ha
      exact fun h => (not_le_of_gt ha) h.2
    · exact .of_forall fun a h => hz h.1
  · apply profile_integral_cut_vanish hg profileLate_meas
    intro z
    filter_upwards [eventually_ge_atTop z.2] with a ha
    exact not_lt_of_ge ha

theorem profile_pull_early {r : ℝ} (hr : 0 < r) (z : ProfileZ) :
    profilePull r z ∈ profileEarly r⁻¹ ↔ z ∈ profileEarly r := by
  change 0 < (r^2)⁻¹ * z.2 ∧ (r^2)⁻¹ * z.2 ≤ r⁻¹ ↔ 0 < z.2 ∧ z.2 ≤ r
  have h : (r ^ 2)⁻¹ * z.2 ≤ r⁻¹ ↔ z.2 ≤ r := by
    rw [← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hr)]
    field_simp [hr.ne']
  rw [h, mul_pos_iff_of_pos_left (inv_pos.mpr (sq_pos_of_pos hr))]

theorem profile_early_scaled {r : ℝ} (hr : 0 < r) {g : ProfileZ → ℝ}
    (hg : StronglyMeasurable g) :
    (∫ z, (profileEarly r).indicator (profileMass r g) z) =
      ∫ z, (profileEarly r⁻¹).indicator g z := by
  rw [← profile_integral_mass hr (hg.indicator (profileEarly_meas r⁻¹))]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  by_cases hz : z ∈ profileEarly r <;>
    simp [profileMass, hz, profile_pull_early hr]

theorem profile_overlap {g h : ProfileZ → ℝ}
    (hg : Integrable g) (hh : Integrable h) (hm : StronglyMeasurable h)
    (hgn : ∀ z, 0 ≤ g z) (hhn : ∀ z, 0 ≤ h z)
    (hgz : ∀ z : ProfileZ, z.2 ≤ 0 → g z = 0) :
    Tendsto (fun r => ∫ z, min (g z) (profileMass r h z)) atTop (𝓝 0) := by
  have lim := (profile_time_tails hg).2.add
    ((profile_time_tails hh).1.comp tendsto_inv_atTop_zero)
  apply squeeze_zero' _ _ (by simpa only [zero_add, Function.comp_apply] using lim)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact integral_nonneg fun z =>
      le_min (hgn z) (mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (hhn _))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← profile_early_scaled hr hm]
    have hpos (z : ProfileZ) : 0 ≤ profileMass r h z :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (hhn _)
    have hpt (z : ProfileZ) : min (g z) (profileMass r h z) ≤
        (profileLate r).indicator g z + (profileEarly r).indicator (profileMass r h) z := by
      by_cases hl : r < z.2
      · simp [profileLate, profileEarly, hl, not_le.mpr hl]
      · by_cases hp : 0 < z.2
        · simp [profileLate, profileEarly, hl, hp, le_of_not_gt hl]
        · simp [profileLate, profileEarly, hl, hp, hgz z (le_of_not_gt hp), hpos z]
    have hi := profile_mass_integrable hr hh hm
    have hsum := (hg.indicator (profileLate_meas r)).add (hi.indicator (profileEarly_meas r))
    rw [← integral_add (hg.indicator (profileLate_meas r)) (hi.indicator (profileEarly_meas r))]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => le_min (hgn z) (hpos z))
      hsum (Filter.Eventually.of_forall hpt)

theorem profile_hellinger_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g h : Ω → ℝ} (hg : Integrable g μ) (hh : Integrable h μ)
    (hgn : ∀ x, 0 ≤ g x) (hhn : ∀ x, 0 ≤ h x) :
    (∫ x, Real.sqrt (g x * h x) ∂μ) ≤
      Real.sqrt (∫ x, min (g x) (h x) ∂μ) *
      Real.sqrt ((∫ x, g x ∂μ) + ∫ x, h x ∂μ) := by
  let m := fun x => min (g x) (h x)
  let M := fun x => max (g x) (h x)
  have hmn (x) : 0 ≤ m x := le_min (hgn x) (hhn x)
  have hMn (x) : 0 ≤ M x := (hgn x).trans (le_max_left _ _)
  have hMb (x) : M x ≤ g x + h x :=
    max_le (le_add_of_nonneg_right (hhn x)) (le_add_of_nonneg_left (hgn x))
  have hm : Integrable m μ := by
    apply hg.mono'
    · first
      | exact (hg.1.aemeasurable.min hh.1.aemeasurable).aestronglyMeasurable
      | exact hg.1.inf hh.1
      | exact (continuous_fst.min continuous_snd).comp_aestronglyMeasurable (hg.1.prodMk hh.1)
    · exact .of_forall fun x => (Real.norm_of_nonneg (hmn x)) ▸ min_le_left _ _
  have hM : Integrable M μ := by
    apply (hg.add hh).mono'
    · first
      | exact (hg.1.aemeasurable.max hh.1.aemeasurable).aestronglyMeasurable
      | exact hg.1.sup hh.1
      | exact (continuous_fst.max continuous_snd).comp_aestronglyMeasurable (hg.1.prodMk hh.1)
    · exact .of_forall fun x => by simpa only [Real.norm_of_nonneg (hMn x)] using hMb x
  have hL {u : Ω → ℝ} (hu : Integrable u μ) (hn : ∀ x, 0 ≤ u x) :
      MemLp (fun x => Real.sqrt (u x)) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    apply (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable)).2
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hn _), Function.comp_apply] using hu
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ)) (by constructor <;> norm_num)
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (m x))
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (M x))
    (hL hm hmn) (hL hM hMn)
  simp only [Real.rpow_two, Real.sq_sqrt (hmn _), Real.sq_sqrt (hMn _),
    ← Real.sqrt_eq_rpow] at hCS
  have hid (x : Ω) : Real.sqrt (g x * h x) = Real.sqrt (m x) * Real.sqrt (M x) := by
    rw [← Real.sqrt_mul (hmn x)]
    rcases le_total (g x) (h x) with ha | ha <;> simp [m, M, ha, mul_comm]
  simp_rw [hid]
  apply hCS.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [← integral_add hg hh]
  exact integral_mono hM (hg.add hh) hMb

theorem profile_affinity {g h : ProfileZ → ℝ}
    (hg : Integrable g) (hh : Integrable h) (hm : StronglyMeasurable h)
    (hgn : ∀ z, 0 ≤ g z) (hhn : ∀ z, 0 ≤ h z)
    (hgz : ∀ z : ProfileZ, z.2 ≤ 0 → g z = 0) :
    Tendsto (fun r => ∫ z, Real.sqrt (g z * profileMass r h z)) atTop (𝓝 0) := by
  have hlim := (Real.continuous_sqrt.continuousAt.tendsto.comp
    (profile_overlap hg hh hm hgn hhn hgz)).mul_const (Real.sqrt ((∫ z, g z) + ∫ z, h z))
  apply squeeze_zero' (.of_forall fun r => integral_nonneg fun z => Real.sqrt_nonneg _) _
    (by simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using hlim)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpos (z : ProfileZ) : 0 ≤ profileMass r h z :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (hhn _)
  simpa only [profile_integral_mass hr hm] using
    profile_hellinger_le hg (profile_mass_integrable hr hh hm) hgn hpos

noncomputable def profileField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k r : ℝ) (u : ProfileZ → E) (z : ProfileZ) : E :=
  (r ^ k)⁻¹ • u (profilePull r z)

theorem profile_field_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k p r : ℝ} (hr : 0 < r) (hk : k*p = 5) (u : ProfileZ → E) (z : ProfileZ) :
    ‖profileField k r u z‖ ^ p = profileMass r (fun y => ‖u y‖ ^ p) z := by
  unfold profileField profileMass
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hr.le k)),
    Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg hr.le k)) (norm_nonneg _),
    Real.inv_rpow (Real.rpow_nonneg hr.le k), ← Real.rpow_mul hr.le, hk, Real.rpow_ofNat]

theorem profile_cross_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k p : ℝ} (hp : 0 < p) (hk : k*p = 5) {u v : ProfileZ → E}
    (hu : Integrable fun z => ‖u z‖ ^ p) (hv : Integrable fun z => ‖v z‖ ^ p)
    (hm : StronglyMeasurable fun z => ‖v z‖ ^ p)
    (hz : ∀ z : ProfileZ, z.2 ≤ 0 → u z = 0) :
    Tendsto (fun r => ∫ z, (‖u z‖ * ‖profileField k r v z‖) ^ (p/2)) atTop (𝓝 0) := by
  have hl := profile_affinity hu hv hm (fun z => Real.rpow_nonneg (norm_nonneg _) _)
    (fun z => Real.rpow_nonneg (norm_nonneg _) _)
    (fun z h => by simp [hz z h, Real.zero_rpow hp.ne'])
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  rw [← profile_field_density hr hk, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  congr 1 <;> ring



end Problem
