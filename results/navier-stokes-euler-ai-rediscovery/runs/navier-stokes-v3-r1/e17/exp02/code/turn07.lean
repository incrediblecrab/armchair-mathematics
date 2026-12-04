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

private theorem restart_average_slice
    {a b Q : ℝ} (hab : a < b) {F : ℝ → ℝ} {Good : ℝ → Prop}
    (hi : IntegrableOn F (Ioo a b))
    (hQ : (∫ t in Ioo a b, F t) ≤ Q)
    (hg : ∀ᵐ t ∂volume.restrict (Ioo a b), Good t) :
    ∃ t ∈ Ioo a b, Good t ∧ F t ≤ Q / (b - a) := by
  let c := Q / (b - a)
  have hc : IntegrableOn (fun _ : ℝ => c) (Ioo a b) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hmass : volume (Ioo a b) ≠ 0 := by simp [Real.volume_Ioo, hab]
  have hconst : (∫ _ in Ioo a b, c) = Q := by
    rw [setIntegral_const]
    simp [measureReal_def, Real.volume_Ioo, (sub_pos.mpr hab).le, c, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hab.ne']
  by_contra hn
  have hlt : ∀ᵐ t ∂volume.restrict (Ioo a b), c < F t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg] with t ht htgood
    exact lt_of_not_ge (fun h => hn ⟨t, ht, htgood, h⟩)
  have hd : IntegrableOn (fun t => F t - c) (Ioo a b) := hi.sub hc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] (fun t => F t - c) :=
    hlt.mono fun _ h => sub_nonneg.mpr h.le
  have hz : (∫ t in Ioo a b, F t - c) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnn)
    rw [integral_sub hi hc, hconst]
    linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae hnn hd).mp hz
  have hemp : (univ : Set ℝ) =ᵐ[volume.restrict (Ioo a b)] ∅ := by
    filter_upwards [hlt, he] with t ht heq
    change F t - c = 0 at heq
    exact (ne_of_gt (sub_pos.mpr ht) heq).elim
  exact hmass (by simpa using measure_congr hemp)

private noncomputable def restartMoment
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (j : ℕ) (h : α → E) : ℝ := ∫ x, ‖h x‖ ^ j ∂μ

private theorem restart_moment_interpolation
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {h : α → E}
    (i2 : Integrable (fun x => ‖h x‖ ^ 2) μ)
    (i3 : Integrable (fun x => ‖h x‖ ^ 3) μ)
    (i5 : Integrable (fun x => ‖h x‖ ^ 5) μ) :
    restartMoment μ 3 h ^ 3 ≤ restartMoment μ 5 h * restartMoment μ 2 h ^ 2 := by
  let A (j : ℕ) := restartMoment μ j h
  change A 3 ^ 3 ≤ A 5 * A 2 ^ 2
  have hn (j : ℕ) : 0 ≤ A j := integral_nonneg fun x => pow_nonneg (norm_nonneg _) _
  have young (k : ℝ) (hk : 0 ≤ k) : 3*k^2*A 3 ≤ A 5 + 2*k^3*A 2 := by
    calc
      _ = ∫ x, (3*k^2) * ‖h x‖^3 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ x, ‖h x‖^5 + (2*k^3) * ‖h x‖^2 ∂μ := by
        apply integral_mono (i3.const_mul _) (i5.add (i2.const_mul _))
        intro x
        change 3*k^2*‖h x‖^3 ≤ ‖h x‖^5 + 2*k^3*‖h x‖^2
        nlinarith only [mul_nonneg
          (mul_nonneg (sq_nonneg (‖h x‖ - k)) (show 0 ≤ ‖h x‖ + 2*k by positivity))
          (sq_nonneg ‖h x‖)]
      _ = _ := by
        rw [integral_add i5 (i2.const_mul _), integral_const_mul]
        rfl
  rcases (hn 2).eq_or_lt with hz | hp
  · have he := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => sq_nonneg ‖h x‖) i2).mp hz.symm
    have hz3 : A 3 = 0 := by
      calc
        _ = ∫ _ : α, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [he] with x hx
          change ‖h x‖ ^ 2 = 0 at hx
          have hx' : ‖h x‖ = 0 := by simpa using hx
          simp [hx']
        _ = 0 := by simp
    simp [hz3, ← hz]
  · have halg : 3*(A 3 / A 2)^2*A 3 - 2*(A 3 / A 2)^3*A 2 =
        A 3^3 / A 2^2 := by field_simp [hp.ne']; ring
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mp
    rw [← halg]
    linarith only [young (A 3 / A 2) (div_nonneg (hn 3) hp.le)]

private theorem restart_lpNorm_power
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {h : α → E} (j : ℕ) (hj : j ≠ 0) (hm : AEStronglyMeasurable h μ) :
    lpNorm h (j : ENNReal) μ ^ j = restartMoment μ j h := by
  have hp : (j : ENNReal) ≠ 0 := by exact_mod_cast hj
  rw [lpNorm_eq_integral_norm_rpow_toReal hp (by simp) hm]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun x => pow_nonneg (norm_nonneg _) j) hj

private theorem restart_trial_slice
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {e w : ℝ → α → E} {a b M ε S r : ℝ} {Good : ℝ → Prop}
    (hab : a < b) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hi : IntegrableOn (fun t => restartMoment μ 5 (e t)) (Ioo a b))
    (hQ : (∫ t in Ioo a b, restartMoment μ 5 (e t)) ≤ ε^5)
    (hg : ∀ᵐ t ∂volume.restrict (Ioo a b), Good t ∧
      MemLp (w t) 3 μ ∧ lpNorm (w t) 3 μ ≤ S ∧
      MemLp (e t) 2 μ ∧ MemLp (e t) 5 μ ∧ lpNorm (e t) 2 μ ≤ M)
    (hbudget : M^4 * ε^5 ≤ r^9 * (b-a)) :
    ∃ t ∈ Ioo a b, Good t ∧ lpNorm (w t + e t) 3 μ ≤ S+r := by
  obtain ⟨t, ht, ⟨hgood, hw, hS, he2, he5, hM⟩, h5⟩ :=
    restart_average_slice hab hi hQ hg
  have i2 : Integrable (fun x => ‖e t x‖^2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      he2.integrable_norm_rpow (by norm_num) (by norm_num)
  have i5 : Integrable (fun x => ‖e t x‖^5) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      he5.integrable_norm_rpow (by norm_num) (by norm_num)
  have i3 : Integrable (fun x => ‖e t x‖^3) μ := by
    apply (i2.add i5).mono'
    · exact (continuous_pow 3).comp_aestronglyMeasurable he2.aestronglyMeasurable.norm
    · filter_upwards with x
      change ‖‖e t x‖ ^ 3‖ ≤ ‖e t x‖^2 + ‖e t x‖^5
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
      let z := ‖e t x‖
      change z^3 ≤ z^2 + z^5
      have hz : 0 ≤ z := norm_nonneg _
      by_cases h : z ≤ 1
      · nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h), pow_nonneg hz 5]
      · have h' : 0 ≤ z-1 := sub_nonneg.mpr (not_le.mp h).le
        nlinarith only [mul_nonneg (pow_nonneg hz 3)
          (mul_nonneg h' (show 0 ≤ z+1 by linarith)), sq_nonneg z]
  have h2n : 0 ≤ lpNorm (e t) 2 μ := by
    rw [← toReal_eLpNorm]; exact ENNReal.toReal_nonneg
  have h2sq : restartMoment μ 2 (e t) ^ 2 ≤ M^4 := calc
    _ = (lpNorm (e t) 2 μ ^ 2)^2 := by
      rw [← restart_lpNorm_power 2 (by decide) he2.aestronglyMeasurable]; rfl
    _ ≤ (M^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ h2n hM 2) 2
    _ = _ := by ring
  have hp := sub_pos.mpr hab
  have h9 : lpNorm (e t) 3 μ ^ 9 * (b-a) ≤ M^4 * ε^5 := calc
    _ = restartMoment μ 3 (e t)^3 * (b-a) := by
      rw [← restart_lpNorm_power 3 (by decide) he2.aestronglyMeasurable]
      norm_num only [Nat.cast_ofNat]; ring
    _ ≤ (restartMoment μ 5 (e t) * restartMoment μ 2 (e t)^2) * (b-a) :=
      mul_le_mul_of_nonneg_right (restart_moment_interpolation i2 i3 i5) hp.le
    _ ≤ (ε^5 / (b-a) * M^4) * (b-a) := mul_le_mul_of_nonneg_right
      (mul_le_mul h5 h2sq (sq_nonneg _) (div_nonneg (pow_nonneg hε _) hp.le)) hp.le
    _ = _ := by field_simp [hp.ne']
  have he : lpNorm (e t) 3 μ ≤ r := by
    by_contra! hh
    have hh' : r^9 < lpNorm (e t) 3 μ ^ 9 := by gcongr
    exact (not_lt_of_ge (h9.trans hbudget)) (mul_lt_mul_of_pos_right hh' hp)
  refine ⟨t, ht, hgood, ?_⟩
  exact (lpNorm_add_le hw (by norm_num : (1 : ENNReal) ≤ 3)).trans (add_le_add hS he)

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
