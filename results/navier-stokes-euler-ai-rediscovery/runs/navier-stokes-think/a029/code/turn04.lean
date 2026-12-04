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

open Set Filter MeasureTheory
open scoped Topology

/-- A signed test for a material vorticity component `W` with production `R`.
The bound is strict for every nonzero test vanishing at the terminal time,
even if the test and its derivative both vanish near that time. -/
theorem riccati_signed_test_strict {s T : ℝ} (hst : s < T)
    {W R c ψ dψ B : ℝ → ℝ}
    (hW : ∀ r ∈ Icc s T, HasDerivAt W (R r) r)
    (hc : ContinuousOn c (Icc s T)) (hcpos : ∀ r ∈ Icc s T, 0 < c r)
    (hψ : ∀ r ∈ Icc s T, HasDerivAt ψ (dψ r) r)
    (hT : ψ T = 0) (hn : ∃ r ∈ Icc s T, ψ r ≠ 0)
    (hB : Continuous B)
    (hbudget : ∀ r ∈ Icc s T,
      (dψ r)^2 / c r + (ψ r)^2 * (c r * (W r)^2 - R r) ≤ B r) :
    (ψ s)^2 * W s < ∫ r in s..T, B r := by
  let Q := fun r : ℝ => ∫ z in s..r, B z
  let F := fun r : ℝ => (ψ r)^2 * W r + Q r
  let V := fun r : ℝ => 2 * ψ r * dψ r * W r + (ψ r)^2 * R r + B r
  have hQ (r : ℝ) : HasDerivAt Q (B r) r :=
    (hB.integral_hasStrictDerivAt s r).hasDerivAt
  have hF (r : ℝ) (hr : r ∈ Icc s T) : HasDerivAt F (V r) r := by
    have hd := (((hψ r hr).pow 2).mul (hW r hr)).add (hQ r)
    convert hd using 1 <;> first | rfl | (simp [V, F] <;> ring)
  have hfloor (r : ℝ) (hr : r ∈ Icc s T) :
      (dψ r + c r * ψ r * W r)^2 / c r ≤ V r := by
    calc
      _ = 2 * ψ r * dψ r * W r + (ψ r)^2 * R r +
          ((dψ r)^2 / c r + (ψ r)^2 * (c r * (W r)^2 - R r)) := by
            field_simp [(hcpos r hr).ne'] <;> ring
      _ ≤ _ := add_le_add_left (hbudget r hr) _
  have hm : MonotoneOn F (Icc s T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s T)
    · exact fun r hr => (hF r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hF r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hi := interior_subset hr
      rw [(hF r hi).deriv]
      exact (div_nonneg (sq_nonneg _) (hcpos r hi).le).trans (hfloor r hi)
  have hsI : s ∈ Icc s T := left_mem_Icc.mpr hst.le
  have hTI : T ∈ Icc s T := right_mem_Icc.mpr hst.le
  suffices hlt : F s < F T by simpa [F, Q, hT] using hlt
  by_contra! hle
  have hconst (r : ℝ) (hr : r ∈ Icc s T) : F r = F s :=
    le_antisymm ((hm hr hTI hr.2).trans hle) (hm hsI hr hr.1)
  have ode (r : ℝ) (hr : r ∈ interior (Icc s T)) :
      dψ r = -c r * W r * ψ r := by
    have hi := interior_subset hr
    have he : F =ᶠ[𝓝 r] (fun _ => F s) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hr] with y hy using hconst y hy
    have hz : HasDerivAt F 0 r := (hasDerivAt_const r (F s)).congr_of_eventuallyEq he
    have hv : V r = 0 := (hF r hi).unique hz
    have hf := hfloor r hi
    rw [hv] at hf
    have hsq : (dψ r + c r * ψ r * W r)^2 ≤ 0 := by
      simpa only [zero_mul] using (div_le_iff₀ (hcpos r hi)).mp hf
    have hlin : dψ r + c r * ψ r * W r = 0 := by
      simpa using le_antisymm hsq (sq_nonneg _)
    linear_combination hlin
  have hcw : ContinuousOn (fun r => c r * W r) (Icc s T) :=
    hc.mul (fun r hr => (hW r hr).continuousAt.continuousWithinAt)
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hcw).bddAbove
  have hKr (r : ℝ) (hr : r ∈ Icc s T) : c r * W r ≤ K := hK ⟨r, hr, rfl⟩
  let Z := fun r : ℝ => Real.exp ((2*K)*r) * (ψ r)^2
  have hZ (r : ℝ) (hr : r ∈ Icc s T) : HasDerivAt Z
      (Real.exp ((2*K)*r) * ((2*K)*(ψ r)^2 + 2*ψ r*dψ r)) r := by
    have ha : HasDerivAt (fun t : ℝ => (2*K)*t) (2*K) r := by
      simpa only [mul_one] using (hasDerivAt_id r).const_mul (2*K)
    have hp := ((Real.hasDerivAt_exp _).comp r ha).mul ((hψ r hr).pow 2)
    convert hp using 1 <;> first | rfl | (simp [Z, Function.comp_def] <;> ring)
  have hmZ : MonotoneOn Z (Icc s T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s T)
    · exact fun r hr => (hZ r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hZ r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hi := interior_subset hr
      rw [(hZ r hi).deriv, ode r hr]
      apply mul_nonneg (Real.exp_pos _).le
      calc
        0 ≤ (2 * (K - c r * W r)) * (ψ r)^2 :=
          mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hKr r hi))) (sq_nonneg _)
        _ = _ := by ring
  obtain ⟨r, hr, hne⟩ := hn
  have hp : 0 < Z r := mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hne)
  have hz : Z T = 0 := by simp [Z, hT]
  exact (not_lt_of_ge ((hmZ hr hTI hr.2).trans hz.le)) hp

/-- At the exact Riccati horizon, even a nonpositive *integrated* signed
loss is impossible. No pointwise sign on the loss is required. -/
theorem riccati_critical_signed_loss {s T c : ℝ} (hst : s < T) (hc : 0 < c)
    {W R B : ℝ → ℝ} (hW : ∀ r ∈ Icc s T, HasDerivAt W (R r) r)
    (hcrit : c * (T-s) * W s = 1) (hB : Continuous B)
    (hbound : ∀ r ∈ Icc s T, (T-r)^2 * (c * (W r)^2 - R r) ≤ B r) :
    0 < ∫ r in s..T, B r := by
  have hψ (r : ℝ) (_hr : r ∈ Icc s T) :
      HasDerivAt (fun y : ℝ => T-y) (-1) r := by
    simpa only [zero_sub] using (hasDerivAt_const r T).sub (hasDerivAt_id r)
  have hh := riccati_signed_test_strict hst hW
    (c := fun _ => c) continuousOn_const (fun _ _ => hc)
    hψ (sub_self T) ⟨s, left_mem_Icc.mpr hst.le, (sub_pos.mpr hst).ne'⟩
    (B := fun r => 1/c + B r) (continuous_const.add hB) (by
      intro r hr
      change (-1 : ℝ)^2 / c + (T-r)^2 * (c * (W r)^2 - R r) ≤ 1/c + B r
      calc
        _ = 1/c + (T-r)^2 * (c * (W r)^2 - R r) := by ring
        _ ≤ _ := add_le_add_left (hbound r hr) _)
  have hi : (∫ r in s..T, (1/c + B r)) = (T-s)/c + ∫ r in s..T, B r := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hB.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp [smul_eq_mul, div_eq_mul_inv]
  have he : (T-s)^2 * W s = (T-s)/c := by
    field_simp [hc.ne']
    linear_combination (T-s) * hcrit
  change (T-s)^2 * W s < ∫ r in s..T, (1/c + B r) at hh
  rw [hi, he] at hh
  linarith



end Problem
