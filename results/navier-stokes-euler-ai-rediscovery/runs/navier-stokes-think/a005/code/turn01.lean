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

open MeasureTheory Set Filter
open scoped Topology

local notation "NSX" => EuclideanSpace ℝ (Fin 3)

/-- Every global witness has a strong velocity trace in `L¹` against each fixed
`L²` weight, including at time zero. No continuity of kinetic energy is assumed. -/
theorem NSGlobalSol.weighted_velocity_trace
    {nu : ℝ} {u₀ : NSX → NSX} {f v : NSX → ℝ → NSX} {p : NSX → ℝ → ℝ}
    (H : NSGlobalSol nu u₀ f v p) {t : ℝ} (ht : 0 ≤ t)
    {s : ℕ → ℝ} (hs₀ : ∀ n, 0 ≤ s n) (hs : Tendsto s atTop (𝓝 t))
    {g : NSX → ℝ} (hg : MemLp g 2) :
    Tendsto (fun n => ∫ x : NSX, ‖v x (s n) - v x t‖ * ‖g x‖)
      atTop (𝓝 0) := by
  have sc (r : ℝ) (hr : 0 ≤ r) : Continuous (fun x => v x r) := by
    have hm : MapsTo (fun x : NSX => (x, r)) univ (univ ×ˢ Ici 0) :=
      fun x _ => ⟨mem_univ x, hr⟩
    exact continuousOn_univ.mp (H.velocity_smooth.continuousOn.comp (by fun_prop) hm)
  have point (x : NSX) : Tendsto (fun n => v x (s n)) atTop (𝓝 (v x t)) := by
    have hm : MapsTo (fun r : ℝ => (x, r)) (Ici 0) (univ ×ˢ Ici 0) :=
      fun _ hr => ⟨mem_univ x, hr⟩
    have hc : ContinuousOn (fun r => v x r) (Ici 0) :=
      H.velocity_smooth.continuousOn.comp (by fun_prop) hm
    have h₁ : Tendsto (fun r => v x r) (𝓝[Ici 0] t) (𝓝 (v x t)) :=
      hc.continuousWithinAt ht
    have h₂ : Tendsto s atTop (𝓝[Ici 0] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall hs₀⟩
    exact h₁.comp h₂
  have sqI (r : ℝ) (hr : 0 ≤ r) : Integrable (fun x => ‖v x r‖ ^ 2) := by
    have h := H.square_integrable r hr
    simpa using (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have gw : Integrable (fun x => ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  obtain ⟨M, hM⟩ := H.bounded_energy
  have hMpos : 0 < M :=
    lt_of_le_of_lt (integral_nonneg (fun x : NSX => sq_nonneg ‖v x t‖)) (hM t ht)
  let U (n : ℕ) (x : NSX) := ‖v x (s n)‖ ^ 2 + ‖v x t‖ ^ 2
  let D (n : ℕ) (x : NSX) := ‖v x (s n) - v x t‖ * ‖g x‖
  have hU₀ (n x) : 0 ≤ U n x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hUi (n) : Integrable (U n) := (sqI _ (hs₀ n)).add (sqI _ ht)
  have hUm (n) : (∫ x, U n x) ≤ 2 * M := by
    dsimp only [U]
    rw [integral_add (sqI _ (hs₀ n)) (sqI _ ht)]
    linarith only [hM (s n) (hs₀ n), hM t ht]
  have hD₀ (n x) : 0 ≤ D n x := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hDm (n) : AEStronglyMeasurable (D n) volume :=
    ((sc _ (hs₀ n)).sub (sc _ ht)).norm.aestronglyMeasurable.mul
      hg.aestronglyMeasurable.norm
  have hDl (x) : Tendsto (fun n => D n x) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => v x t) atTop (𝓝 (v x t)) := tendsto_const_nhds
    have hw : Tendsto (fun _ : ℕ => ‖g x‖) atTop (𝓝 ‖g x‖) := tendsto_const_nhds
    simpa [D] using (((point x).sub hc).norm.mul hw)
  change Tendsto (fun n => ∫ x, D n x) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let a := ε / (4 * M)
  have ha : 0 < a := div_pos hε (by positivity)
  have haM : a * (2 * M) = ε / 2 := by
    dsimp only [a]
    field_simp [hMpos.ne'] <;> ring
  let B (x : NSX) := a⁻¹ * ‖g x‖ ^ 2
  have hB₀ (x) : 0 ≤ B x := mul_nonneg (inv_nonneg.mpr ha.le) (sq_nonneg _)
  have hBi : Integrable B := gw.const_mul _
  have young (r b : ℝ) : 2 * r * b ≤ a * r ^ 2 + a⁻¹ * b ^ 2 := by
    have h : 0 ≤ a * r ^ 2 - 2 * r * b + a⁻¹ * b ^ 2 := calc
      0 ≤ (a * r - b) ^ 2 / a := div_nonneg (sq_nonneg _) ha.le
      _ = _ := by field_simp [ha.ne'] <;> ring
    linarith only [h]
  have hdom (n x) : D n x ≤ a * U n x + B x := calc
    D n x ≤ (‖v x (s n)‖ + ‖v x t‖) * ‖g x‖ :=
      mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ a * U n x + B x := by
      have hp := mul_nonneg ha.le (hU₀ n x)
      dsimp only [U, B] at hp ⊢
      nlinarith only [young ‖v x (s n)‖ ‖g x‖, young ‖v x t‖ ‖g x‖, hp]
  let F (n : ℕ) (x : NSX) := min (D n x) (B x)
  have hF₀ (n x) : 0 ≤ F n x := le_min (hD₀ n x) (hB₀ x)
  have hFm (n) : AEStronglyMeasurable (F n) volume :=
    ((hDm n).aemeasurable.min hBi.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hFb (n x) : ‖F n x‖ ≤ B x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ n x)]
    exact min_le_right _ _
  have hFi (n) : Integrable (F n) :=
    hBi.mono' (hFm n) (Eventually.of_forall (hFb n))
  have hFl (x) : Tendsto (fun n => F n x) atTop (𝓝 0) := by
    have h : Tendsto (fun n => F n x) atTop (𝓝 (min 0 (B x))) :=
      (hDl x).min tendsto_const_nhds
    simpa only [min_eq_left (hB₀ x)] using h
  have hlim : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ _x : NSX, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence B hFm hBi
      (fun n => Eventually.of_forall (hFb n)) (Eventually.of_forall hFl)
  have hlim₀ : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 0) := by simpa using hlim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim₀) (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have hsmall : (∫ x, F n x) < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hF₀ n))]
      using hN n hn
  have hmaj (x) : D n x ≤ a * U n x + F n x := by
    change D n x ≤ a * U n x + min (D n x) (B x)
    by_cases hx : D n x ≤ B x
    · rw [min_eq_left hx]
      exact le_add_of_nonneg_left (mul_nonneg ha.le (hU₀ n x))
    · rw [min_eq_right (le_of_not_ge hx)]
      exact hdom n x
  have hpay : Integrable (fun x => a * U n x) := (hUi n).const_mul a
  have hsum : Integrable (fun x => a * U n x + F n x) := hpay.add (hFi n)
  have hDi : Integrable (D n) :=
    hsum.mono' (hDm n) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hD₀ n x)]
      exact hmaj x)
  have hle := integral_mono hDi hsum hmaj
  rw [integral_add hpay (hFi n), integral_const_mul] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hD₀ n))]
  linarith only [hle, mul_le_mul_of_nonneg_left (hUm n) ha.le, haM, hsmall]



end Problem
