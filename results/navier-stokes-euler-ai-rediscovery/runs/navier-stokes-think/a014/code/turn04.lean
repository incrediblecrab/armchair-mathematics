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

open Set Filter
open scoped Topology

-- Even with prescribed initial energy and enstrophy and exact energy dissipation,
-- the scalar inequalities allow blowup at every time in the interval below.
set_option maxHeartbeats 1500000 in
theorem scalar_blowup_at_each_time_in_enstrophy_gap
    {ν c T L Z₀ : ℝ} (hν : 0 < ν) (hc : 0 < c) (hT : 0 < T)
    (hstart : 1 / Real.sqrt (2 * c * T) ≤ Z₀)
    (hbudget : ν / c * Real.sqrt (2 * c * T) < L) :
    ∃ E Z : ℝ → ℝ, E 0 = L ∧ Z 0 = Z₀ ∧ Continuous E ∧
      (∀ t ∈ Icc 0 T, 0 < E t ∧ E t ≤ L) ∧
      (∀ t ∈ Ico 0 T, 1 / Real.sqrt (2 * c * (T - t)) ≤ Z t ∧
        HasDerivAt E (-(ν * Z t)) t ∧
        ∃ z : ℝ, HasDerivAt Z z t ∧ z ≤ c * (Z t)^3) ∧
      Tendsto Z (𝓝[<] T) atTop := by
  let U (t : ℝ) := Real.sqrt (2 * c * (T - t))
  have hU0 : U 0 = Real.sqrt (2 * c * T) := by simp [U]
  have hUc : Continuous U := by dsimp only [U]; fun_prop
  have hUp (t : ℝ) (ht : t < T) : 0 < U t :=
    Real.sqrt_pos.2 (mul_pos (by positivity) (sub_pos.mpr ht))
  let d := Z₀ - 1 / U 0
  have hd : 0 ≤ d := sub_nonneg.mpr (by rwa [hU0])
  let J := L - ν / c * U 0
  have hJ : 0 < J := sub_pos.mpr (by rwa [hU0])
  let R := (1 + ν * d) / J
  have hR : 0 < R := by dsimp only [R]; positivity
  have hJR : J * R = 1 + ν * d := by
    dsimp only [R]
    field_simp [hJ.ne'] <;> ring
  have hcost : ν * d / R < J :=
    (div_lt_iff₀ hR).2 (by linarith only [hJR])
  have hcost₀ : 0 ≤ ν * d / R := div_nonneg (mul_nonneg hν.le hd) hR.le
  let H := J - ν * d / R
  have hH : 0 < H := sub_pos.mpr hcost
  let b (t : ℝ) := Real.exp (-R * t)
  have hb0 : b 0 = 1 := by simp [b]
  have hbc : Continuous b := by dsimp only [b]; fun_prop
  have hbp (t : ℝ) : 0 < b t := Real.exp_pos _
  -- The decaying term sets Z(0) without spending the remaining energy budget.
  let Z (t : ℝ) := 1 / U t + d * b t
  let E (t : ℝ) := H + ν / c * U t + ν * d / R * b t
  have hmajor (t : ℝ) : 1 / U t ≤ Z t :=
    le_add_of_nonneg_right (mul_nonneg hd (hbp t).le)
  have hE0 : E 0 = L := by simp only [E, H, J, hb0, mul_one] <;> ring
  have hZ0 : Z 0 = Z₀ := by simp only [Z, d, hb0, mul_one] <;> ring
  have hEc : Continuous E :=
    (continuous_const.add (continuous_const.mul hUc)).add (continuous_const.mul hbc)
  refine ⟨E, Z, hE0, hZ0, hEc, ?_, ?_, ?_⟩
  · intro t ht
    have hUt : U t ≤ U 0 := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (by linarith only [ht.1]) (by positivity)
    have hbt : b t ≤ b 0 := by
      rw [hb0]
      calc
        b t ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) ht.1)
        _ = 1 := Real.exp_zero
    constructor
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg hH (mul_nonneg (div_nonneg hν.le hc.le) (Real.sqrt_nonneg _)))
        (mul_nonneg hcost₀ (hbp t).le)
    · calc
        E t ≤ E 0 := add_le_add
          (add_le_add_left (mul_le_mul_of_nonneg_left hUt (div_nonneg hν.le hc.le)) H)
          (mul_le_mul_of_nonneg_left hbt hcost₀)
        _ = L := hE0
  · intro t ht
    have ha : 0 < 2 * c * (T - t) := mul_pos (by positivity) (sub_pos.mpr ht.2)
    have hn := (hUp t ht.2).ne'
    have dU : HasDerivAt U (-(c / U t)) t := by
      have dl : HasDerivAt (fun s : ℝ => 2 * c * (T - s)) (-(2 * c)) t := by
        have h := (hasDerivAt_const t (2 * c)).mul
          ((hasDerivAt_const t T).sub (hasDerivAt_id t))
        change HasDerivAt (fun s : ℝ => 2 * c * (T - s)) _ t at h
        convert h using 1 <;> simp <;> ring
      have h := (Real.hasDerivAt_sqrt (by first | exact ha.ne' | exact ha)).comp t dl
      change HasDerivAt U _ t at h
      have hn' : Real.sqrt (2 * c * (T - t)) ≠ 0 := hn
      convert h using 1 <;> first | rfl |
        (dsimp only [U]; field_simp [hn'] <;> ring)
    have db : HasDerivAt b (-R * b t) t := by
      have dl : HasDerivAt (fun s : ℝ => -R * s) (-R) t := by
        have h := (hasDerivAt_const t (-R)).mul (hasDerivAt_id t)
        change HasDerivAt (fun s : ℝ => -R * s) _ t at h
        convert h using 1 <;> simp <;> ring
      have h := (Real.hasDerivAt_exp (-R * t)).comp t dl
      change HasDerivAt b _ t at h
      convert h using 1 <;> first | rfl | (dsimp only [b]; ring)
    have di : HasDerivAt (fun s => 1 / U s) (c * (1 / U t)^3) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).div dU hn
      convert h using 1 <;> first | rfl | (field_simp [hn] <;> ring)
    refine ⟨hmajor t, ?_, c * (1 / U t)^3 + d * (-R * b t), ?_, ?_⟩
    · have h := ((hasDerivAt_const t H).add ((hasDerivAt_const t (ν / c)).mul dU)).add
          ((hasDerivAt_const t (ν * d / R)).mul db)
      change HasDerivAt E _ t at h
      convert h using 1 <;> first | rfl |
        (dsimp only [Z]; field_simp [hc.ne', hR.ne', hn] <;> ring)
    · have h := di.add ((hasDerivAt_const t d).mul db)
      change HasDerivAt Z _ t at h
      convert h using 1 <;> ring
    · have hneg : d * (-R * b t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) (hbp t).le)
      exact (add_le_of_nonpos_right hneg).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg zero_le_one (hUp t ht.2).le) (hmajor t) 3) hc.le)
  · refine tendsto_atTop.2 fun K => ?_
    have hlim : Tendsto U (𝓝[<] T) (𝓝 (U T)) := hUc.continuousAt.continuousWithinAt
    rw [show U T = 0 by simp [U]] at hlim
    have hK : 0 < |K| + 1 := by positivity
    have hs : ∀ᶠ t in 𝓝[<] T, U t < 1 / (|K| + 1) :=
      hlim.eventually (gt_mem_nhds (one_div_pos.mpr hK))
    have hl : ∀ᶠ t in 𝓝[<] T, t ∈ Iio T := self_mem_nhdsWithin
    filter_upwards [hs, hl] with t hsmall ht
    calc
      K ≤ |K| + 1 := by linarith [le_abs_self K]
      _ ≤ 1 / U t := (le_div_iff₀ (hUp t ht)).2 (by
        simpa only [mul_comm] using ((lt_div_iff₀ hK).mp hsmall).le)
      _ ≤ Z t := hmajor t



end Problem
