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

open Set MeasureTheory
open scoped ENNReal

namespace FiniteRestart

private abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def jetSize (f : E → ℝ → E) (m : ℕ) (x : E) (t : ℝ) : ℝ :=
  ‖iteratedFDerivWithin ℝ m (↿f) (univ ×ˢ Ici 0) (x,t)‖

theorem force_jet_slice_budget {f : E → ℝ → E} (hf : AdmissibleForce f) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ≥ 0,
      (∫⁻ x : E, ENNReal.ofReal ((jetSize f m x t)^2)) ≤
        ENNReal.ofReal (A / (1+t)^6) := by
  obtain ⟨C, hC⟩ := hf.decay m 6
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have hb (x : E) (t : ℝ) (ht : 0 ≤ t) :
      jetSize f m x t ≤ K / (1+t)^3 / (1+‖x‖)^3 := by
    have h := hC x t ht
    rw [Real.rpow_ofNat] at h
    have h₁ : 1 + t ≤ 1 + ‖x‖ + t := by linarith [norm_nonneg x]
    have h₂ : 1 + ‖x‖ ≤ 1 + ‖x‖ + t := by linarith
    have hden : (1+t)^3 * (1+‖x‖)^3 ≤ (1+‖x‖+t)^6 := calc
      _ ≤ (1+‖x‖+t)^3 * (1+‖x‖+t)^3 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
          (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity) (by positivity)
      _ = _ := by ring
    calc
      _ ≤ C / (1+‖x‖+t)^6 := h
      _ ≤ K / (1+‖x‖+t)^6 :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ K / ((1+t)^3 * (1+‖x‖)^3) :=
        div_le_div_of_nonneg_left hK (by positivity) hden
      _ = _ := by rw [div_div]
  let W : E → ℝ := fun x => (1+‖x‖) ^ (-(6 : ℝ))
  have hi : Integrable W := by
    change Integrable (fun x : E => (1+‖x‖) ^ (-(6 : ℝ))) volume
    exact integrable_one_add_norm (by norm_num [E])
  have hn (x : E) : 0 ≤ W x := Real.rpow_nonneg (by positivity) _
  refine ⟨K^2 * (∫ x : E, W x), mul_nonneg (sq_nonneg _) (integral_nonneg hn), ?_⟩
  intro t ht
  let c := K^2 / (1+t)^6
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (by positivity)
  have hsq (x : E) : (jetSize f m x t)^2 ≤ c * W x := calc
    _ ≤ (K / (1+t)^3 / (1+‖x‖)^3)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hb x t ht) 2
    _ = _ := by
      dsimp only [c, W]
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
      field_simp [show 1+t ≠ 0 by linarith, show 1+‖x‖ ≠ 0 by positivity] <;> ring
  calc
    _ ≤ ∫⁻ x : E, ENNReal.ofReal (c * W x) :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hsq x)
    _ = ENNReal.ofReal (∫ x : E, c * W x) :=
      (ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
        (Filter.Eventually.of_forall fun x => mul_nonneg hc (hn x))).symm
    _ = _ := by
      rw [integral_const_mul]
      apply congrArg ENNReal.ofReal
      dsimp only [c]
      ring

theorem optimize_fourier_split {Q m d : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hs : ∀ R : ℝ, 0 < R →
      Q ≤ (m * Real.sqrt R + d / Real.sqrt R) / (Real.sqrt 2 * Real.pi)) :
    Q ≤ (Real.sqrt 2 / Real.pi) * Real.sqrt (m*d) := by
  let R := d/m
  let z := Real.sqrt R
  have hR : 0 < R := div_pos hd hm
  have hz : 0 < z := Real.sqrt_pos.2 hR
  have hz' : z^2 = d/m := Real.sq_sqrt hR.le
  have hmz : m*z^2 = d := by
    simpa only [mul_comm] using (eq_div_iff hm.ne').1 hz'
  have hroot : Real.sqrt (m*d) = m*z := by
    have he : m*d = (m*z)^2 := by rw [← hmz]; ring
    rw [he, Real.sqrt_sq (mul_nonneg hm.le hz.le)]
  have hbal : d/z = m*z := (div_eq_iff hz.ne').2 (by nlinarith only [hmz])
  calc
    Q ≤ (m*z + d/z) / (Real.sqrt 2 * Real.pi) := hs R hR
    _ = (Real.sqrt 2)^2 * (m*z) / (Real.sqrt 2 * Real.pi) := by
      rw [hbal, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ = _ := by
      rw [hroot]
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'] <;> ring

theorem exists_deadline_certificate (C M D B : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ∃ H > (0 : ℝ), C^4 * M^2 * D < (ν/4)^4 * H ∧ 2*B < ν*(1+H)^2 := by
  let L := C^4 * M^2 * D / (ν/4)^4
  let F := (2*B)/ν
  let H := 1 + max 0 (max L F)
  have hH : 0 < H := by dsimp only [H]; linarith [le_max_left (0:ℝ) (max L F)]
  have hL : L < H := by
    dsimp only [H]
    linarith [(le_max_left L F).trans (le_max_right 0 (max L F))]
  have hF : F < H := by
    dsimp only [H]
    linarith [(le_max_right L F).trans (le_max_right 0 (max L F))]
  have hH₂ : H ≤ (1+H)^2 := by nlinarith only [sq_nonneg H, hH]
  refine ⟨H, hH, ?_, ?_⟩
  · have hh : C^4 * M^2 * D < H * (ν/4)^4 := (div_lt_iff₀ (by positivity)).1 hL
    simpa only [mul_comm] using hh
  · have hh : 2*B < (1+H)^2 * ν := (div_lt_iff₀ hν).1 (hF.trans_le hH₂)
    simpa only [mul_comm] using hh

end FiniteRestart



end Problem
