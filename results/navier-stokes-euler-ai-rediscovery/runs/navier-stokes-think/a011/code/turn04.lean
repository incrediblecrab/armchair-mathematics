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

open MeasureTheory

local notation "CutSpace" => EuclideanSpace ℝ (Fin 3)

private theorem cutoff_pair_estimate {a b : CutSpace → ℝ} {M : ℝ}
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    (hia : Integrable (fun x => a x ^ 2)) (hib : Integrable (fun x => b x ^ 2))
    (hM : 0 < M) (hMass : (∫ x, a x ^ 2) ≤ M) :
    Integrable (fun x => a x * b x) ∧
      (∫ x, a x * b x) ^ 2 ≤ M * ∫ x, b x ^ 2 := by
  have hi : Integrable (fun x => a x * b x) := by
    refine (hia.add hib).mono' (ha.mul hb) (Filter.Eventually.of_forall ?_)
    intro x
    change ‖a x * b x‖ ≤ a x ^ 2 + b x ^ 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [sq_nonneg (a x + b x), sq_nonneg (a x - b x),
      sq_nonneg (a x), sq_nonneg (b x)]
  let j := ∫ x, a x * b x
  have weighted : (2 * j * M) * j ≤ j ^ 2 * M + M ^ 2 * ∫ x, b x ^ 2 := calc
    _ = ∫ x, (2 * j * M) * (a x * b x) := by rw [integral_const_mul]
    _ ≤ ∫ x, j ^ 2 * a x ^ 2 + M ^ 2 * b x ^ 2 :=
      integral_mono (hi.const_mul _) ((hia.const_mul _).add (hib.const_mul _))
        (fun x => by nlinarith only [sq_nonneg (j * a x - M * b x)])
    _ = j ^ 2 * (∫ x, a x ^ 2) + M ^ 2 * ∫ x, b x ^ 2 := by
      rw [integral_add (hia.const_mul _) (hib.const_mul _)]
      simp only [integral_const_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hMass (sq_nonneg j)) _
  refine ⟨hi, ?_⟩
  change j ^ 2 ≤ M * ∫ x, b x ^ 2
  by_contra! h
  nlinarith only [weighted, mul_pos hM (sub_pos.mpr h)]

set_option maxHeartbeats 2400000 in
theorem cutoff_local_pressure_kinetic_and_tail_flux
    {v : CutSpace → CutSpace} {χ g p : CutSpace → ℝ}
    (hv : Continuous v) (hχ : Continuous χ) (hg : Continuous g)
    (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1)
    (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∀ x, g x ≤ 1)
    (hgi : Integrable (fun x => g x ^ 2))
    (hp : AEStronglyMeasurable p volume) (hpi : Integrable (fun x => p x ^ 2))
    (hpressure : (∫ x, p x ^ 2) ≤ ∫ x, (χ x ^ 7 * ‖v x‖ ^ 2) ^ 2)
    {E D R L : ℝ} (hE : 0 < E) (hD : 0 ≤ D) (hR : 0 < R) (hL : 0 ≤ L)
    (hu : Integrable (fun x => ‖v x‖ ^ 2)) (he : (∫ x, ‖v x‖ ^ 2) ≤ E)
    (hw : Integrable (fun x => (χ x ^ 4 * ‖v x‖) ^ 6))
    (hd : (∫ x, (χ x ^ 4 * ‖v x‖) ^ 6) ≤ D ^ 3) :
    let F := fun x => g x * ‖v x‖ / R * (|p x| + χ x ^ 7 * ‖v x‖ ^ 2 + L)
    Integrable F ∧ ∀ ε : ℝ, 0 < ε →
      (∫ x, F x) ≤ ε * D + 16 * E ^ 3 / (R ^ 4 * ε ^ 3) +
        L / R * Real.sqrt (E * ∫ x, g x ^ 2) := by
  let U := fun x : CutSpace => ‖v x‖
  let C := fun x : CutSpace => (χ x ^ 4 * U x) ^ 3
  let S := fun x : CutSpace => χ x ^ 7 * U x ^ 2
  let V := fun x : CutSpace => g x * U x
  let Z := fun x : CutSpace => |p x| + S x
  let F := fun x : CutSpace => V x / R * (Z x + L)
  change Integrable F ∧ ∀ ε : ℝ, 0 < ε →
    (∫ x, F x) ≤ ε * D + 16 * E ^ 3 / (R ^ 4 * ε ^ 3) +
      L / R * Real.sqrt (E * ∫ x, g x ^ 2)
  have hUm : Continuous U := hv.norm
  have hCm : Continuous C := ((hχ.pow 4).mul hUm).pow 3
  have hSm : Continuous S := (hχ.pow 7).mul (hUm.pow 2)
  have hVm : Continuous V := hg.mul hUm
  have hZm : AEStronglyMeasurable Z volume := by
    simpa only [Z, Real.norm_eq_abs] using hp.norm.add hSm.aestronglyMeasurable
  have hU₀ (x : CutSpace) : 0 ≤ U x := norm_nonneg _
  have hC₀ (x : CutSpace) : 0 ≤ C x := by dsimp [C, U]; positivity
  have hCpow (x : CutSpace) : C x ^ 2 = (χ x ^ 4 * U x) ^ 6 := by
    dsimp only [C]; ring
  have hCi : Integrable (fun x => C x ^ 2) := by simpa only [hCpow] using hw
  have hCd : (∫ x, C x ^ 2) ≤ D ^ 3 := by simpa only [hCpow] using hd
  obtain ⟨hYC, hYsq⟩ := cutoff_pair_estimate
    hUm.aestronglyMeasurable hCm.aestronglyMeasurable hu hCi hE he
  let Y := ∫ x, U x * C x
  have hY₂ : Y ^ 2 ≤ E * D ^ 3 :=
    hYsq.trans (mul_le_mul_of_nonneg_left hCd hE.le)
  have hSpt (x : CutSpace) : S x ^ 2 ≤ U x * C x := calc
    _ = (U x * C x) * χ x ^ 2 := by dsimp only [C, S]; ring
    _ ≤ (U x * C x) * 1 := mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_left₀ (hχ₀ x) (hχ₁ x) 2) (mul_nonneg (hU₀ x) (hC₀ x))
    _ = _ := mul_one _
  have hSi : Integrable (fun x => S x ^ 2) := by
    refine hYC.mono' (hSm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro x
    simpa only [Real.norm_of_nonneg (sq_nonneg (S x))] using hSpt x
  have hSY : (∫ x, S x ^ 2) ≤ Y := integral_mono hSi hYC hSpt
  have hpS : (∫ x, p x ^ 2) ≤ ∫ x, S x ^ 2 := hpressure
  have hZpt (x : CutSpace) : Z x ^ 2 ≤ 2 * (p x ^ 2 + S x ^ 2) := by
    dsimp only [Z]
    nlinarith only [sq_nonneg (|p x| - S x), sq_abs (p x)]
  have hmajor : Integrable (fun x => 2 * (p x ^ 2 + S x ^ 2)) := (hpi.add hSi).const_mul 2
  have hZi : Integrable (fun x => Z x ^ 2) := by
    have hm : AEStronglyMeasurable (fun x => Z x ^ 2) volume := by
      simpa only [pow_two] using hZm.mul hZm
    refine hmajor.mono' hm (Filter.Eventually.of_forall ?_)
    intro x
    simpa only [Real.norm_of_nonneg (sq_nonneg (Z x))] using hZpt x
  have hZY : (∫ x, Z x ^ 2) ≤ 4 * Y := calc
    _ ≤ ∫ x, 2 * (p x ^ 2 + S x ^ 2) := integral_mono hZi hmajor hZpt
    _ = 2 * ((∫ x, p x ^ 2) + ∫ x, S x ^ 2) := by rw [integral_const_mul, integral_add hpi hSi]
    _ ≤ _ := by linarith only [hpS, hSY]
  have hVpt (x : CutSpace) : V x ^ 2 ≤ U x ^ 2 := by
    apply pow_le_pow_left₀ (mul_nonneg (hg₀ x) (hU₀ x))
    simpa only [V, one_mul] using mul_le_mul_of_nonneg_right (hg₁ x) (hU₀ x)
  have hVi : Integrable (fun x => V x ^ 2) := by
    refine hu.mono' (hVm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro x
    simpa only [Real.norm_of_nonneg (sq_nonneg (V x))] using hVpt x
  have hVE : (∫ x, V x ^ 2) ≤ E := (integral_mono hVi hu hVpt).trans he
  obtain ⟨hiN, hn₂⟩ := cutoff_pair_estimate hVm.aestronglyMeasurable hZm hVi hZi hE hVE
  let N := ∫ x, V x * Z x
  have hn₄ : N ^ 4 ≤ 16 * E ^ 3 * D ^ 3 := calc
    _ = (N ^ 2) ^ 2 := by ring
    _ ≤ (E * (4 * Y)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg N) (hn₂.trans (mul_le_mul_of_nonneg_left hZY hE.le)) 2
    _ = (16 * E ^ 2) * Y ^ 2 := by ring
    _ ≤ (16 * E ^ 2) * (E * D ^ 3) := mul_le_mul_of_nonneg_left hY₂ (by positivity)
    _ = _ := by ring
  obtain ⟨hiT, ht₂⟩ := cutoff_pair_estimate
    hUm.aestronglyMeasurable hg.aestronglyMeasurable hu hgi hE he
  let T := ∫ x, U x * g x
  have hT : T ≤ Real.sqrt (E * ∫ x, g x ^ 2) := by
    have hnn := mul_nonneg hE.le (integral_nonneg fun x : CutSpace => sq_nonneg (g x))
    by_contra! h
    have hlt : Real.sqrt (E * ∫ x, g x ^ 2) ^ 2 < T ^ 2 := by gcongr
    rw [Real.sq_sqrt hnn] at hlt
    exact (not_lt_of_ge ht₂) hlt
  have split : F = fun x => R⁻¹ * (V x * Z x) + (L / R) * (U x * g x) := by
    funext x
    dsimp only [F, V, div_eq_mul_inv]
    ring
  have hiN' := hiN.const_mul R⁻¹
  have hiT' := hiT.const_mul (L / R)
  have hmass : (∫ x, F x) = N / R + L / R * T := by
    rw [split, integral_add hiN' hiT']
    simp only [integral_const_mul, N, T, div_eq_mul_inv]
    ring
  refine ⟨split ▸ hiN'.add hiT', ?_⟩
  intro ε hε
  let r := 16 * E ^ 3 / (R ^ 4 * ε ^ 3)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs₀ : 0 ≤ ε * D + r := add_nonneg (mul_nonneg hε.le hD) hr
  have hpow : (N / R) ^ 4 ≤ (ε * D + r) ^ 4 := calc
    _ = N ^ 4 / R ^ 4 := div_pow _ _ _
    _ ≤ (16 * E ^ 3 * D ^ 3) / R ^ 4 := div_le_div_of_nonneg_right hn₄ (by positivity)
    _ = (ε * D) ^ 3 * r := by dsimp only [r]; field_simp [hR.ne', hε.ne'] <;> ring
    _ ≤ (ε * D + r) ^ 3 * (ε * D + r) :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg hε.le hD) (le_add_of_nonneg_right hr) 3)
        (le_add_of_nonneg_left (mul_nonneg hε.le hD)) hr (by positivity)
    _ = _ := by ring
  have hN : N / R ≤ ε * D + r := by
    by_contra! h
    exact (not_lt_of_ge hpow) (by gcongr)
  rw [hmass]
  exact add_le_add hN (mul_le_mul_of_nonneg_left hT (div_nonneg hL hR.le))



end Problem
