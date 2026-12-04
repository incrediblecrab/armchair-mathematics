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

open Set MeasureTheory

private theorem late_force_bound
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : AdmissibleForce f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ≥ 0,
      (eLpNorm (fun x => f x t) 2).toReal ≤ A / (1 + t)^3 := by
  obtain ⟨C, hC, hpoint⟩ := _root_.Problem.Problem.force_slice_pointwise hf
  let w (x : EuclideanSpace ℝ (Fin 3)) : ℝ := ((1 + ‖x‖)^3)⁻¹
  have hw₀ (x) : 0 ≤ w x := by dsimp only [w]; positivity
  have hwc : Continuous w := by
    have h : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => (1 + ‖x‖)^3) := by
      fun_prop
    exact h.inv₀ (fun x => by dsimp; positivity)
  have hw : MemLp w 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hwc.aestronglyMeasurable).2
    have hi : Integrable (fun x : EuclideanSpace ℝ (Fin 3) => (1 + ‖x‖)^(-(6 : ℝ))) :=
      integrable_one_add_norm (by norm_num)
    refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
    change (1 + ‖x‖)^(-(6 : ℝ)) = ‖w x‖^2
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (hw₀ x)]
    dsimp only [w]
    rw [inv_pow, ← pow_mul]
  let D := (eLpNorm w 2 volume).toReal
  refine ⟨C * D, mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro t ht
  let c := C / (1 + t)^3
  have hc : 0 ≤ c := div_nonneg hC (by positivity)
  have hg := hw.const_smul c
  have hmajor : ∀ᵐ x ∂volume, ‖f x t‖ ≤ ‖(c • w) x‖ :=
    Filter.Eventually.of_forall fun x => by
      change ‖f x t‖ ≤ ‖c * w x‖
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (hw₀ x))]
      simpa only [c, w, div_eq_mul_inv] using hpoint x t ht
  have hmeas := (_root_.Problem.Problem.force_slice_continuous hf ht).aestronglyMeasurable
    (μ := volume)
  calc
    _ ≤ (eLpNorm (c • w) 2 volume).toReal := by
      apply ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
      first
      | exact eLpNorm_mono_ae hmeas hmajor
      | exact eLpNorm_mono_ae hg.aestronglyMeasurable hmajor
      | exact eLpNorm_mono_ae hmajor
    _ = c * D := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul]
      simp [D, Real.norm_eq_abs, abs_of_nonneg hc]
    _ = _ := by change C / (1 + t)^3 * D = C * D / (1 + t)^3; ring

set_option maxHeartbeats 2000000 in
theorem late_enstrophy_decay_of_energy_and_enstrophy_inequalities
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : AdmissibleForce f) {ν c k L : ℝ}
    (hν : 0 < ν) (hc : 0 ≤ c) (hk : 0 ≤ k) (hL : 0 ≤ L) :
    ∃ M : ℝ, 0 < M ∧ ∀ (T : ℝ) (E Z : ℝ → ℝ),
      0 < T → ContinuousOn E (Icc 0 T) → ContinuousOn Z (Icc 0 T) →
      (∀ t ∈ Icc 0 T, 0 ≤ E t ∧ E t ≤ L ∧ 0 ≤ Z t) →
      (∀ t ∈ Ioo 0 T, ∃ e z : ℝ, HasDerivAt E e t ∧ HasDerivAt Z z t ∧
        e + ν * Z t ≤ 2 * (eLpNorm (fun x => f x t) 2).toReal * Real.sqrt (E t) ∧
        z ≤ c * (Z t)^3 + k * ((eLpNorm (fun x => f x t) 2).toReal)^2) →
      c / 2 * M^2 < T → Z T ≤ M / (T - c / 2 * M^2) := by
  obtain ⟨A, hA, hfA⟩ := late_force_bound hf
  let N (t : ℝ) := (eLpNorm (fun x => f x t) 2).toReal
  let r : ℝ := ν⁻¹
  have hr : 0 < r := inv_pos.mpr hν
  have hrν : r * ν = 1 := inv_mul_cancel₀ hν.ne'
  let B := 1 + k * A^2 + r * (2 * A * Real.sqrt L)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hkB : k * A^2 ≤ B := by
    dsimp only [B]
    linarith [show 0 ≤ r * (2 * A * Real.sqrt L) by positivity]
  have haB : r * (2 * A * Real.sqrt L) ≤ B := by
    dsimp only [B]
    linarith [show 0 ≤ k * A^2 by positivity]
  let M := r * L + 2 * B
  refine ⟨M, by dsimp only [M]; positivity, ?_⟩
  intro T E Z hT hEc hZc hEZ hd hlate
  let q (t : ℝ) := 1 / (1 + t)
  have hq01 (t : ℝ) (ht : 0 ≤ t) : 0 < q t ∧ q t ≤ 1 := by
    dsimp only [q]
    constructor
    · positivity
    · apply (div_le_iff₀ (by linarith : 0 < 1 + t)).2
      linarith
  have hq' (t : ℝ) (ht : 0 ≤ t) : HasDerivAt q (-(q t)^2) t := by
    have d : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    have hn : 1 + t ≠ 0 := by linarith
    have h := (hasDerivAt_const t (1 : ℝ)).div d hn
    convert h using 1 <;> first | rfl | (simp [q, div_pow, neg_div] <;> field_simp [hn] <;> ring)
  have hqc : ContinuousOn q (Icc 0 T) :=
    fun t ht => (hq' t ht.1).continuousAt.continuousWithinAt
  have hN (t : ℝ) (ht : 0 ≤ t) : N t ≤ A * (q t)^3 := by
    simpa [N, q, div_eq_mul_inv, inv_pow] using hfA t ht
  let W (t : ℝ) := Z t + B * (q t)^2
  let S (t : ℝ) := r * (L - E t) + 2 * B * (1 - q t)
  have hWc : ContinuousOn W (Icc 0 T) :=
    hZc.add (continuousOn_const.mul (hqc.pow 2))
  have hSc : ContinuousOn S (Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_const.sub hEc)).add
      (continuousOn_const.mul (continuousOn_const.sub hqc))
  have hWp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < W t :=
    add_pos_of_nonneg_of_pos (hEZ t ht).2.2 (mul_pos hB (pow_pos (hq01 t ht.1).1 2))
  have hZW (t : ℝ) : Z t ≤ W t :=
    le_add_of_nonneg_right (mul_nonneg hB.le (sq_nonneg _))
  have hS0 (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ S t :=
    add_nonneg (mul_nonneg hr.le (sub_nonneg.mpr (hEZ t ht).2.1))
      (mul_nonneg (by positivity) (sub_nonneg.mpr (hq01 t ht.1).2))
  have hSM (t : ℝ) (ht : t ∈ Icc 0 T) : S t ≤ M := by
    have h₁ := mul_le_mul_of_nonneg_left
      (show L - E t ≤ L by linarith [(hEZ t ht).1]) hr.le
    have h₂ := mul_le_mul_of_nonneg_left
      (show 1 - q t ≤ 1 by linarith [(hq01 t ht.1).1]) (show 0 ≤ 2 * B by positivity)
    dsimp only [S, M]
    linarith only [h₁, h₂]
  let G (t : ℝ) := S t / W t + c / 2 * (S t)^2 - t
  have hGc : ContinuousOn G (Icc 0 T) :=
    ((hSc.div hWc (fun t ht => (hWp t ht).ne')).add
      (continuousOn_const.mul (hSc.pow 2))).sub continuousOn_id
  have hgood (t : ℝ) (ht : t ∈ Ioo 0 T) :
      DifferentiableAt ℝ G t ∧ 0 ≤ deriv G t := by
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨e, z, he, hz, hen, hzen⟩ := hd t ht
    change e + ν * Z t ≤ 2 * N t * Real.sqrt (E t) at hen
    change z ≤ c * (Z t)^3 + k * (N t)^2 at hzen
    obtain ⟨hqp, hqle⟩ := hq01 t ht.1.le
    have hn0 : 0 ≤ N t := ENNReal.toReal_nonneg
    have hnt := hN t ht.1.le
    have hq32 : (q t)^3 ≤ (q t)^2 := by
      nlinarith only [mul_nonneg (sq_nonneg (q t)) (sub_nonneg.mpr hqle)]
    have hn₂ := hnt.trans (mul_le_mul_of_nonneg_left hq32 hA)
    have hnA : N t ≤ A := calc
      _ ≤ A * (q t)^3 := hnt
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_left₀ hqp.le hqle 3) hA
      _ = A := mul_one _
    have hsquare : (N t)^2 ≤ A^2 * (q t)^3 := calc
      _ = N t * N t := sq _
      _ ≤ A * (A * (q t)^3) := mul_le_mul hnA hnt hn0 hA
      _ = _ := by ring
    have he₁ : r * (e + ν * Z t) ≤ r * (2 * A * Real.sqrt L) * (q t)^2 := calc
      _ ≤ r * (2 * N t * Real.sqrt (E t)) := mul_le_mul_of_nonneg_left hen hr.le
      _ ≤ r * (2 * (A * (q t)^2) * Real.sqrt L) := by
        apply mul_le_mul_of_nonneg_left _ hr.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hn₂ (by norm_num))
          (Real.sqrt_le_sqrt (hEZ t ht').2.1) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
    have he₂ := he₁.trans (mul_le_mul_of_nonneg_right haB (sq_nonneg (q t)))
    rw [mul_add, ← mul_assoc r ν (Z t), hrν, one_mul] at he₂
    have hz₁ : k * (N t)^2 ≤ B * (q t)^3 := calc
      _ ≤ k * (A^2 * (q t)^3) := mul_le_mul_of_nonneg_left hsquare hk
      _ = k * A^2 * (q t)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hkB (pow_nonneg hqp.le 3)
    let s := -(r * e) + 2 * B * (q t)^2
    let w := z - 2 * B * (q t)^3
    have hs : W t ≤ s := by dsimp only [W, s]; linarith only [he₂]
    have hw : w ≤ c * (W t)^3 := calc
      w ≤ c * (Z t)^3 := by
        dsimp only [w]
        linarith only [hzen, hz₁, mul_nonneg hB.le (pow_nonneg hqp.le 3)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hEZ t ht').2.2 (hZW t) 3) hc
    have dq := hq' t ht.1.le
    have ds : HasDerivAt S s t := by
      have h := ((hasDerivAt_const t r).mul ((hasDerivAt_const t L).sub he)).add
        ((hasDerivAt_const t (2 * B)).mul ((hasDerivAt_const t (1 : ℝ)).sub dq))
      convert h using 1 <;> first | rfl | (simp [s] <;> ring)
    have dw : HasDerivAt W w t := by
      have h := hz.add ((hasDerivAt_const t B).mul (dq.pow 2))
      convert h using 1 <;> first | rfl | (simp [w, Pi.pow_apply] <;> ring)
    have hp := hWp t ht'
    have dg : HasDerivAt G ((s - W t) / W t + S t * (c * s - w / (W t)^2)) t := by
      have h := ((ds.div dw hp.ne').add
        ((hasDerivAt_const t (c / 2)).mul (ds.pow 2))).sub (hasDerivAt_id t)
      convert h using 1 <;> first | rfl |
        (norm_num [Pi.pow_apply] <;> field_simp [hp.ne'] <;> ring)
    have hratio : w / (W t)^2 ≤ c * s := calc
      _ ≤ c * W t := (div_le_iff₀ (pow_pos hp 2)).2 (by nlinarith only [hw])
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hc
    refine ⟨dg.differentiableAt, ?_⟩
    rw [dg.deriv]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hs) hp.le)
      (mul_nonneg (hS0 t ht') (sub_nonneg.mpr hratio))
  have hmono : MonotoneOn G (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hGc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hgood t ht).1.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hgood t ht).2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hT' : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hG0 : 0 ≤ G 0 := by
    dsimp only [G]
    rw [sub_zero]
    exact add_nonneg (div_nonneg (hS0 0 h0) (hWp 0 h0).le)
      (mul_nonneg (by positivity) (sq_nonneg _))
  have h_end : T ≤ S T / W T + c / 2 * (S T)^2 :=
    sub_nonneg.mp (hG0.trans (hmono h0 hT' hT.le))
  have hbound := h_end.trans (add_le_add
    (div_le_div_of_nonneg_right (hSM T hT') (hWp T hT').le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hS0 T hT') (hSM T hT') 2)
      (show 0 ≤ c / 2 by positivity)))
  have hlast : T - c / 2 * M^2 ≤ M / W T := by linarith only [hbound]
  apply (le_div_iff₀ (sub_pos.mpr hlate)).2
  calc
    Z T * (T - c / 2 * M^2) ≤ W T * (T - c / 2 * M^2) :=
      mul_le_mul_of_nonneg_right (hZW T) (sub_nonneg.mpr hlate.le)
    _ ≤ M := by simpa only [mul_comm] using (le_div_iff₀ (hWp T hT')).mp hlast



end Problem
