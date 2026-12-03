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
open scoped RealInnerProductSpace Topology

namespace ProfileIntegrals

private abbrev X := EuclideanSpace ℝ (Fin 3)

noncomputable def shape (U : X → X) (x₀ : X) (a b s : ℝ) (x : X) : X :=
  s ^ (-a) • U (s ^ (-b) • (x - x₀))

theorem integral_profile_shift (H : X → ℝ) (x₀ : X) {s b : ℝ} (hs : 0 < s) :
    (∫ x : X, H (s ^ (-b) • (x - x₀))) = s ^ (3*b) * ∫ y, H y := by
  have he : |((s ^ (-b)) ^ (3 : ℕ))⁻¹| = s ^ (3*b) := by
    rw [Real.rpow_neg hs.le, inv_pow, inv_inv, abs_of_pos (by positivity),
      mul_comm (3 : ℝ) b, Real.rpow_mul hs.le, Real.rpow_ofNat]
  calc
    _ = ∫ x : X, H (s ^ (-b) • x) :=
      integral_sub_right_eq_self (fun x : X => H (s ^ (-b) • x)) x₀
    _ = |((s ^ (-b)) ^ Module.finrank ℝ X)⁻¹| • ∫ x, H x :=
      Measure.integral_comp_smul volume H _
    _ = _ := by rw [show Module.finrank ℝ X = 3 by simp [X], he, smul_eq_mul]

theorem energy_formula (U : X → X) (x₀ : X) {a b s : ℝ} (hs : 0 < s) :
    (∫ x, ‖shape U x₀ a b s x‖ ^ 2) =
      s ^ (3*b-2*a) * ∫ y, ‖U y‖ ^ 2 := by
  calc
    _ = (s ^ (-a))^2 * ∫ x : X, ‖U (s ^ (-b) • (x-x₀))‖^2 := by
      simp only [shape, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hs _),
        mul_pow, integral_const_mul]
    _ = _ := by
      rw [integral_profile_shift (fun y => ‖U y‖^2) x₀ hs, ← mul_assoc, pow_two,
        ← Real.rpow_add hs, ← Real.rpow_add hs, show -a + -a + 3*b = 3*b-2*a by ring]

theorem energy_hasDerivAt (U : X → X) (x₀ : X) {a b t T : ℝ} (ht : t < T) :
    HasDerivAt (fun z : ℝ => ∫ x, ‖shape U x₀ a b (T-z) x‖^2)
      (-((3*b-2*a)*(∫ y, ‖U y‖^2))*(T-t)^(3*b-2*a-1)) t := by
  let E := ∫ y, ‖U y‖^2
  let q := 3*b-2*a
  have hsub := (hasDerivAt_const t T).sub (hasDerivAt_id t)
  change HasDerivAt (fun z : ℝ => T-z) ((0:ℝ)-1) t at hsub
  rw [zero_sub] at hsub
  have hp : HasDerivAt (fun z : ℝ => (T-z)^q) ((q*(T-t)^(q-1))*(-1)) t :=
    (Real.hasDerivAt_rpow_const (p := q) (Or.inl (sub_pos.mpr ht).ne')).comp t hsub
  have h : HasDerivAt (fun z : ℝ => (T-z)^q * E) (((q*(T-t)^(q-1))*(-1))*E) t :=
    hp.mul_const E
  rw [show ((q*(T-t)^(q-1))*(-1))*E = -(q*E)*(T-t)^(q-1) by ring] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds ht] with z hz
  exact energy_formula U x₀ (sub_pos.mpr hz)

theorem shape_fderiv_apply {U : X → X} (hU : Differentiable ℝ U)
    (x₀ x e : X) {a b s : ℝ} (hs : 0 < s) :
    fderiv ℝ (shape U x₀ a b s) x e =
      s^(-a-b) • fderiv ℝ U (s^(-b) • (x-x₀)) e := by
  let r : ℝ := s^(-b)
  have hsub : HasFDerivAt (fun z : X => z-x₀) (ContinuousLinearMap.id ℝ X) x :=
    (hasFDerivAt_id x).sub_const x₀
  have h := ((hU (r • (x-x₀))).hasFDerivAt.comp x
    (hsub.const_smul r)).const_smul (s^(-a) : ℝ)
  change HasFDerivAt (shape U x₀ a b s)
    (s^(-a) • (fderiv ℝ U (r • (x-x₀))).comp (r • ContinuousLinearMap.id ℝ X)) x at h
  rw [h.fderiv]
  simp [r, smul_smul, sub_eq_add_neg, Real.rpow_add hs]

noncomputable def dissDensity (frame : Fin 3 → X) (u : X → X) (x : X) : ℝ :=
  ∑ i, ‖fderiv ℝ u x (frame i)‖^2

theorem dissipation_formula {U : X → X} (hU : Differentiable ℝ U)
    (frame : Fin 3 → X) (x₀ : X) {a b s : ℝ} (hs : 0 < s) :
    (∫ x, dissDensity frame (shape U x₀ a b s) x) =
      s^(b-2*a) * ∫ y, dissDensity frame U y := by
  have hd (x : X) : dissDensity frame (shape U x₀ a b s) x =
      (s^(-a-b))^2 * dissDensity frame U (s^(-b) • (x-x₀)) := by
    unfold dissDensity
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [shape_fderiv_apply hU x₀ x (frame i) hs, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hs _), mul_pow]
  calc
    _ = (s^(-a-b))^2 * ∫ x : X, dissDensity frame U (s^(-b) • (x-x₀)) := by
      simp only [hd, integral_const_mul]
    _ = _ := by
      rw [integral_profile_shift (dissDensity frame U) x₀ hs, ← mul_assoc, pow_two,
        ← Real.rpow_add hs, ← Real.rpow_add hs,
        show -a-b + (-a-b) + 3*b = b-2*a by ring]

theorem work_majorant {U g : X → X} {M : ℝ}
    (hU : Integrable U) (hg : ∀ y, ‖g y‖ ≤ M) :
    |∫ y, ⟪U y, g y⟫_ℝ| ≤ M * ∫ y, ‖U y‖ := by
  calc
    |∫ y, ⟪U y, g y⟫_ℝ| ≤ ∫ y, ‖U y‖ * M := by
      change ‖∫ y, ⟪U y, g y⟫_ℝ‖ ≤ _
      apply norm_integral_le_of_norm_le (hU.norm.mul_const M)
      filter_upwards with y
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hg y) (norm_nonneg _))
    _ = _ := by rw [integral_mul_const, mul_comm]

theorem profile_work_bound {U : X → X} (hU : Integrable U)
    {f : X → ℝ → X} (hf : AdmissibleForce f) :
    ∃ C : ℝ, ∀ (x₀ : X) (a b s t : ℝ), 0 < s → 0 ≤ t →
      |∫ x, ⟪shape U x₀ a b s x, f x t⟫_ℝ| ≤ C * s^(3*b-a) := by
  obtain ⟨M, hM⟩ := hf.decay 0 0
  refine ⟨M * ∫ y, ‖U y‖, ?_⟩
  intro x₀ a b s t hs ht
  let g := fun y : X => f (x₀ + s^b • y) t
  have hg (y : X) : ‖g y‖ ≤ M := by
    have hh : ‖(↿f) (x₀ + s^b • y,t)‖ ≤ M := by simpa using hM (x₀ + s^b • y) t ht
    exact hh
  have hinv (x : X) : g (s^(-b) • (x-x₀)) = f x t := by
    dsimp only [g]
    rw [smul_smul, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, one_smul,
      add_comm x₀, sub_add_cancel]
  have hw : (∫ x, ⟪shape U x₀ a b s x, f x t⟫_ℝ) =
      s^(3*b-a) * ∫ y, ⟪U y, g y⟫_ℝ := by
    calc
      _ = ∫ x : X, s^(-a) * ⟪U (s^(-b) • (x-x₀)), g (s^(-b) • (x-x₀))⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hinv, shape, real_inner_smul_left]
      _ = _ := by
        rw [integral_const_mul, integral_profile_shift (fun y => ⟪U y, g y⟫_ℝ) x₀ hs,
          ← mul_assoc, ← Real.rpow_add hs, show -a + 3*b = 3*b-a by ring]
  rw [hw, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _), mul_comm (M * ∫ y, ‖U y‖)]
  exact mul_le_mul_of_nonneg_left (work_majorant hU hg) (Real.rpow_nonneg hs.le _)

theorem balance_of_energy_identity {U : X → X}
    (hU : Differentiable ℝ U) (hiU : Integrable U)
    {f : X → ℝ → X} (hf : AdmissibleForce f)
    (frame : Fin 3 → X) (x₀ : X) {T a b ν : ℝ} (hT : 0 < T)
    (hid : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      deriv (fun z : ℝ => ∫ x, ‖shape U x₀ a b (T-z) x‖^2) (T-s) =
        -2*ν*(∫ x, dissDensity frame (shape U x₀ a b s) x) +
        2*(∫ x, ⟪shape U x₀ a b s x, f x (T-s)⟫_ℝ)) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (3*b-2*a)*(∫ y, ‖U y‖^2)*s^(3*b-2*a-1) =
        2*(ν*(∫ y, dissDensity frame U y))*s^(b-2*a) -
        2*(∫ x, ⟪shape U x₀ a b s x, f x (T-s)⟫_ℝ) ∧
      |∫ x, ⟪shape U x₀ a b s x, f x (T-s)⟫_ℝ| ≤ C*s^(3*b-a) := by
  obtain ⟨C, hC⟩ := profile_work_bound hiU hf
  refine ⟨C, ?_⟩
  have hlt : ∀ᶠ s : ℝ in 𝓝[>] 0, s < T :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)
  filter_upwards [hid, hlt, self_mem_nhdsWithin] with s hst hsT hs'
  have hs : 0 < s := hs'
  refine ⟨?_, hC x₀ a b s (T-s) hs (sub_pos.mpr hsT).le⟩
  have ht : T-s < T := sub_lt_self _ hs
  rw [(energy_hasDerivAt U x₀ (a := a) (b := b) ht).deriv,
    show T-(T-s) = s by ring, dissipation_formula hU frame x₀ hs] at hst
  linarith only [hst]

end ProfileIntegrals



end Problem
