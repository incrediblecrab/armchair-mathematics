```lean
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
```
