```lean
open MeasureTheory Set Filter
open scoped Topology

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

theorem realize_unforced_energy_identity {U : X → X} (hU : Differentiable ℝ U)
    (frame : Fin 3 → X) (x₀ : X) {ν a : ℝ} (hν : 0 < ν) (ha : a < 3/4)
    (hE : 0 < ∫ y, ‖U y‖^2) (hD : 0 < ∫ y, dissDensity frame U y) :
    ∃ R : ℝ, 0 < R ∧
      let V := shape U 0 0 1 R
      ∀ T t : ℝ, t < T →
        HasDerivAt (fun z : ℝ => ∫ x, ‖shape V x₀ a (1/2) (T-z) x‖^2)
          (-2*ν*(∫ x, dissDensity frame (shape V x₀ a (1/2) (T-t)) x)) t := by
  let E := ∫ y, ‖U y‖^2
  let D := ∫ y, dissDensity frame U y
  let k := 3/4-a
  have hk : 0 < k := sub_pos.mpr ha
  have hkE : 0 < k*E := mul_pos hk hE
  have hp : 0 < ν*D/(k*E) := div_pos (mul_pos hν hD) hkE
  let R := Real.sqrt (ν*D/(k*E))
  have hR : 0 < R := Real.sqrt_pos.2 hp
  have hR2 : R^2*(k*E) = ν*D := by
    rw [show R^2 = ν*D/(k*E) from Real.sq_sqrt hp.le, div_mul_cancel₀ _ hkE.ne']
  let V := shape U 0 0 1 R
  have hVE : (∫ y, ‖V y‖^2) = R^3*E := by
    have hh := energy_formula U (0:X) (a := 0) (b := 1) hR
    rw [show (3:ℝ)*1-2*0 = 3 by norm_num, Real.rpow_ofNat] at hh
    exact hh
  have hVD : (∫ y, dissDensity frame V y) = R*D := by
    have hh := dissipation_formula hU frame (0:X) (a := 0) (b := 1) hR
    rw [show (1:ℝ)-2*0 = 1 by norm_num, Real.rpow_one] at hh
    exact hh
  have hV : Differentiable ℝ V := by
    change Differentiable ℝ (fun x : X => R^(-(0:ℝ)) • U (R^(-(1:ℝ)) • (x-0)))
    fun_prop
  have hcoef : (3*(1/2:ℝ)-2*a)*(∫ y, ‖V y‖^2) =
      2*ν*(∫ y, dissDensity frame V y) := by
    rw [hVE, hVD, show 3*(1/2:ℝ)-2*a = 2*k by dsimp only [k]; ring]
    calc
      _ = 2*R*(R^2*(k*E)) := by ring
      _ = _ := by rw [hR2]; ring
  refine ⟨R, hR, ?_⟩
  intro T t ht
  change HasDerivAt (fun z : ℝ => ∫ x, ‖shape V x₀ a (1/2) (T-z) x‖^2)
    (-2*ν*(∫ x, dissDensity frame (shape V x₀ a (1/2) (T-t)) x)) t
  have h := energy_hasDerivAt V x₀ (a := a) (b := 1/2) ht
  rw [hcoef, show 3*(1/2:ℝ)-2*a-1 = 1/2-2*a by ring] at h
  rw [dissipation_formula hV frame x₀ (sub_pos.mpr ht)]
  convert h using 1 <;> ring

theorem restart_power_attainable {a W : ℝ} (ha : 1/2 ≤ a) (hW : 0 < W) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), W ≤ s^(1/2 : ℝ) * (s^(-a)*W) := by
  have hlt : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hlt, self_mem_nhdsWithin] with s hs1 hs'
  have hs : 0 < s := hs'
  rw [← mul_assoc, ← Real.rpow_add hs, ← sub_eq_add_neg]
  calc
    W = 1*W := (one_mul W).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hW.le
      rw [Real.rpow_def_of_pos hs, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg_of_nonpos_of_nonpos
        (Real.log_nonpos hs.le hs1.le) (sub_nonpos.mpr ha))

end ProfileIntegrals
```
