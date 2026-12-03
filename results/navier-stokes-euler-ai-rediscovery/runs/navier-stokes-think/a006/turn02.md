```lean
open MeasureTheory

set_option maxHeartbeats 3000000 in
theorem quartic_cutoff_kinetic_flux_absorption
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : Continuous u) (hu₂ : Integrable (fun x => ‖u x‖ ^ 2))
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hφ₀ : ∀ x, 0 ≤ φ x)
    {L B δ : ℝ} (hL : 0 ≤ L) (hB : 0 < B) (hδ : 0 < δ)
    (hslope : ∀ x, ‖fderiv ℝ φ x‖ ≤ L)
    (hlocal : (∫ x, (φ x ^ 2 * ‖u x‖) ^ 6) ≤ B ^ 3) :
    Integrable (fun x => |2 * φ x ^ 3 * ‖u x‖ ^ 2 * (fderiv ℝ φ x) (u x)|) ∧
    (∫ x, |2 * φ x ^ 3 * ‖u x‖ ^ 2 * (fderiv ℝ φ x) (u x)|) ≤
      (3 / 2 : ℝ) * δ * B * (∫ x, ‖u x‖ ^ 2) + L ^ 4 / (2 * δ ^ 3) := by
  let a : ℝ := δ * B
  have ha : 0 < a := mul_pos hδ hB
  have scalar (r s d : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : |d| ≤ L * s) :
      2 * a ^ 3 * |2 * r ^ 3 * s ^ 2 * d| ≤
        3 * a ^ 4 * s ^ 2 + L ^ 4 * (r ^ 2 * s) ^ 6 := by
    let y : ℝ := L * r ^ 3 * s
    have hy : 0 ≤ y := by dsimp only [y]; positivity
    have hj : |2 * r ^ 3 * s ^ 2 * d| ≤ 2 * s ^ 2 * y := calc
      _ = (2 * r ^ 3 * s ^ 2) * |d| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * r ^ 3 * s ^ 2 by positivity)]
      _ ≤ (2 * r ^ 3 * s ^ 2) * (L * s) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by dsimp only [y]; ring
    have hquart : 4 * a ^ 3 * y ≤ 3 * a ^ 4 + y ^ 4 := by
      nlinarith only [mul_nonneg (sq_nonneg (a - y))
        (show 0 ≤ 3 * a ^ 2 + 2 * a * y + y ^ 2 by positivity)]
    calc
      _ ≤ 2 * a ^ 3 * (2 * s ^ 2 * y) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
      _ = s ^ 2 * (4 * a ^ 3 * y) := by ring
      _ ≤ s ^ 2 * (3 * a ^ 4 + y ^ 4) :=
        mul_le_mul_of_nonneg_left hquart (sq_nonneg s)
      _ = _ := by dsimp only [y]; ring

  let U := fun x => ‖u x‖ ^ 2
  let V := fun x => (φ x ^ 2 * ‖u x‖) ^ 6
  let J := fun x => |2 * φ x ^ 3 * ‖u x‖ ^ 2 * (fderiv ℝ φ x) (u x)|
  have cutInt (g : EuclideanSpace ℝ (Fin 3) → ℝ) (hg : Continuous g)
      (hz : ∀ x, φ x = 0 → g x = 0) : Integrable g := by
    apply hg.integrable_of_hasCompactSupport
    change IsCompact (closure (Function.support g))
    apply IsCompact.of_isClosed_subset
      (show IsCompact (closure (Function.support φ)) from hc) isClosed_closure
    apply closure_mono
    intro x hx hzero
    exact hx (hz x hzero)
  have hcφ : Continuous φ := hφ.continuous
  have hcD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hDu : Continuous (fun x => (fderiv ℝ φ x) (u x)) := by
    first | exact hcD.clm_apply hu | fun_prop
  have hU : Integrable U := hu₂
  have hV : Integrable V := by
    apply cutInt
    · exact ((hcφ.pow 2).mul hu.norm).pow 6
    · intro x hx
      simp [V, hx]
  have hJ : Integrable J := by
    apply cutInt
    · exact (((continuous_const.mul (hcφ.pow 3)).mul (hu.norm.pow 2)).mul hDu).abs
    · intro x hx
      simp [J, hx]
  have hpoint (x : EuclideanSpace ℝ (Fin 3)) :
      2 * a ^ 3 * J x ≤ 3 * a ^ 4 * U x + L ^ 4 * V x := by
    apply scalar (φ x) ‖u x‖ ((fderiv ℝ φ x) (u x)) (hφ₀ x) (norm_nonneg _)
    simpa only [Real.norm_eq_abs] using
      ((fderiv ℝ φ x).le_opNorm (u x)).trans
        (mul_le_mul_of_nonneg_right (hslope x) (norm_nonneg (u x)))
  have h₁ : Integrable (fun x => 3 * a ^ 4 * U x) := hU.const_mul _
  have h₂ : Integrable (fun x => L ^ 4 * V x) := hV.const_mul _
  have hsum : 2 * a ^ 3 * (∫ x, J x) ≤
      3 * a ^ 4 * (∫ x, U x) + L ^ 4 * B ^ 3 := calc
    _ = ∫ x, (2 * a ^ 3) * J x := by rw [integral_const_mul]
    _ ≤ ∫ x, (3 * a ^ 4 * U x + L ^ 4 * V x) :=
      integral_mono (hJ.const_mul _) (h₁.add h₂) hpoint
    _ = 3 * a ^ 4 * (∫ x, U x) + L ^ 4 * (∫ x, V x) := by
      rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hlocal (by positivity : 0 ≤ L ^ 4))
  have halg (w : ℝ) :
      2 * a ^ 3 * ((3 / 2 : ℝ) * δ * B * w + L ^ 4 / (2 * δ ^ 3)) =
        3 * a ^ 4 * w + L ^ 4 * B ^ 3 := by
    dsimp only [a]
    field_simp [hδ.ne'] <;> ring
  refine ⟨hJ, ?_⟩
  change (∫ x, J x) ≤ (3 / 2 : ℝ) * δ * B * (∫ x, U x) + L ^ 4 / (2 * δ ^ 3)
  apply le_of_not_gt
  intro hgt
  have hh := mul_lt_mul_of_pos_left hgt (by positivity : 0 < 2 * a ^ 3)
  rw [halg] at hh
  exact (not_lt_of_ge hsum) hh
```
