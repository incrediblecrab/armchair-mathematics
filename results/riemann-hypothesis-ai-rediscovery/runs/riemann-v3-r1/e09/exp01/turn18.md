```lean
open Set
open scoped BigOperators

noncomputable def dyadicSamplingStep : ℂ :=
  ((2 * Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I

noncomputable def dyadicFitDiff (F : ℂ → ℝ → ℂ) (s : ℂ) (x : ℝ) : ℂ :=
  F s x - 2 * F (s + dyadicSamplingStep) x +
    F (s + dyadicSamplingStep + dyadicSamplingStep) x

noncomputable def dyadicFitD0 (s : ℂ) (x : ℝ) : ℂ := (x : ℂ)^(-s)
noncomputable def dyadicFitD1 (s : ℂ) (x : ℝ) : ℂ := (-s) * (x : ℂ)^(-s-1)
noncomputable def dyadicFitD2 (s : ℂ) (x : ℝ) : ℂ := (-s)*(-s-1) * (x : ℂ)^(-s-2)

theorem dyadic_fit_step_re : dyadicSamplingStep.re = 0 := by
  simp only [dyadicSamplingStep, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    mul_zero, zero_mul, sub_self]

theorem dyadic_fit_power_deriv (u : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ)^u) (u * (x : ℂ)^(u-1)) x := by
  have hd : HasDerivAt (fun z : ℂ => z^u) (u * (x : ℂ)^(u-1)) (x : ℂ) := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (x : ℂ)).cpow_const (c := u) (Or.inl hx : (x : ℂ) ∈ Complex.slitPlane))
  exact hd.comp_ofReal

theorem dyadic_fit_diff_deriv {F G : ℂ → ℝ → ℂ} {x : ℝ}
    (hd : ∀ u, HasDerivAt (F u) (G u x) x) (s : ℂ) :
    HasDerivAt (dyadicFitDiff F s) (dyadicFitDiff G s x) x :=
  ((hd s).sub ((hd _).const_mul 2)).add (hd _)

theorem dyadic_fit_kernel_derivs (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (dyadicFitDiff dyadicFitD0 s) (dyadicFitDiff dyadicFitD1 s x) x ∧
    HasDerivAt (dyadicFitDiff dyadicFitD1 s) (dyadicFitDiff dyadicFitD2 s x) x ∧
    ContinuousAt (dyadicFitDiff dyadicFitD2 s) x := by
  have h₁ (u : ℂ) : HasDerivAt (dyadicFitD1 u) (dyadicFitD2 u x) x := by
    simpa only [dyadicFitD1, dyadicFitD2, mul_assoc,
      show -u-1-1 = -u-2 by ring] using (dyadic_fit_power_deriv (-u-1) hx).const_mul (-u)
  have hc (u : ℂ) : ContinuousAt (dyadicFitD2 u) x :=
    continuousAt_const.mul (dyadic_fit_power_deriv (-u-2) hx).continuousAt
  exact ⟨dyadic_fit_diff_deriv (fun u => dyadic_fit_power_deriv (-u) hx) s,
    dyadic_fit_diff_deriv h₁ s,
    ((hc s).sub (continuousAt_const.mul (hc (s+dyadicSamplingStep)))).add (hc _)⟩

theorem dyadic_fit_power_period (j : ℕ) (u : ℂ) :
    ((((2 : ℝ)^j : ℝ) : ℂ)^(u-dyadicSamplingStep)) =
      (((2 : ℝ)^j : ℝ) : ℂ)^u := by
  have hp : 0 < (2 : ℝ)^j := by positivity
  have hL : ((Real.log 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  let A : ℂ := ((Real.log ((2 : ℝ)^j) : ℝ) : ℂ)
  have he : Complex.exp (A * (-dyadicSamplingStep)) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨-(j : ℤ), ?_⟩
    dsimp only [A, dyadicSamplingStep]
    rw [Real.log_pow]
    push_cast
    field_simp [hL] <;> ring
  simp only [Complex.cpow_def_of_ne_zero (show (((2 : ℝ)^j : ℝ) : ℂ) ≠ 0 by
    exact_mod_cast hp.ne'), ← Complex.ofReal_log hp.le]
  change Complex.exp (A*(u-dyadicSamplingStep)) = Complex.exp (A*u)
  rw [sub_eq_add_neg, mul_add, Complex.exp_add, he, mul_one]

theorem dyadic_fit_kernel_clamped (s : ℂ) (j : ℕ) :
    dyadicFitDiff dyadicFitD0 s ((2 : ℝ)^j) = 0 ∧
      dyadicFitDiff dyadicFitD1 s ((2 : ℝ)^j) = 0 := by
  let X : ℂ := (((2 : ℝ)^j : ℝ) : ℂ)
  have h₀ (v : ℂ) : X^(-(v+dyadicSamplingStep)) = X^(-v) := by
    rw [show -(v+dyadicSamplingStep) = -v-dyadicSamplingStep by ring]
    exact dyadic_fit_power_period j (-v)
  have h₁ (v : ℂ) : X^(-(v+dyadicSamplingStep)-1) = X^(-v-1) := by
    rw [show -(v+dyadicSamplingStep)-1 = (-v-1)-dyadicSamplingStep by ring]
    exact dyadic_fit_power_period j (-v-1)
  constructor
  · change X^(-s) - 2*X^(-(s+dyadicSamplingStep)) +
      X^(-(s+dyadicSamplingStep+dyadicSamplingStep)) = 0
    simp only [h₀]; ring
  · change (-s)*X^(-s-1) - 2*(-(s+dyadicSamplingStep)*X^(-(s+dyadicSamplingStep)-1)) +
      (-(s+dyadicSamplingStep+dyadicSamplingStep))*X^(-(s+dyadicSamplingStep+dyadicSamplingStep)-1) = 0
    simp only [h₁]; ring

theorem dyadic_fit_kernel_curvature {s : ℂ} {X x σ R : ℝ}
    (hX : 1 ≤ X) (hx : X ≤ x) (hσ : 0 < σ) (hs : σ ≤ s.re) (hR : ‖s‖ ≤ R) :
    let P₀ := R + 2*‖dyadicSamplingStep‖
    ‖dyadicFitDiff dyadicFitD2 s x‖ ≤ 4 * (P₀*(P₀+1)) * X^(-σ-2) := by
  let h := dyadicSamplingStep
  let P₀ := R + 2*‖h‖
  let B := P₀*(P₀+1)*X^(-σ-2)
  change ‖dyadicFitD2 s x - 2*dyadicFitD2 (s+h) x + dyadicFitD2 (s+h+h) x‖ ≤
    4*(P₀*(P₀+1))*X^(-σ-2)
  have hx₀ : 0 < x := zero_lt_one.trans_le (hX.trans hx)
  have hP : 0 ≤ P₀ := by dsimp [P₀]; linarith [norm_nonneg s, norm_nonneg h]
  have hnode (v : ℂ) (hv : σ ≤ v.re) (hn : ‖v‖ ≤ P₀) : ‖dyadicFitD2 v x‖ ≤ B := by
    have hc : ‖(x : ℂ)^(-v-2)‖ = x^(-v.re-2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₀]
      norm_num [Complex.sub_re]
    have hlin : ‖-v-1‖ ≤ P₀+1 := by
      have hh := norm_sub_le (-v) (1 : ℂ)
      rw [norm_neg, norm_one] at hh
      linarith only [hn, hh]
    have hp : x^(-v.re-2) ≤ X^(-σ-2) :=
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hX) hx (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
    simp only [dyadicFitD2, norm_mul, norm_neg, hc]
    exact mul_le_mul (mul_le_mul hn hlin (norm_nonneg _) hP) hp
      (Real.rpow_nonneg hx₀.le _) (by positivity)
  have hr₁ : (s+h).re = s.re := by simp only [h, Complex.add_re, dyadic_fit_step_re, add_zero]
  have hr₂ : (s+h+h).re = s.re := by simp only [h, Complex.add_re, dyadic_fit_step_re, add_zero]
  have n₀ : ‖s‖ ≤ P₀ := by dsimp only [P₀]; linarith [norm_nonneg h]
  have n₁ : ‖s+h‖ ≤ P₀ := by dsimp only [P₀]; linarith [norm_add_le s h, norm_nonneg h]
  have n₂ : ‖s+h+h‖ ≤ P₀ := by dsimp only [P₀]; linarith [norm_add_le (s+h) h, norm_add_le s h]
  have hn := (norm_add_le (dyadicFitD2 s x - 2*dyadicFitD2 (s+h) x)
    (dyadicFitD2 (s+h+h) x)).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hn
  have H := hnode s hs n₀
  have H₁ := hnode (s+h) (hr₁.symm ▸ hs) n₁
  have H₂ := hnode (s+h+h) (hr₂.symm ▸ hs) n₂
  dsimp only [B] at H H₁ H₂
  linarith only [hn, H, H₁, H₂]

noncomputable def dyadicFitBlock (v : ℕ → ℂ) (j : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico (2^j) (2*2^j), v n * dyadicFitDiff dyadicFitD0 s (n : ℝ)

theorem dyadic_fit_block_entire (v : ℕ → ℂ) (j : ℕ) :
    Differentiable ℂ (dyadicFitBlock v j) := by
  let S : Finset ℕ := Finset.Ico (2^j) (2*2^j)
  have he : dyadicFitBlock v j = fun s : ℂ => ∑ n ∈ S, v n *
      (Complex.exp (Complex.log (n : ℂ)*(-s)) -
       2*Complex.exp (Complex.log (n : ℂ)*(-(s+dyadicSamplingStep))) +
       Complex.exp (Complex.log (n : ℂ)*(-(s+dyadicSamplingStep+dyadicSamplingStep)))) := by
    funext s
    unfold dyadicFitBlock
    apply Finset.sum_congr rfl
    intro n hn
    have hp := lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) j) (Finset.mem_Ico.mp hn).1
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [dyadicFitDiff, dyadicFitD0, Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hne]
  rw [he]
  fun_prop
```
