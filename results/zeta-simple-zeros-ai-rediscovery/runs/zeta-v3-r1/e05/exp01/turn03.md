```lean
open Set MeasureTheory
open scoped Interval

theorem repeated_ibp_phase_bound {a b ω C : ℝ} (N : ℕ) (W : ℕ → ℝ → ℂ)
    (hd : ∀ j < N, ∀ x ∈ uIcc a b, HasDerivAt (W j) (W (j + 1) x) x)
    (hi : ∀ j < N, IntervalIntegrable (W (j + 1)) volume a b)
    (hz : ∀ j < N, W j a = 0 ∧ W j b = 0)
    (hC : ∀ x ∈ uIoc a b, ‖W N x‖ ≤ C) :
    |ω| ^ N * ‖∫ x in a..b, W 0 x * Complex.exp ((x : ℂ) * ((ω : ℂ) * Complex.I))‖
      ≤ C * |b - a| := by
  let c : ℂ := (ω : ℂ) * Complex.I
  let E : ℝ → ℂ := fun x => Complex.exp ((x : ℂ) * c)
  let J : ℕ → ℂ := fun j => ∫ x in a..b, W j x * E x
  have he (x : ℝ) : HasDerivAt E (E x * c) x := by
    have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    simpa [E] using (hx.mul_const c).cexp
  have hc : ‖c‖ = |ω| := by simp [c, norm_mul, Real.norm_eq_abs]
  have hE (x : ℝ) : ‖E x‖ = 1 := by
    simp [E, c, Complex.norm_exp, Complex.mul_re]
  have hcont : Continuous E := continuous_iff_continuousAt.mpr fun x => (he x).continuousAt
  have hei : IntervalIntegrable (fun x => E x * c) volume a b :=
    (hcont.mul continuous_const).intervalIntegrable a b
  have step (j : ℕ) (hj : j < N) : |ω| * ‖J j‖ = ‖J (j + 1)‖ := by
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (v := E) (v' := fun x => E x * c) (hd j hj) (fun x _ => he x) (hi j hj) hei
    have hJ : J j * c = -(J (j + 1)) := by
      simpa only [J, (hz j hj).1, (hz j hj).2, zero_mul, sub_zero, zero_sub,
        ← mul_assoc, intervalIntegral.integral_mul_const] using H
    rw [← hc, mul_comm, ← norm_mul, hJ, norm_neg]
  have iterate (j : ℕ) (hj : j ≤ N) : |ω| ^ j * ‖J 0‖ = ‖J j‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, ih (by omega), step j (by omega)]
  change |ω| ^ N * ‖J 0‖ ≤ C * |b - a|
  rw [iterate N le_rfl]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  change ‖W N x * E x‖ ≤ C
  rw [norm_mul, hE, mul_one]
  exact hC x hx
```
