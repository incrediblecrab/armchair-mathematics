```lean
open MeasureTheory in
/-- At `L = Real.log 2`, the integral is the Mellin multiplier of the moving
Cauchy row `1 / (1 + y^2)` on `[1, 2]`, written in logarithmic coordinates.
The lower bound is independent of the height `s.im`. -/
theorem moving_cauchy_row_mellin_gap {s : ℂ} (hs : s.re < 1)
    {L : ℝ} (hL : 0 < L) :
    let w := fun t : ℝ => (2 * Real.cosh t)⁻¹
    0 < w L * (1 - Real.exp ((s.re - 1) * L)) ∧
      w L * (1 - Real.exp ((s.re - 1) * L)) ≤
        ((1 - s) * (∫ t in (0 : ℝ)..L,
          (w t : ℂ) * Complex.exp ((s - 1) * (t : ℂ)))).re := by
  let w := fun t : ℝ => (2 * Real.cosh t)⁻¹
  let d := fun t : ℝ => (2 * Real.sinh t) / (2 * Real.cosh t)^2
  let p := fun t : ℝ => Complex.exp ((s - 1) * (t : ℂ))
  let f := fun t : ℝ => (w t : ℂ) * p t
  let e := fun t : ℝ => (d t : ℂ) * p t
  let W : ℂ := ∫ t in (0 : ℝ)..L, f t
  let E : ℂ := ∫ t in (0 : ℝ)..L, e t
  change 0 < w L * (1 - Real.exp ((s.re - 1) * L)) ∧
    w L * (1 - Real.exp ((s.re - 1) * L)) ≤ ((1 - s) * W).re
  have hden (t : ℝ) : 0 < 2 * Real.cosh t :=
    mul_pos (by norm_num) (Real.cosh_pos t)
  have hwpos (t : ℝ) : 0 < w t := inv_pos.mpr (hden t)
  have hdpos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ d t := by
    have hh : 0 ≤ Real.sinh t := by
      first
      | exact Real.sinh_nonneg_iff.mpr ht
      | exact Real.sinh_nonneg ht
      | rw [Real.sinh_eq]
        exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
    exact div_nonneg (mul_nonneg (by norm_num) hh) (sq_nonneg _)
  have hw (t : ℝ) : HasDerivAt w (-d t) t := by
    have h := ((Real.hasDerivAt_cosh t).const_mul (2 : ℝ)).inv (hden t).ne'
    convert h using 1 <;> dsimp [w, d] <;>
      field_simp [(Real.cosh_pos t).ne'] <;> ring
  have hp (t : ℝ) : HasDerivAt p (p t * (s - 1)) t := by
    have h := (Complex.hasDerivAt_exp ((s - 1) * (t : ℂ))).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_mul (s - 1))
    simpa [p, Function.comp_def] using h.comp_ofReal
  have hf (t : ℝ) : HasDerivAt f ((s - 1) * f t - e t) t := by
    have h : HasDerivAt (fun x : ℝ => (w x : ℂ)) ((-d t : ℝ) : ℂ) t := by
      first
      | exact (hw t).ofReal_comp
      | exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hw t)
    convert h.mul (hp t) using 1 <;> simp [f, e] <;> ring
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hdc : Continuous d :=
    (continuous_const.mul Real.continuous_sinh).div
      ((continuous_const.mul Real.continuous_cosh).pow 2) (fun t => pow_ne_zero _ (hden t).ne')
  have hfc : Continuous f := (Complex.continuous_ofReal.comp hwc).mul hpc
  have hec : Continuous e := (Complex.continuous_ofReal.comp hdc).mul hpc
  have hmass : (∫ t in (0 : ℝ)..L, d t) = w 0 - w L := by
    have h : (∫ t in (0 : ℝ)..L, -d t) = w L - w 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hw t)
        (hdc.neg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hpn (t : ℝ) : ‖p t‖ = Real.exp ((s.re - 1) * t) := by
    simp [p, Complex.norm_exp, Complex.mul_re, Complex.sub_re]
  have herr : ‖E‖ ≤ w 0 - w L := by
    rw [← hmass]
    calc
      ‖E‖ ≤ ∫ t in (0 : ℝ)..L, ‖e t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hL.le
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hL.le
          (hec.norm.intervalIntegrable _ _) (hdc.intervalIntegrable _ _)
        intro t ht
        have hsmall : Real.exp ((s.re - 1) * t) ≤ 1 := by
          simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) ht.1)
        simpa only [e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hdpos t ht.1), hpn] using
          mul_le_of_le_one_right (hdpos t ht.1) hsmall
  have hi : (∫ t in (0 : ℝ)..L, (s - 1) * f t - e t) = f L - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      (((continuous_const.mul hfc).sub hec).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((continuous_const.mul hfc).intervalIntegrable _ _)
    (hec.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hi
  change (s - 1) * W - E = f L - f 0 at hi
  have hid : (1 - s) * W = f 0 - f L - E := by linear_combination -hi
  have h0 : (f 0).re = w 0 := by simp [f, p]
  have htop : (f L).re ≤ w L * Real.exp ((s.re - 1) * L) := by
    simpa only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hwpos L), hpn] using Complex.re_le_norm (f L)
  constructor
  · apply mul_pos (hwpos L) (sub_pos.mpr ?_)
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr
      (mul_neg_of_neg_of_pos (sub_neg.mpr hs) hL)
  · rw [hid, Complex.sub_re, Complex.sub_re, h0]
    linarith only [htop, (Complex.re_le_norm E).trans herr]
```
