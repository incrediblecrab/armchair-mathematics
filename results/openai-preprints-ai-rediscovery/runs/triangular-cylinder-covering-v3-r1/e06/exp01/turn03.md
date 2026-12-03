```lean
theorem twoBand_kernel_majorant {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/8) :
    1/(1+5*s) + 1/(1-s) ≤ 2-4*s+27*s^2 := by
  have ha : 0 < 1+5*s := by linarith
  have hb : 0 < 1-s := by linarith
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_iff₀ (mul_pos ha hb)]
  have hc : 0 ≤ 1+s*(128-135*s) := by
    have := mul_nonneg hs (show 0 ≤ 128-135*s by linarith)
    linarith
  nlinarith only [mul_nonneg (sq_nonneg s) hc]

theorem twoBand_fast_window_budget {p q : ℝ} (hp : 4 ≤ p)
    (hq : q^2 + 11/4 ≤ p) (g : ℝ → ℝ)
    (hi : IntervalIntegrable g volume 0 (1/(2*p)))
    (hg : ∀ s ∈ Icc 0 (1/(2*p)), g s ≤ 1/(1+5*s) + 1/(1-s)) :
    (∫ s in 0..(1/(2*p)), g s) ≤ 1/Real.sqrt (p^2+q^2+1/2) := by
  have hp0 : 0 < p := by linarith
  let r : ℝ := 1/(2*p)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r ≤ 1/8 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0 < 2*p)).2
    linarith
  let f := fun s : ℝ => 2-4*s^1+27*s^2
  have hfi : IntervalIntegrable f volume 0 r := by
    apply Continuous.intervalIntegrable
    dsimp [f]
    fun_prop
  have hmono : (∫ s in 0..r, g s) ≤ ∫ s in 0..r, f s := by
    apply intervalIntegral.integral_mono_on hr hi hfi
    intro s hs
    simpa [f] using (hg s hs).trans (twoBand_kernel_majorant hs.1 (hs.2.trans hr'))
  have hval : (∫ s in 0..r, f s) = (8*p^2-4*p+9)/(8*p^3) := by
    dsimp only [f]
    simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
      [intervalIntegral.integral_add, intervalIntegral.integral_sub,
       intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
       smul_eq_mul, integral_pow]
    dsimp [r]
    field_simp
    <;> ring
  let R := Real.sqrt (p^2+q^2+1/2)
  have hR : 0 < R := by dsimp [R]; positivity
  have he : R^2 = p^2+q^2+1/2 := Real.sq_sqrt (by positivity)
  have hcoef : 8*p^2-4*p+9 ≤ 8*p^2-4*(q^2+1/2) := by linarith only [hq]
  calc
    _ ≤ _ := hmono
    _ = _ := hval
    _ ≤ (8*p^2-4*(q^2+1/2))/(8*p^3) :=
      div_le_div_of_nonneg_right hcoef (by positivity)
    _ ≤ 1/R := by
      apply (div_le_div_iff₀ (by positivity : 0 < 8*p^3) hR).2
      have hh := mul_nonneg (sq_nonneg (R-p)) (show 0 ≤ R+2*p by linarith)
      nlinarith only [hh, congrArg (fun x : ℝ => x*R) he]
```
