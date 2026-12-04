```lean
open MeasureTheory Set Filter
open scoped FourierTransform

noncomputable def hardyLogSignal (t : ℝ) : ℝ :=
  if t ≤ 0 then Real.exp (t / 2) else Real.exp (-t / 2) * Int.fract (Real.exp t)

noncomputable def hardyFrequency (v : ℝ) : ℂ :=
  1 / 2 + Complex.ofReal (2 * Real.pi * v) * Complex.I

noncomputable def hardyFrequencyIntegrand (s : ℂ) (x : ℝ) : ℂ :=
  if x ≤ 1 then (x : ℂ) ^ (-s)
  else Complex.ofReal (Int.fract x) * (x : ℂ) ^ (-(s + 1))

theorem hardy_exp_cpow (t : ℝ) (z : ℂ) :
    (Complex.ofReal (Real.exp t)) ^ z = Complex.exp ((t : ℂ) * z) := by
  have hn : Complex.ofReal (Real.exp t) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'
  rw [Complex.cpow_def_of_ne_zero hn]
  have hl : Complex.log (Complex.ofReal (Real.exp t)) = (t : ℂ) := by
    rw [Complex.ofReal_exp, Complex.log_exp]
    · simp [Real.pi_pos]
    · simp [Real.pi_pos.le]
  rw [hl]

theorem hardy_fourier_mellin (v : ℝ) :
    𝓕 (fun t : ℝ => Complex.ofReal (hardyLogSignal t)) v =
      ∫ x : ℝ in Ioi 0, hardyFrequencyIntegrand (hardyFrequency v) x := by
  rw [Real.fourier_real_eq, ← integral_comp_exp]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  rw [Circle.smul_def, Real.fourierChar_apply]
  simp only [smul_eq_mul, Complex.real_smul]
  by_cases ht : t ≤ 0
  · have hx : Real.exp t ≤ 1 := by simpa using Real.exp_le_exp.mpr ht
    simp only [hardyLogSignal, if_pos ht, hardyFrequencyIntegrand, if_pos hx,
      hardy_exp_cpow, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp only [hardyFrequency]
    push_cast
    ring
  · have hx : ¬ Real.exp t ≤ 1 := by simpa using ht
    simp only [hardyLogSignal, if_neg ht, hardyFrequencyIntegrand, if_neg hx,
      hardy_exp_cpow, Complex.ofReal_mul, Complex.ofReal_exp]
    have he :
        Complex.exp (Complex.ofReal (2 * Real.pi * -(t * v)) * Complex.I) *
          Complex.exp (Complex.ofReal (-t / 2)) =
        Complex.exp (t : ℂ) * Complex.exp ((t : ℂ) * -(hardyFrequency v + 1)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      dsimp only [hardyFrequency]
      push_cast
      ring
    linear_combination Complex.ofReal (Int.fract (Real.exp t)) * he

#check integral_cpow
#check integral_cpow_of_ne
#check intervalIntegral.integral_of_le
#check MeasureTheory.Lp.fourierTransformₗᵢ
#check FourierTransform.fourierₗᵢ
#check FourierTransform.norm_fourier
#check Real.fourierIntegral_convergent_iff

abbrev HardyL2 := Lp ℂ 2 (volume : Measure ℝ)

set_option maxHeartbeats 600000 in
example (f : HardyL2) : ‖(𝓕 f : HardyL2)‖ = ‖f‖ := by
  first | solve | simp | exact?

set_option maxHeartbeats 1000000 in
example (f : HardyL2) (hf : Integrable (f : ℝ → ℂ)) :
    ((𝓕 f : HardyL2) : ℝ → ℂ) =ᵐ[volume] (𝓕 (f : ℝ → ℂ) : ℝ → ℂ) := by
  first | solve | simp [hf] | exact? | symm; exact?
```
