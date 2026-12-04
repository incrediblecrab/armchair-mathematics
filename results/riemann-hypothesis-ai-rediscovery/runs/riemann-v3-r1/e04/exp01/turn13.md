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

noncomputable def hardyFractMellin (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 1, Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1))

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
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, Complex.real_smul]
  simp only [smul_eq_mul]
  by_cases ht : t ≤ 0
  · have hx : Real.exp t ≤ 1 := by simpa using Real.exp_le_exp.mpr ht
    simp only [hardyLogSignal, if_pos ht, hardyFrequencyIntegrand, if_pos hx, hardy_exp_cpow]
    simp only [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp only [hardyFrequency]
    push_cast
    ring
  · have hx : ¬ Real.exp t ≤ 1 := by simpa using ht
    simp only [hardyLogSignal, if_neg ht, hardyFrequencyIntegrand, if_neg hx, hardy_exp_cpow]
    rw [Complex.ofReal_mul (Real.exp (-t / 2)) (Int.fract (Real.exp t))]
    simp only [Complex.ofReal_exp]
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

theorem hardy_frequency_integral {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1) :
    (∫ x : ℝ in Ioi 0, hardyFrequencyIntegrand s x) =
      (1 - s)⁻¹ + hardyFractMellin s := by
  have hpow : -1 < (-s).re := by simp only [Complex.neg_re]; linarith
  have hs : s ≠ 1 := by rintro rfl; norm_num at hu
  have hval : (∫ x : ℝ in Ioc 0 1, (x : ℂ) ^ (-s)) = (1 - s)⁻¹ := by
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      integral_cpow (Or.inl hpow)]
    simp [show -s + 1 = 1 - s by ring, sub_ne_zero.mpr hs.symm]
  have hiL : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Ioc 0 1) := by
    by_contra hi
    exact inv_ne_zero (sub_ne_zero.mpr hs.symm) (hval.symm.trans (integral_undef hi))
  have ha : (-(s + 1)).re < -1 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith
  have hi := integrableOn_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)
  have hm : Measurable (fun t : ℝ => Complex.ofReal (Int.fract t)) :=
    Complex.continuous_ofReal.measurable.comp
      (show Measurable (fun t : ℝ => Int.fract t) by fun_prop)
  have hiR : IntegrableOn
      (fun x : ℝ => Complex.ofReal (Int.fract x) * (x : ℂ) ^ (-(s + 1))) (Ioi 1) := by
    apply hi.norm.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    change ‖Complex.ofReal (Int.fract x) * (x : ℂ) ^ (-(s + 1))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one x).le
  have hL : EqOn (hardyFrequencyIntegrand s) (fun x : ℝ => (x : ℂ) ^ (-s)) (Ioc 0 1) :=
    fun x hx => if_pos hx.2
  have hR : EqOn (hardyFrequencyIntegrand s)
      (fun x : ℝ => Complex.ofReal (Int.fract x) * (x : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    fun x hx => if_neg (not_le_of_gt hx)
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x 1 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (⟨h, _⟩ | h)
      · exact h
      · linarith
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr (fun x hx hy => (not_lt_of_ge hx.2) hy)
  rw [hunion, setIntegral_union hd measurableSet_Ioi
    ((integrableOn_congr_fun hL measurableSet_Ioc).mpr hiL)
    ((integrableOn_congr_fun hR measurableSet_Ioi).mpr hiR),
    setIntegral_congr_fun measurableSet_Ioc hL, setIntegral_congr_fun measurableSet_Ioi hR,
    hval, hardyFractMellin]

theorem hardy_fourier_zeta_of_strip_identity (v : ℝ)
    (hstrip : let s := hardyFrequency v
      (1 - s⁻¹) * riemannZeta s = 1 - (s - 1) * hardyFractMellin s) :
    𝓕 (fun t : ℝ => Complex.ofReal (hardyLogSignal t)) v =
      -(riemannZeta (hardyFrequency v) / hardyFrequency v) := by
  let s := hardyFrequency v
  have hre : s.re = 1 / 2 := by norm_num [s, hardyFrequency, Complex.add_re, Complex.mul_re]
  have h0 : s ≠ 0 := by intro h; rw [h] at hre; norm_num at hre
  have h1 : s ≠ 1 := by intro h; rw [h] at hre; norm_num at hre
  change (1 - s⁻¹) * riemannZeta s = 1 - (s - 1) * hardyFractMellin s at hstrip
  rw [hardy_fourier_mellin]
  change (∫ x : ℝ in Ioi 0, hardyFrequencyIntegrand s x) = -(riemannZeta s / s)
  rw [hardy_frequency_integral (by linarith [hre]) (by linarith [hre])]
  field_simp [h0, sub_ne_zero.mpr h1.symm] at hstrip ⊢
  linear_combination -hstrip

noncomputable section
abbrev HardyL2 := Lp ℂ 2 (volume : Measure ℝ)

theorem hardy_L2_energy (f : HardyL2) :
    (∫ v : ℝ, ‖(𝓕 f : HardyL2) v‖ ^ 2) = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have h (g : HardyL2) : (∫ t : ℝ, ‖g t‖ ^ 2) = ‖g‖ ^ 2 := by
    have H := L2.inner_def (𝕜 := ℂ) g g
    simp only [inner_self_eq_norm_sq_to_K] at H
    simpa using congrArg Complex.re H.symm
  rw [h, h]
  simp

#check MeasureTheory.integrable_comp_exp
#check Real.fourier_congr_ae
#check MeasureTheory.Lp.fourierTransformₗᵢ_apply
#check MeasureTheory.Lp.fourierTransformₗᵢ_apply_of_integrable
#check MeasureTheory.Lp.fourier_eq_of_integrable
#check MeasureTheory.Lp.fourier_eq_fourierIntegral
#check MeasureTheory.Lp.fourier_coe_eq
#check MeasureTheory.Lp.fourier_coe_eq_of_integrable
end
```
