```lean
open MeasureTheory Set Filter
open scoped FourierTransform

noncomputable def hardyLogSignal (t : ℝ) : ℝ :=
  if t ≤ 0 then Real.exp (t / 2) else Real.exp (-t / 2) * Int.fract (Real.exp t)

theorem hardy_log_energy
    (hi : IntegrableOn (fun x : ℝ => Int.fract x ^ 2 / x ^ 2) (Ioi 1)) :
    (∫ t : ℝ, hardyLogSignal t ^ 2) =
      1 + ∫ x : ℝ in Ioi 1, Int.fract x ^ 2 / x ^ 2 := by
  let g (x : ℝ) := if x ≤ 1 then (1 : ℝ) else Int.fract x ^ 2 / x ^ 2
  have hexp (t : ℝ) : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have he (t : ℝ) : hardyLogSignal t ^ 2 = Real.exp t • g (Real.exp t) := by
    by_cases ht : t ≤ 0
    · have h : Real.exp t ≤ 1 := by simpa using Real.exp_le_exp.mpr ht
      simp [hardyLogSignal, g, ht, h, hexp]
    · have h : ¬ Real.exp t ≤ 1 := by simpa using ht
      simp only [hardyLogSignal, if_neg ht, g, if_neg h, smul_eq_mul, mul_pow, hexp,
        Real.exp_neg]
      field_simp [Real.exp_ne_zero] <;> ring
  have hL : EqOn g (fun _ => (1 : ℝ)) (Ioc 0 1) :=
    fun x hx => if_pos hx.2
  have hR : EqOn g (fun x : ℝ => Int.fract x ^ 2 / x ^ 2) (Ioi 1) :=
    fun x hx => if_neg (not_le_of_gt hx)
  have hdis : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr (fun x hx hy => (not_lt_of_ge hx.2) hy)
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
  have hiL : IntegrableOn g (Ioc 0 1) := by
    apply (integrableOn_congr_fun hL measurableSet_Ioc).mpr
    simp
  have hiR : IntegrableOn g (Ioi 1) := (integrableOn_congr_fun hR measurableSet_Ioi).mpr hi
  calc
    _ = ∫ t : ℝ, Real.exp t • g (Real.exp t) := integral_congr_ae (Eventually.of_forall he)
    _ = ∫ x : ℝ in Ioi 0, g x := integral_comp_exp g
    _ = (∫ x : ℝ in Ioc 0 1, g x) + ∫ x : ℝ in Ioi 1, g x := by
      rw [hunion]
      first
      | exact setIntegral_union hdis measurableSet_Ioi hiL hiR
      | exact integral_union hdis measurableSet_Ioi hiL hiR
    _ = _ := by
      rw [setIntegral_congr_fun measurableSet_Ioc hL, setIntegral_congr_fun measurableSet_Ioi hR]
      simp

#synth FourierTransform (Lp ℂ 2 (volume : Measure ℝ)) (Lp ℂ 2 (volume : Measure ℝ))
#find ∀ f : Lp ℂ 2 (volume : Measure ℝ), ‖𝓕 f‖ = ‖f‖
#find ∀ f : Lp ℂ 2 (volume : Measure ℝ), Integrable (⇑f) →
  ⇑(𝓕 f) =ᵐ[volume] 𝓕 (⇑f)
#check MeasureTheory.L2.inner_def
#check MeasureTheory.Lp.norm_toLp
#check MeasureTheory.MemLp.integrable_sq
#check MeasureTheory.memLp_two_iff_integrable_sq_norm
#check Real.fourierChar_apply
#check Real.fourierChar_apply'
#check Circle.smul_def
#check Real.fourier_eq_mellin
```
