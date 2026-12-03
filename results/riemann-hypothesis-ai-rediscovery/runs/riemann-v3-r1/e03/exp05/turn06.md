```lean
open Set MeasureTheory

theorem cayley_numeric_margin : 4 * Real.pi ^ 3 / 63 < 2 := by
  have h : Real.pi ^ 3 ≤ (3.15 : ℝ) ^ 3 :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3
  linarith

theorem cayley_theta_ge_one {t : ℝ} (ht : 0 < t) :
    1 ≤ HurwitzZeta.evenKernel 0 t := by
  have h := HurwitzZeta.hasSum_int_evenKernel 0 ht
  have h₀ := h.summable.le_tsum (0 : ℤ) (fun n _ => (Real.exp_pos _).le)
  rw [h.tsum_eq] at h₀
  simpa using h₀

theorem cayley_cos_theta_ge_one {t : ℝ} (ht : 0 < t) :
    1 ≤ HurwitzZeta.cosKernel 0 t := by
  have h := HurwitzZeta.hasSum_int_cosKernel 0 ht
  have h₀ := h.summable.le_tsum (0 : ℤ) (fun n _ => by simp <;> positivity)
  rw [h.tsum_eq] at h₀
  simpa using h₀

theorem cayley_theta_ge_rpow {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2 : ℝ)) ≤ HurwitzZeta.evenKernel 0 t := by
  have he := (HurwitzZeta.hurwitzEvenFEPair 0).h_feq t⁻¹ (inv_pos.mpr ht)
  change (HurwitzZeta.evenKernel 0 (1 / t⁻¹) : ℂ) =
    (1 * (((t⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) • (HurwitzZeta.cosKernel 0 t⁻¹ : ℂ) at he
  have he' := congrArg Complex.re he
  simp only [one_div inv, inv_inv, one_mul, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re] at he'
  have hpow : (t⁻¹) ^ (1 / 2 : ℝ) = t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  rw [he', hpow]
  exact le_mul_of_one_le_right (Real.rpow_nonneg ht.le _) (cayley_cos_theta_ge_one (inv_pos.mpr ht))

noncomputable def cayleyThetaKernel (t : ℝ) : ℝ :=
  (Ioi (1 : ℝ)).indicator (fun x => HurwitzZeta.evenKernel 0 x - 1) t +
    (Ioo (0 : ℝ) 1).indicator
      (fun x => HurwitzZeta.evenKernel 0 x - x ^ (-(1 / 2 : ℝ))) t

theorem cayleyThetaKernel_nonneg (t : ℝ) : 0 ≤ cayleyThetaKernel t := by
  unfold cayleyThetaKernel
  apply add_nonneg
  · apply Set.indicator_nonneg
    intro x hx
    exact sub_nonneg.mpr (cayley_theta_ge_one (lt_trans zero_lt_one hx))
  · apply Set.indicator_nonneg
    intro x hx
    exact sub_nonneg.mpr (cayley_theta_ge_rpow hx.1)

theorem cayleyThetaKernel_eq (t : ℝ) :
    (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t = (cayleyThetaKernel t : ℂ) := by
  by_cases h : 1 < t <;> by_cases h' : 0 < t ∧ t < 1 <;>
    simp [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, cayleyThetaKernel,
      Set.indicator, h, h', Function.comp_def]

noncomputable def cayleyMellinTerm (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (s / 2 - 1) * (cayleyThetaKernel t : ℂ)

theorem cayleyMellin_eq (s : ℂ) :
    completedRiemannZeta₀ s = (∫ t in Ioi (0 : ℝ), cayleyMellinTerm s t) / 2 := by
  unfold completedRiemannZeta₀ HurwitzZeta.completedHurwitzZetaEven₀ WeakFEPair.Λ₀ mellin
  simp only [cayleyThetaKernel_eq, smul_eq_mul, cayleyMellinTerm]

theorem cayleyMellinTerm_norm {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖cayleyMellinTerm s t‖ = t ^ (s.re / 2 - 1) * cayleyThetaKernel t := by
  rw [cayleyMellinTerm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cayleyThetaKernel_nonneg t)]
  congr 2
  simp [Complex.div_re]

theorem cayleyMellinTerm_real {t : ℝ} (ht : 0 < t) (u : ℝ) :
    cayleyMellinTerm (u : ℂ) t = (‖cayleyMellinTerm (u : ℂ) t‖ : ℂ) := by
  rw [cayleyMellinTerm_norm ht, Complex.ofReal_re]
  unfold cayleyMellinTerm
  push_cast [Complex.ofReal_cpow ht.le]
  rfl

theorem cayleyMellinTerm_interpolate {t : ℝ} (ht : 0 < t) (s : ℂ) {a b θ η : ℝ}
    (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hsum : θ + η = 1) (hu : s.re = θ * a + η * b) :
    ‖cayleyMellinTerm s t‖ ≤ θ * ‖cayleyMellinTerm (a : ℂ) t‖ +
      η * ‖cayleyMellinTerm (b : ℂ) t‖ := by
  simp only [cayleyMellinTerm_norm ht, Complex.ofReal_re]
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (cayleyThetaKernel_nonneg _)
  simp only [Real.rpow_def_of_pos ht]
  have hc := convexOn_exp.2 (Set.mem_univ (Real.log t * (a / 2 - 1)))
    (Set.mem_univ (Real.log t * (b / 2 - 1))) hθ hη hsum
  simp only [smul_eq_mul] at hc
  convert hc using 2 <;> rw [hu] <;> linear_combination Real.log t * hsum

#check integral_undef
#check integral_mono_of_nonneg
#check integral_mono_ae
#check ae_restrict_mem
#check Complex.ofRealCLM.integral_comp_comm
#check Integrable.mono'
#check HurwitzZeta.hasSum_int_cosKernel
```
