```lean
open Set MeasureTheory

noncomputable def cayleyFilledXi (s : ℂ) : ℂ :=
  1 + s * (s - 1) * completedRiemannZeta₀ s

theorem cayleyFilledXi_endpoints :
    cayleyFilledXi 0 = 1 ∧ cayleyFilledXi 1 = 1 := by simp [cayleyFilledXi]

theorem cayleyFilledXi_entire : Differentiable ℂ cayleyFilledXi := by
  have hd : Differentiable ℂ completedRiemannZeta₀ := differentiable_completedZeta₀
  unfold cayleyFilledXi
  fun_prop

theorem cayleyFilledXi_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    cayleyFilledXi s = s * (s - 1) * completedRiemannZeta s := by
  rw [cayleyFilledXi, completedRiemannZeta_eq]
  field_simp [h0, sub_ne_zero.mpr h1.symm] <;> ring

theorem cayleyFilledXi_symmetric (s : ℂ) : cayleyFilledXi (1 - s) = cayleyFilledXi s := by
  simp only [cayleyFilledXi, completedRiemannZeta₀_one_sub]
  ring

set_option maxRecDepth 8192 in
theorem cayley_bernoulli_six : bernoulli 6 = 1 / 42 := by decide +kernel

theorem cayleyFilledXi_six : cayleyFilledXi 6 = 4 * (Real.pi : ℂ) ^ 3 / 63 := by
  have hZ := riemannZeta_two_mul_nat (k := 3) (by decide)
  norm_num [cayley_bernoulli_six, Nat.factorial] at hZ
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG : Complex.Gammaℝ 6 = ((Real.pi : ℂ) ^ 3)⁻¹ * 2 := by
    rw [Complex.Gammaℝ_def, show -(6 : ℂ) / 2 = ((-3 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast, show (6 : ℂ) / 2 = 3 by norm_num]
    simp
  rw [cayleyFilledXi_eq (by norm_num) (by norm_num)]
  rw [riemannZeta_def_of_ne_zero (by norm_num : (6 : ℂ) ≠ 0), hG] at hZ
  field_simp [hp] at hZ ⊢
  linear_combination hZ / 16

theorem cayley_six_bounds :
    0 < (completedRiemannZeta₀ 6).re ∧ 30 * (completedRiemannZeta₀ 6).re < 1 := by
  have hcast : 4 * (Real.pi : ℂ) ^ 3 / 63 = ((4 * Real.pi ^ 3 / 63 : ℝ) : ℂ) := by
    push_cast
    rfl
  have h := cayleyFilledXi_six
  rw [hcast, cayleyFilledXi, show (6 : ℂ) * (6 - 1) = 30 by norm_num] at h
  have he := congrArg Complex.re h
  simp [Complex.mul_re] at he
  have hu := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3
  have hl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) Real.pi_gt_three.le 3
  constructor <;> linarith

theorem cayleyFilledXi_eq_zero_iff {s : ℂ} (hl : 1 / 2 < s.re) (h1 : s ≠ 1) :
    cayleyFilledXi s = 0 ↔ riemannZeta s = 0 := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hl
  have hG : s.Gammaℝ ≠ 0 := by
    intro he
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
    subst s
    norm_num [Complex.mul_re] at hl <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [cayleyFilledXi_eq h0 h1, riemannZeta_def_of_ne_zero h0]
  simp [h0, sub_ne_zero.mpr h1, hG]

theorem cayley_theta_ge_one {t : ℝ} (ht : 0 < t) :
    1 ≤ HurwitzZeta.evenKernel 0 t := by
  have h := HurwitzZeta.hasSum_int_evenKernel 0 ht
  have h₀ := h.summable.le_tsum (0 : ℤ) (fun n _ => (Real.exp_pos _).le)
  rw [h.tsum_eq] at h₀
  simpa using h₀

theorem cayley_cos_theta_ge_one {t : ℝ} (ht : 0 < t) :
    1 ≤ HurwitzZeta.cosKernel 0 t := by
  have h : HasSum (fun n : ℤ => Real.exp (-Real.pi * (n : ℝ)^2 * t))
      (HurwitzZeta.cosKernel 0 t) := by
    have hz := HurwitzZeta.hasSum_int_cosKernel 0 ht
    first
    | simpa using Complex.reCLM.hasSum hz
    | simpa using hz.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
    | have h' : HasSum (fun n : ℤ => ((Real.exp (-Real.pi * (n : ℝ)^2 * t) : ℝ) : ℂ))
          ((HurwitzZeta.cosKernel 0 t : ℝ) : ℂ) := by simpa using hz
      exact Complex.hasSum_ofReal.mp h'
  have h₀ := h.summable.le_tsum (0 : ℤ) (fun n _ => (Real.exp_pos _).le)
  rw [h.tsum_eq] at h₀
  simpa using h₀

theorem cayley_theta_ge_rpow {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2 : ℝ)) ≤ HurwitzZeta.evenKernel 0 t := by
  have he := (HurwitzZeta.hurwitzEvenFEPair 0).h_feq t⁻¹ (inv_pos.mpr ht)
  change (HurwitzZeta.evenKernel 0 (1 / t⁻¹) : ℂ) =
    (1 * (((t⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) • (HurwitzZeta.cosKernel 0 t⁻¹ : ℂ) at he
  have he' := congrArg Complex.re he
  simp only [one_div, inv_inv, one_mul, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re] at he'
  have hpow : (t⁻¹) ^ (1 / 2 : ℝ) = t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  rw [he']
  convert le_mul_of_one_le_right (Real.rpow_nonneg ht.le (-(1 / 2 : ℝ)))
    (cayley_cos_theta_ge_one (inv_pos.mpr ht)) using 1 <;> simp_all [one_div]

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
  simp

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

theorem cayley_real_integrals (a : ℝ) (hne : completedRiemannZeta₀ (a : ℂ) ≠ 0) :
    IntegrableOn (cayleyMellinTerm (a : ℂ)) (Ioi (0 : ℝ)) ∧
    (∫ t in Ioi (0 : ℝ), ‖cayleyMellinTerm (a : ℂ) t‖) =
      2 * (completedRiemannZeta₀ (a : ℂ)).re := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have he := cayleyMellin_eq (a : ℂ)
  change completedRiemannZeta₀ (a : ℂ) = (∫ t, cayleyMellinTerm (a : ℂ) t ∂μ) / 2 at he
  have hi : Integrable (cayleyMellinTerm (a : ℂ)) μ := by
    by_contra hn
    rw [integral_undef hn, zero_div] at he
    exact hne he
  have hae : ∀ᵐ t ∂μ, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hreal : (∫ t, cayleyMellinTerm (a : ℂ) t ∂μ) =
      ((∫ t, ‖cayleyMellinTerm (a : ℂ) t‖ ∂μ : ℝ) : ℂ) := calc
    _ = ∫ t, Complex.ofRealCLM ‖cayleyMellinTerm (a : ℂ) t‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hae] with t ht
      exact cayleyMellinTerm_real ht a
    _ = _ := Complex.ofRealCLM.integral_comp_comm hi.norm
  rw [hreal] at he
  have he' := (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mp he
  refine ⟨hi, ?_⟩
  simpa [Complex.mul_re, mul_comm, μ] using (congrArg Complex.re he').symm

theorem cayley_completed_bound (s : ℂ) (hl : -5 ≤ s.re) (hu : s.re ≤ 6) :
    ‖completedRiemannZeta₀ s‖ ≤ (completedRiemannZeta₀ 6).re := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hne : completedRiemannZeta₀ 6 ≠ 0 := by
    intro hz
    have h := cayley_six_bounds.1
    simpa [hz] using h
  have he : completedRiemannZeta₀ ((-5 : ℝ) : ℂ) = completedRiemannZeta₀ ((6 : ℝ) : ℂ) := by
    convert completedRiemannZeta₀_one_sub (6 : ℂ) using 1 <;> norm_num
  obtain ⟨ha, ha'⟩ := cayley_real_integrals (-5) (by rw [he]; simpa using hne)
  obtain ⟨hb, hb'⟩ := cayley_real_integrals 6 (by simpa using hne)
  let θ := (6 - s.re) / 11
  let η := (s.re + 5) / 11
  have ht : 0 ≤ θ := by dsimp [θ]; linarith
  have hv : 0 ≤ η := by dsimp [η]; linarith
  have hsum : θ + η = 1 := by dsimp [θ, η]; ring
  have hre : s.re = θ * (-5) + η * 6 := by dsimp [θ, η]; ring
  have hAi : Integrable (fun t => θ * ‖cayleyMellinTerm ((-5 : ℝ) : ℂ) t‖) μ :=
    ha.norm.const_mul θ
  have hBi : Integrable (fun t => η * ‖cayleyMellinTerm ((6 : ℝ) : ℂ) t‖) μ :=
    hb.norm.const_mul η
  have hae : ∀ᵐ t ∂μ, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hmajor : (∫ t, ‖cayleyMellinTerm s t‖ ∂μ) ≤
      ∫ t, θ * ‖cayleyMellinTerm ((-5 : ℝ) : ℂ) t‖ +
        η * ‖cayleyMellinTerm ((6 : ℝ) : ℂ) t‖ ∂μ := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      (hAi.add hBi)
    filter_upwards [hae] with t hpos
    exact cayleyMellinTerm_interpolate hpos s ht hv hsum hre
  rw [integral_add hAi hBi, integral_const_mul, integral_const_mul] at hmajor
  change (∫ t, ‖cayleyMellinTerm ((-5 : ℝ) : ℂ) t‖ ∂μ) = _ at ha'
  change (∫ t, ‖cayleyMellinTerm ((6 : ℝ) : ℂ) t‖ ∂μ) = _ at hb'
  rw [ha', hb', he, ← add_mul, hsum, one_mul] at hmajor
  have hh := (norm_integral_le_integral_norm (μ := μ) (cayleyMellinTerm s)).trans hmajor
  rw [cayleyMellin_eq s, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  simpa [μ, mul_comm] using hh

theorem cayley_first_disk {w : ℂ} (hw : ‖w‖ ≤ 5 / 6) :
    cayleyFilledXi (1 - w)⁻¹ ≠ 0 := by
  let s := (1 - w)⁻¹
  have hd : 1 - ‖w‖ ≤ ‖1 - w‖ := by simpa using norm_sub_norm_le (1 : ℂ) w
  have hdpos : 0 < ‖1 - w‖ := by linarith
  have hs : ‖s‖ ≤ 6 := by
    rw [show ‖s‖ = 1 / ‖1 - w‖ by simp [s, one_div]]
    apply (div_le_iff₀ hdpos).mpr
    linarith
  have hdiff : s - 1 = w * s := by
    dsimp [s]
    field_simp [norm_pos_iff.mp hdpos] <;> ring
  have hdiffnorm : ‖s - 1‖ ≤ 5 := calc
    _ = ‖w‖ * ‖s‖ := by rw [hdiff, norm_mul]
    _ ≤ (5 / 6 : ℝ) * 6 := mul_le_mul hw hs (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num
  have hlo := (abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hdiffnorm)).1
  simp only [Complex.sub_re, Complex.one_re] at hlo
  have hcmp := cayley_completed_bound s (by linarith)
    ((le_abs_self _).trans ((Complex.abs_re_le_norm s).trans hs))
  have hprod : ‖s * (s - 1) * completedRiemannZeta₀ s‖ < 1 := calc
    _ = (‖s‖ * ‖s - 1‖) * ‖completedRiemannZeta₀ s‖ := by simp only [norm_mul]
    _ ≤ (6 * 5 : ℝ) * (completedRiemannZeta₀ 6).re := by
      exact mul_le_mul (mul_le_mul hs hdiffnorm (norm_nonneg _) (by norm_num))
        hcmp (norm_nonneg _) (by norm_num)
    _ < 1 := by linarith [cayley_six_bounds.2]
  change 1 + s * (s - 1) * completedRiemannZeta₀ s ≠ 0
  intro he
  have he' : s * (s - 1) * completedRiemannZeta₀ s = -1 := by linear_combination he
  simpa [he'] using hprod

theorem cayley_zeta_first_disk {s : ℂ} (hl : 1 / 2 < s.re) (h1 : s ≠ 1)
    (hw : ‖1 - s⁻¹‖ ≤ 5 / 6) : riemannZeta s ≠ 0 := by
  have h := cayley_first_disk hw
  simp only [sub_sub_cancel, inv_inv] at h
  exact fun hz => h ((cayleyFilledXi_eq_zero_iff hl h1).mpr hz)
```
