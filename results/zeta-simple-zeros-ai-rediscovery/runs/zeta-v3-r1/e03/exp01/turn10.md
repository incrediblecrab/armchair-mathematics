```lean
noncomputable def homotopyXi (s : ℂ) : ℂ :=
  1 + s * (s - 1) * completedRiemannZeta₀ s

theorem homotopyXi_analytic (s : ℂ) : AnalyticAt ℂ homotopyXi s := by
  unfold homotopyXi
  exact analyticAt_const.add
    ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul
      (differentiable_completedZeta₀.analyticAt s))

theorem homotopyXi_eq {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    homotopyXi s = s * (s - 1) * completedRiemannZeta s := by
  rw [homotopyXi, completedRiemannZeta_eq]
  have h : 1 - s ≠ 0 := sub_ne_zero.mpr h₁.symm
  field_simp
  ring

theorem homotopyXi_one_sub (s : ℂ) : homotopyXi (1 - s) = homotopyXi s := by
  simp only [homotopyXi, completedRiemannZeta₀_one_sub]
  ring

theorem homotopyXi_conj (s : ℂ) :
    homotopyXi ((starRingEnd ℂ) s) = (starRingEnd ℂ) (homotopyXi s) := by
  by_cases h₀ : s = 0
  · simp [h₀, homotopyXi]
  by_cases h₁ : s = 1
  · simp [h₁, homotopyXi]
  have hc₀ : (starRingEnd ℂ) s ≠ 0 := by simpa using h₀
  have hc₁ : (starRingEnd ℂ) s ≠ 1 := by
    intro h
    apply h₁
    simpa using congrArg (starRingEnd ℂ) h
  rw [homotopyXi_eq hc₀ hc₁, homotopyXi_eq h₀ h₁, completedRiemannZeta_conj]
  simp

#find ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ Complex.Gammaℝ s
#check Complex.differentiableAt_Gammaℝ_of_re_pos
#check analyticAt_riemannZeta
#check DifferentiableOn.analyticAt
#check DifferentiableOn.analyticOnNhd
#check Complex.exists_log
#check Complex.IsOpen.exists_log
#check IsOpen.exists_log
#check Complex.integral_sub_inv_of_mem_rect
#check MeromorphicAt.order
#check logDeriv
#check logDeriv_mul
#check logDeriv_pow
```
