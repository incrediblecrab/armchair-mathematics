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

theorem homotopyXi_line_im {s : ℂ} (hs : s.re = 1 / 2) : (homotopyXi s).im = 0 := by
  have href : 1 - s = (starRingEnd ℂ) s := by
    apply Complex.ext <;> simp <;> linarith
  have h : homotopyXi s = (starRingEnd ℂ) (homotopyXi s) := by
    rw [← homotopyXi_conj, ← href, homotopyXi_one_sub]
  have hi := congrArg Complex.im h
  simp at hi
  linarith

#find HasDerivAt (fun z : ℂ => (starRingEnd ℂ) (_ ((starRingEnd ℂ) z))) _ _
#find deriv (fun z : ℂ => (starRingEnd ℂ) (_ ((starRingEnd ℂ) z))) _ = _
#check Complex.Gammaℝ_ne_zero_of_re_pos
#check Complex.differentiableAt_Gammaℝ
#check analyticOrderAt_mul
#check AnalyticAt.analyticOrderAt_eq_zero
```


