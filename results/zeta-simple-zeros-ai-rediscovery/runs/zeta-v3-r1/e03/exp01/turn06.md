```lean
theorem homotopy_order_at_zero {f : ℂ → ℂ} {z u : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f z) (hu : u ≠ 0)
    (hm : analyticOrderAt f z = ↑(m + 1)) :
    analyticOrderAt (fun w => f w + u * deriv f w) z = ↑m := by
  have hud : AnalyticAt ℂ (fun w => u * deriv f w) z :=
    analyticAt_const.mul hf.deriv
  have hG : AnalyticAt ℂ (fun w => f w + u * deriv f w) z := hf.add hud
  obtain ⟨hlow, htop⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp hm
  have hjet (k : ℕ) :
      iteratedDeriv k (fun w => f w + u * deriv f w) z =
        iteratedDeriv k f z + u * iteratedDeriv (k + 1) f z := by
    rw [iteratedDeriv_fun_add hf.contDiffAt hud.contDiffAt,
      iteratedDeriv_const_mul u hf.deriv.contDiffAt, iteratedDeriv_succ']
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hG).mpr
  constructor
  · intro k hk
    rw [hjet, hlow k (by omega), hlow (k + 1) (by omega), mul_zero, add_zero]
  · rw [hjet, hlow m (by omega), zero_add]
    exact mul_ne_zero hu htop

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
  have hc₁ : (starRingEnd ℂ) s ≠ 1 := by simpa using h₁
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
```
