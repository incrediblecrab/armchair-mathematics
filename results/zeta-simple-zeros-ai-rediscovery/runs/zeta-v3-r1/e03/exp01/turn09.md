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

theorem homotopy_line_components {f : ℂ → ℂ}
    (ha : Differentiable ℂ f)
    (hconj : ∀ w, f ((starRingEnd ℂ) w) = (starRingEnd ℂ) (f w))
    (hsym : ∀ w, f (1 - w) = f w) {s : ℂ} (hs : s.re = 1 / 2) :
    (f s).im = 0 ∧ (deriv f s).re = 0 := by
  have href : 1 - s = (starRingEnd ℂ) s := by
    apply Complex.ext
    · simp; linarith
    · simp
  have hreal : (starRingEnd ℂ) (f s) = f s := by
    rw [← hconj, ← href, hsym]
  have hc : deriv f ((starRingEnd ℂ) s) = (starRingEnd ℂ) (deriv f s) := by
    simpa [Function.comp_def, hconj] using (ha s).hasDerivAt.conj_conj.deriv
  have hinner : HasDerivAt (fun w : ℂ => 1 - w) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
  have hd : deriv f s = -deriv f (1 - s) := by
    simpa [Function.comp_def, hsym] using
      (((ha (1 - s)).hasDerivAt.comp s hinner).deriv)
  rw [href, hc] at hd
  have hi := congrArg Complex.im hreal
  have hr := congrArg Complex.re hd
  simp at hi hr
  constructor <;> linarith

theorem homotopy_line_zero_iff {f : ℂ → ℂ} {s : ℂ} {u : ℝ} (hu : 0 < u)
    (hv : (f s).im = 0) (hd : (deriv f s).re = 0) :
    f s + (u : ℂ) * deriv f s = 0 ↔ f s = 0 ∧ deriv f s = 0 := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [Complex.mul_re, hd] at hr
    simp [Complex.mul_im, hv, hu.ne'] at hi
    exact ⟨Complex.ext hr (by simpa using hv), Complex.ext (by simpa using hd) hi⟩
  · rintro ⟨hv', hd'⟩
    simp [hv', hd']
```
