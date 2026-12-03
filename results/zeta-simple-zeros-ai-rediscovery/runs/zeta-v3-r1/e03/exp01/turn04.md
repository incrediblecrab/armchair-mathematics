```lean
theorem homotopy_order_at_zero {f : ℂ → ℂ} {z u : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f z) (hu : u ≠ 0)
    (hm : analyticOrderAt f z = ↑(m + 1)) :
    analyticOrderAt (fun w => f w + u * deriv f w) z = ↑m := by
  have hud : AnalyticAt ℂ (fun w => u * deriv f w) z :=
    analyticAt_const.mul hf.deriv
  obtain ⟨hlow, htop⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp hm
  have hjet (k : ℕ) :
      iteratedDeriv k (fun w => f w + u * deriv f w) z =
        iteratedDeriv k f z + u * iteratedDeriv (k + 1) f z := by
    rw [iteratedDeriv_fun_add hf.contDiffAt hud.contDiffAt,
      iteratedDeriv_const_mul u hf.deriv.contDiffAt, iteratedDeriv_succ']
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf.add hud)).mpr
  constructor
  · intro k hk
    rw [hjet, hlow k (by omega), hlow (k + 1) (by omega), mul_zero, add_zero]
  · rw [hjet, hlow m (by omega), zero_add]
    exact mul_ne_zero hu htop
```
