```lean
theorem gamma_norm_le_at_real_part {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s.re : ℂ)‖ := by
  apply le_of_tendsto_of_tendsto (Complex.GammaSeq_tendsto_Gamma s).norm
    (Complex.GammaSeq_tendsto_Gamma (s.re : ℂ)).norm
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he (v : ℂ) : ‖(n : ℂ) ^ v‖ = (n : ℝ) ^ v.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hn' v
  have hfac (j : ℕ) : ‖(s.re : ℂ) + (j : ℂ)‖ ≤ ‖s + (j : ℂ)‖ := by
    have hid : (s.re : ℂ) + (j : ℂ) = (((s + (j : ℂ)).re : ℝ) : ℂ) := by simp
    rw [hid, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hpos (j : ℕ) : 0 < ‖(s.re : ℂ) + (j : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  change ‖(n : ℂ) ^ s * (n.factorial : ℂ) /
      (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))‖ ≤
    ‖(n : ℂ) ^ (s.re : ℂ) * (n.factorial : ℂ) /
      (∏ j ∈ Finset.range (n + 1), ((s.re : ℂ) + (j : ℂ)))‖
  simp only [norm_div, norm_mul, norm_prod, he, Complex.ofReal_re]
  exact div_le_div_of_nonneg_left (by positivity)
    (Finset.prod_pos fun j _ => hpos j)
    (Finset.prod_le_prod (fun j _ => (hpos j).le) (fun j _ => hfac j))

theorem gamma_uniform_right_strip_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 5 → ‖Complex.Gamma s‖ ≤ C := by
  have hc : ContinuousOn (fun x : ℝ => ‖Complex.Gamma (x : ℂ)‖) (Set.Icc 1 5) := by
    intro x hx
    have hd := Complex.differentiableAt_Gamma (x : ℂ) (by
      intro m h
      have hr := congrArg Complex.re h
      simp at hr
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) m])
    exact (hd.continuousAt.comp Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro s h₁ h₂
  exact (gamma_norm_le_at_real_part (by linarith)).trans
    ((hC ⟨s.re, ⟨h₁, h₂⟩, rfl⟩).trans (le_max_left _ _))

#check Complex.sin_eq_zero_iff
#check Complex.sin_eq_exp_sub
#check Complex.sin_eq
#check Complex.sin_im
#check Complex.sin_re
#check Complex.sin
#check Complex.norm_le_abs_re_add_abs_im
#check Complex.norm_ofReal
#check Complex.ofReal_sin
#check Real.abs_sin_le_one
#check Real.abs_cos_le_one
#check Real.cosh_eq
#check Real.sinh_eq
#check IsCompact.inter_right
#check Metric.isCompact_closedBall
```
