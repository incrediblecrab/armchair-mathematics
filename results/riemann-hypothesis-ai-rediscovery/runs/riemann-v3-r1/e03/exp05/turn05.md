```lean
open Set MeasureTheory

theorem cayley_numeric_margin : 4 * Real.pi ^ 3 / 63 < 2 := by
  have h : Real.pi ^ 3 ≤ (3.15 : ℝ) ^ 3 :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3
  linarith

example (x : ℝ) : ∃ t : ℂ, (HurwitzZeta.hurwitzEvenFEPair 0).g x = t := by
  change ∃ t, _ = t
  dsimp [HurwitzZeta.hurwitzEvenFEPair, Function.comp_def]
  trace_state
  exact ⟨_, rfl⟩

example (x : ℝ) : ∃ t : ℝ, HurwitzZeta.evenKernel 0 x = t := by
  dsimp [HurwitzZeta.evenKernel, Function.Periodic.lift]
  trace_state
  exact ⟨_, rfl⟩

#check Real.convexOn_exp
#check convexOn_exp
#check integrable_of_integral_ne_zero
#check norm_integral_le_integral_norm
#check Complex.ofReal_cpow
#check Complex.ofReal_cpow_of_nonneg
#check Complex.ofReal_integral
#check MeasureTheory.integral_ofReal
#check (by first | exact @HurwitzZeta.hasSum_evenKernel | exact @HurwitzZeta.hasSum_int_evenKernel | exact True.intro)
#check (by first | exact @HurwitzZeta.evenKernel_zero | exact @HurwitzZeta.evenKernel_coe | exact True.intro)
#check (by first | exact @HurwitzZeta.cosKernel_zero | exact @HurwitzZeta.cosKernel_zero_eq | exact True.intro)
#check (by first | exact @WeakFEPair.mellinConvergent_f_modif_of_mem | exact @WeakFEPair.hasMellin₀ | exact True.intro)
#find _ = HurwitzZeta.evenKernel _ _
#find HasSum _ (HurwitzZeta.evenKernel _ _)
#find HurwitzZeta.cosKernel 0 _ = _
#find MellinConvergent (WeakFEPair.f_modif _) _
```
