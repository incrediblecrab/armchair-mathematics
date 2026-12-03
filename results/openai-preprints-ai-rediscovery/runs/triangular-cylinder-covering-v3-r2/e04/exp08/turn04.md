```lean
open Filter Topology

-- The projected test integral F need not itself be twice differentiable.
-- It suffices that its symmetric difference has a limit along one null sequence.
theorem edgeTilt_second_test (F : ℝ → ℝ) (J D : ℝ)
    (sat : F 0 = J)
    (cap : ∀ t : ℝ, F t ≤ J / Real.sqrt (1+t^2))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hD : Tendsto (fun n => (F (t n) + F (-t n) - 2*F 0)/(t n)^2)
      atTop (𝓝 D)) : D ≤ -J := by
  let c (u : ℝ) := Real.sqrt (1+u^2)
  have hc (u : ℝ) : 0 < c u := by dsimp [c]; positivity
  have hc2 (u : ℝ) : (c u)^2 = 1+u^2 :=
    Real.sq_sqrt (by positivity)
  have est (u : ℝ) (hu : 0 < u) :
      (F u + F (-u) - 2*F 0)/u^2 ≤ -2*J/(c u*(1+c u)) := by
    have hm : F (-u) ≤ J / c u := by simpa [c] using cap (-u)
    have hden : 0 < 1+c u := by linarith [hc u]
    have hrat : 1-c u = -u^2/(1+c u) := by
      apply (eq_div_iff (ne_of_gt hden)).2
      nlinarith [hc2 u]
    calc
      _ ≤ (J/c u + J/c u - 2*J)/u^2 := by
        rw [sat]
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (add_le_add (cap u) hm) _) (sq_nonneg u)
      _ = (2*J*(1-c u))/(c u*u^2) := by
        field_simp [ne_of_gt (hc u), ne_of_gt hu] <;> ring
      _ = _ := by
        rw [hrat]
        field_simp [ne_of_gt (hc u), ne_of_gt hden, ne_of_gt hu] <;> ring
  have hcont : Continuous (fun u : ℝ => -2*J/(c u*(1+c u))) := by
    dsimp [c]
    fun_prop (disch := positivity)
  have hlim := (hcont.tendsto 0).comp ht0
  have hle := le_of_tendsto_of_tendsto' hD hlim (fun n => est (t n) (ht n))
  simpa [c] using hle

#check MeasureTheory.integral_mono_ae
#check MeasureTheory.setIntegral_const
#check MeasureTheory.integral_mul_const
#check MeasureTheory.integrableOn_const
#check MeasureTheory.integral_indicator
#check MeasureTheory.Integrable.integrableOn
#check MeasureTheory.tendsto_setIntegral_nhds_zero
#check MeasureTheory.Integrable.exists_pos_setIntegral_lt
#check MeasureTheory.integral_union
```


