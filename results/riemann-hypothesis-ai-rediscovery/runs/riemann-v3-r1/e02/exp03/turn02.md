```lean
open Set Filter
open scoped Topology

theorem counterexample_in_right_strip :
    ¬ P ↔ ∃ s : ℂ, 1 / 2 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := by
  classical
  rw [P_iff_right_half_strip]
  push_neg
  rfl

-- For completeness of the rectangle search: can an off-line zero be
-- isolated from all other zeros before choosing rational contour edges?
#check differentiableAt_riemannZeta
#check DifferentiableOn.analyticOnNhd
#check AnalyticAt.eventually_eq_zero_or_eventually_ne_zero
#check AnalyticAt.frequently_zero_iff_eventually_zero
#check AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
#check AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq
#check Complex.convex_halfSpace_re_lt
#check Complex.reCLM
#check convex_halfSpace_lt
#check Complex.norm_le_abs_re_add_abs_im
#check Metric.mem_nhds_iff
#check eventually_nhdsWithin_iff
#check exists_rat_btwn
```
