```lean
open Set Filter Metric InnerProductSpace
open scoped Topology Laplacian

namespace BalancedScreen

private abbrev X := EuclideanSpace ℝ (Fin 3)

theorem second_nonpos_at_line_max {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hm : IsLocalMax g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra! h
  have h₁ : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have h₂ : Continuous (deriv (deriv g)) :=
    (show ContDiff ℝ 0 (deriv (deriv g)) from h₁.deriv').continuous
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < deriv (deriv g) x :=
    h₂.continuousAt.eventually (Ioi_mem_nhds h)
  have he' : ∀ᶠ x in 𝓝 (0 : ℝ), g x ≤ g 0 := hm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (he.and he')
  have hr' : 0 < r / 2 := half_pos hr
  have hs {x : ℝ} (hx : x ∈ Icc 0 (r / 2)) : x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2]
  have h0 : (0 : ℝ) ∈ Icc 0 (r / 2) := ⟨le_rfl, hr'.le⟩
  have hend : r / 2 ∈ Icc 0 (r / 2) := ⟨hr'.le, le_rfl⟩
  have hm₁ : StrictMonoOn (deriv g) (Icc 0 (r / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) h₁.continuous.continuousOn
    intro x hx
    exact (hball (hs (interior_subset hx))).1
  have hm₂ : StrictMonoOn g (Icc 0 (r / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) hg.continuous.continuousOn
    intro x hx
    have hx' := interior_subset hx
    rw [interior_Icc] at hx
    simpa only [hm.deriv_eq_zero] using hm₁ h0 hx' hx.1
  exact (not_lt_of_ge (hball (hs hend)).2) (hm₂ h0 hend hr')

set_option pp.notation false in
#check fun (g : X → ℝ) (x : X) => Δ g x
#check IsLocalMax.fderiv_eq_zero
#check ContDiff.deriv'
#check ContDiff.fderiv_right
#check iteratedFDeriv_two_apply
#check fderiv_comp
#check isCompact_closedBall
#check IsCompact.bddAbove_image
#check IsCompact.exists_isMaxOn
#check IsMaxOn
#check Metric.mem_ball
#check ContinuousLinearMap.hasDerivAt
#check ContinuousLinearMap.hasFDerivAt

end BalancedScreen
```
