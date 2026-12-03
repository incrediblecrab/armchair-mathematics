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

theorem second_along_line {g : X → ℝ} (hg : ContDiff ℝ 2 g) (x v : X) :
    deriv (deriv (fun t : ℝ => g (x + t • v))) 0 =
      (fderiv ℝ (fderiv ℝ g) x v) v := by
  let c : ℝ → X := fun t => x + t • v
  have hc (t : ℝ) : HasDerivAt c v t := by
    have hl : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v
    change HasDerivAt (fun s : ℝ => x + s • v) v t
    exact hl.const_add x
  have h₁ : deriv (fun t => g (c t)) = fun t => fderiv ℝ g (c t) v := by
    funext t
    exact ((hg.differentiable (by norm_num) (c t)).hasFDerivAt.comp_hasDerivAt t (hc t)).deriv
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h₂ := (hg'.differentiable (by norm_num) (c 0)).hasFDerivAt.comp_hasDerivAt 0 (hc 0)
  have h₃ := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h₂
  change deriv (deriv (fun t => g (c t))) 0 = _
  rw [h₁]
  simpa [c, Function.comp_def] using h₃.deriv

theorem hessian_nonpos_at_max {g : X → ℝ} (hg : ContDiff ℝ 2 g)
    {x : X} (hm : IsLocalMax g x) (v : X) :
    (fderiv ℝ (fderiv ℝ g) x v) v ≤ 0 := by
  rw [← second_along_line hg]
  have hm₀ : IsLocalMax g (x + (0 : ℝ) • v) := by simpa using hm
  apply second_nonpos_at_line_max
  · exact hg.comp (g := fun t : ℝ => x + t • v) (by fun_prop)
  · exact hm₀.comp_continuous (g := fun t : ℝ => x + t • v) (by fun_prop)

noncomputable def driftTrace (g : X → ℝ) (x b : X) : ℝ :=
  (∑ i : Fin 3, (fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1))
    (EuclideanSpace.single i 1)) - fderiv ℝ g x b

theorem driftTrace_at_max {g : X → ℝ} (hg : ContDiff ℝ 2 g)
    {x : X} (hm : IsLocalMax g x) (b : X) : driftTrace g x b ≤ 0 := by
  unfold driftTrace
  rw [hm.fderiv_eq_zero, ContinuousLinearMap.zero_apply, sub_zero]
  exact Finset.sum_nonpos fun i _ => hessian_nonpos_at_max hg hm (EuclideanSpace.single i 1)

#find (Δ _) _ = ∑ i, _
#find canonicalCovariantTensor _ = _
#find (tensorIteratedFDerivTwo _ _ _) _ = _
#check fderiv_add
#check fderiv_const_smul

end BalancedScreen
```
