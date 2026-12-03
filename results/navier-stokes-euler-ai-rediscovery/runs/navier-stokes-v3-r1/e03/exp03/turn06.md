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
  have hc : ContDiff ℝ 2 (fun t : ℝ => x + t • v) := by fun_prop
  exact second_nonpos_at_line_max (hg.comp hc) (hm₀.comp_continuous hc.continuous.continuousAt)

noncomputable def driftTrace (g : X → ℝ) (x b : X) : ℝ :=
  (∑ i : Fin 3, (fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1))
    (EuclideanSpace.single i 1)) - fderiv ℝ g x b

theorem driftTrace_at_max {g : X → ℝ} (hg : ContDiff ℝ 2 g)
    {x : X} (hm : IsLocalMax g x) (b : X) : driftTrace g x b ≤ 0 := by
  unfold driftTrace
  rw [hm.fderiv_eq_zero, ContinuousLinearMap.zero_apply, sub_zero]
  exact Finset.sum_nonpos fun i _ => hessian_nonpos_at_max hg hm (EuclideanSpace.single i 1)

theorem driftTrace_add_smul {g h : X → ℝ} (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) (a : ℝ) (x b : X) :
    driftTrace (g + a • h) x b = driftTrace g x b + a * driftTrace h x b := by
  have dg := hg.differentiable (by norm_num)
  have dh := hh.differentiable (by norm_num)
  have dg' := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have dh' := (hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have heq : fderiv ℝ (g + a • h) = fderiv ℝ g + a • fderiv ℝ h := by
    funext y
    change _ = fderiv ℝ g y + a • fderiv ℝ h y
    rw [fderiv_add (dg y) ((dh y).const_smul a), fderiv_const_smul (dh y)]
  unfold driftTrace
  rw [heq, fderiv_add (dg' x) ((dh' x).const_smul a), fderiv_const_smul (dh' x)]
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private noncomputable def barrier (k R : ℝ) (x : X) := Real.exp (k * (x 0 - R))

private theorem barrier_smooth (k R : ℝ) : ContDiff ℝ 2 (barrier k R) := by
  let l := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  change ContDiff ℝ 2 (fun x : X => Real.exp (k * (l x - R)))
  fun_prop

private theorem barrier_hasFDeriv (k R : ℝ) (x : X) :
    HasFDerivAt (barrier k R)
      (Real.exp (k * (x 0 - R)) • (k • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0)) x := by
  let l := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have hl := (l.hasFDerivAt (x := x)).sub_const R
  exact (Real.hasDerivAt_exp _).comp_hasFDerivAt x (hl.const_smul k)

private theorem barrier_second (k R : ℝ) (x v : X) :
    (fderiv ℝ (fderiv ℝ (barrier k R)) x v) v =
      (k * v 0)^2 * barrier k R x := by
  let l := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have heq : fderiv ℝ (barrier k R) = fun z => barrier k R z • (k • l) :=
    funext fun z => (barrier_hasFDeriv k R z).fderiv
  have hh := (barrier_hasFDeriv k R x).smul_const (k • l)
  rw [heq, hh.fderiv]
  simp [l, barrier, smul_eq_mul] <;> ring

private theorem driftTrace_barrier (k R : ℝ) (x b : X) :
    driftTrace (barrier k R) x b = k * (k - b 0) * barrier k R x := by
  unfold driftTrace
  simp only [barrier_second]
  rw [(barrier_hasFDeriv k R x).fderiv]
  simp [Fin.sum_univ_succ, EuclideanSpace.single_apply, smul_eq_mul, barrier] <;> ring

end BalancedScreen
```
