```lean
noncomputable def liXiPull (w : ℂ) : ℂ :=
  let s := (1 - w)⁻¹
  1 + s * (s - 1) * completedRiemannZeta₀ s

theorem P_of_liXiPull_log (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hlocal : liXiPull =ᶠ[𝓝 0] (fun w => Complex.exp (g w))) : P := by
  let U := Metric.ball (0 : ℂ) 1
  have hU : IsOpen U := Metric.isOpen_ball
  have hcv : Convex ℝ U := convex_ball _ _
  have hzero : (0 : ℂ) ∈ U := Metric.mem_ball_self (by norm_num)
  have hd : Differentiable ℂ completedRiemannZeta₀ := by exact?
  have hX : DifferentiableOn ℂ liXiPull U := by
    intro w hw
    have hn : (1 : ℂ) - w ≠ 0 := by
      intro he
      have hw1 := sub_eq_zero.mp he
      rw [← hw1] at hw
      norm_num [U, Metric.mem_ball] at hw
    have hS : DifferentiableAt ℂ (fun z : ℂ => (1 - z)⁻¹) w := by
      fun_prop (disch := assumption)
    have hF : DifferentiableAt ℂ
        (fun s : ℂ => 1 + s * (s - 1) * completedRiemannZeta₀ s) ((1 - w)⁻¹) := by
      fun_prop
    exact (hF.comp w hS).differentiableWithinAt
  have hE : DifferentiableOn ℂ (fun w => Complex.exp (g w)) U := by
    intro w hw
    exact (Complex.differentiableAt_exp.comp w (hg w hw).differentiableAt).differentiableWithinAt
  have heq := (hX.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hE.analyticOnNhd hU) hcv.isPreconnected hzero hlocal
  apply P_iff_right_half_strip.mpr
  intro s hhalf htop hz
  have hs : s ≠ 0 := by rintro rfl; norm_num at hhalf
  have h1 : s ≠ 1 := by rintro rfl; norm_num at htop
  let w := 1 - s⁻¹
  have hw : w ∈ U := by
    change dist w 0 < 1
    rw [dist_zero_right, show w = (s - 1) / s by dsimp [w]; field_simp [hs],
      norm_div, div_lt_one (norm_pos_iff.mpr hs)]
    by_contra! hle
    have hsq := pow_le_pow_left₀ (norm_nonneg s) hle 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] at hsq
    nlinarith
  have hgamm : s.Gammaℝ ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    have hreal := congrArg Complex.re hn
    norm_num [Complex.mul_re] at hreal
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [riemannZeta_def_of_ne_zero hs] at hz
  have hcomp := (div_eq_zero_iff.mp hz).resolve_right hgamm
  have hid : 1 + s * (s - 1) * completedRiemannZeta₀ s =
      s * (s - 1) * completedRiemannZeta s := by
    rw [completedRiemannZeta_eq]
    field_simp [hs, sub_ne_zero.mpr (Ne.symm h1)] <;> ring
  have hcoord : (1 - w)⁻¹ = s := by simp [w]
  have hval : liXiPull w = 0 := by simp only [liXiPull, hcoord, hid, hcomp, mul_zero]
  exact Complex.exp_ne_zero (g w) ((heq hw).symm.trans hval)

example (p : FormalMultilinearSeries ℂ ℂ ℂ) (hp : 0 < p.radius)
    {w : ℂ} (hw : w ∈ Metric.eball 0 p.radius) : AnalyticAt ℂ p.sum w := by
  have h := p.hasFPowerSeriesOnBall hp
  first
  | exact h.analyticAt_of_mem hw
  | exact h.analyticOnNhd hw
  | exact h.analyticAt hw
  | exact?
```
