```lean
theorem li_series_analytic_on_unit_disk (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hs : ∀ r : NNReal, (r : ℝ) < 1 → Summable (fun n => ‖p n‖ * (r : ℝ) ^ n)) :
    AnalyticOnNhd ℂ p.sum (Metric.ball 0 1) := by
  intro w hw
  have hw' : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  let r : NNReal := ⟨(‖w‖ + 1) / 2, by positivity⟩
  have hr : (r : ℝ) < 1 := by change (‖w‖ + 1) / 2 < 1; linarith
  have hwr : nndist w 0 < r := by
    change dist w 0 < (‖w‖ + 1) / 2
    rw [dist_zero_right]
    linarith
  have he : edist w 0 < (r : ENNReal) := by
    rw [edist_nndist]
    exact_mod_cast hwr
  have hrad := p.le_radius_of_summable_norm (r := r) (hs r hr)
  have hwR := he.trans_le hrad
  exact (p.hasFPowerSeriesOnBall ((zero_le _).trans_lt hwR)).analyticAt_of_mem hwR

theorem li_bound_from_two_point_differences (L : ℕ → ℝ) (h0 : L 0 = 0)
    (hb : ∀ n : ℕ, |L (n + 2) - 2 * L (n + 1) + L n| ≤ 2 * L 1) :
    ∀ n : ℕ, |L n| ≤ (n : ℝ) ^ 2 * L 1 := by
  have hp : 0 ≤ L 1 := by linarith [(abs_nonneg _).trans (hb 0)]
  have hd (n : ℕ) : |L (n + 1) - L n| ≤ (2 * (n : ℝ) + 1) * L 1 := by
    induction n with
    | zero => simp [h0, abs_of_nonneg hp]
    | succ n ih =>
      calc
        _ = |(L (n + 2) - 2 * L (n + 1) + L n) + (L (n + 1) - L n)| := by
          congr 1 <;> ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ 2 * L 1 + (2 * (n : ℝ) + 1) * L 1 := add_le_add (hb n) ih
        _ = _ := by push_cast; ring
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    calc
      _ = |(L (n + 1) - L n) + L n| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ (2 * (n : ℝ) + 1) * L 1 + (n : ℝ) ^ 2 * L 1 := add_le_add (hd n) ih
      _ = _ := by push_cast; ring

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
  have hd : Differentiable ℂ completedRiemannZeta₀ := differentiable_completedZeta₀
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

theorem P_of_li_two_point_germ (p : FormalMultilinearSeries ℂ ℂ ℂ) (L : ℕ → ℝ)
    (hlocal : liXiPull =ᶠ[𝓝 0] (fun w => Complex.exp (p.sum w)))
    (h0 : L 0 = 0) (hcoeff : ∀ n, ‖p n‖ ≤ |L n|)
    (hb : ∀ n : ℕ, |L (n + 2) - 2 * L (n + 1) + L n| ≤ 2 * L 1) : P := by
  apply P_of_liXiPull_log p.sum _ hlocal
  apply li_series_analytic_on_unit_disk
  intro r hr
  have hs := summable_pow_mul_geometric_of_norm_lt_one 2 (r := (r : ℝ))
    (by rwa [Real.norm_eq_abs, abs_of_nonneg r.property])
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.property n))
    (fun n => ?_) (hs.mul_left (L 1))
  calc
    ‖p n‖ * (r : ℝ) ^ n ≤ ((n : ℝ) ^ 2 * L 1) * (r : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right
        ((hcoeff n).trans (li_bound_from_two_point_differences L h0 hb n)) (pow_nonneg r.property n)
    _ = _ := by ring

theorem P_of_li_two_point_tests (L : ℕ → ℝ) (h0 : L 0 = 0)
    (hlocal : liXiPull =ᶠ[𝓝 0] (fun w => Complex.exp
      ((FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ => ((L n / (n : ℝ) : ℝ) : ℂ))).sum w)))
    (hb : ∀ n : ℕ, |L (n + 2) - 2 * L (n + 1) + L n| ≤ 2 * L 1) : P := by
  let c : ℕ → ℂ := fun n => ((L n / (n : ℝ) : ℝ) : ℂ)
  apply P_of_li_two_point_germ (FormalMultilinearSeries.ofScalars ℂ c) L hlocal h0 _ hb
  intro n
  have hpc : ‖FormalMultilinearSeries.ofScalars ℂ c n‖ ≤ ‖c n‖ := by
    first
    | solve | simp
    | solve | simp [FormalMultilinearSeries.ofScalars]
    | rw [FormalMultilinearSeries.ofScalars, norm_smul]
      calc
        _ ≤ ‖c n‖ * 1 := mul_le_mul_of_nonneg_left (by exact?) (norm_nonneg _)
        _ = _ := mul_one _
    | apply le_of_eq; exact?
    | exact?
  apply hpc.trans
  change ‖((L n / (n : ℝ) : ℝ) : ℂ)‖ ≤ |L n|
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg n)]
  cases n with
  | zero => simp
  | succ n =>
    exact div_le_self (abs_nonneg _) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
```
