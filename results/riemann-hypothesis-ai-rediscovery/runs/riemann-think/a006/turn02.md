```lean
open Set Metric in
theorem P_iff_liXiPull_polynomial_certificates :
    P ↔ ∀ r : ℝ, 0 < r → r < 1 →
      ∃ (N : ℕ) (a : ℕ → ℂ), ∀ z ∈ sphere (0 : ℂ) r,
        ‖1 - liXiPull z * (∑ j ∈ Finset.range N, a j * z ^ j)‖ ≤ 1 / 2 := by
  let U := ball (0 : ℂ) 1
  have memU (w : ℂ) : w ∈ U ↔ ‖w‖ < 1 := by
    simp [U, Metric.mem_ball]
  have hden (w : ℂ) (hw : w ∈ U) : 1 - w ≠ 0 := by
    intro he
    have hh := (memU w).mp hw
    rw [← sub_eq_zero.mp he, norm_one] at hh
    exact lt_irrefl _ hh
  have hX : DifferentiableOn ℂ liXiPull U := by
    intro w hw
    have hn := hden w hw
    have hd : DifferentiableAt ℂ (fun z : ℂ => (1 - z)⁻¹) w := by
      fun_prop (disch := assumption)
    exact ((cayleyFilledXi_entire _).comp w hd).differentiableWithinAt
  have coord {s : ℂ} (hs : s ≠ 0) : ‖1 - s⁻¹‖ < 1 ↔ 1 / 2 < s.re := by
    rw [show 1 - s⁻¹ = (s - 1) / s by field_simp [hs], norm_div,
      div_lt_one (norm_pos_iff.mpr hs)]
    have he : ‖s - 1‖ ^ 2 = ‖s‖ ^ 2 + 1 - 2 * s.re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, sub_zero]
      ring
    constructor
    · intro h
      have hp := mul_pos (sub_pos.mpr h)
        (show 0 < ‖s‖ + ‖s - 1‖ by linarith [norm_nonneg (s - 1)])
      nlinarith only [hp, he]
    · intro h
      by_contra! hle
      linarith [pow_le_pow_left₀ (norm_nonneg s) hle 2]
  have disk : P ↔ ∀ w ∈ U, liXiPull w ≠ 0 := by
    constructor
    · intro h w hw
      let s : ℂ := (1 - w)⁻¹
      have hs : s ≠ 0 := inv_ne_zero (hden w hw)
      have he : 1 - s⁻¹ = w := by simp [s]
      have hl : 1 / 2 < s.re := (coord hs).mp (by rw [he]; exact (memU w).mp hw)
      change cayleyFilledXi s ≠ 0
      by_cases h1 : s = 1
      · simpa only [h1, cayleyFilledXi_endpoints.2] using (one_ne_zero : (1 : ℂ) ≠ 0)
      · intro hz
        have hζ := (cayleyFilledXi_eq_zero_iff hl h1).mp hz
        by_cases ht : s.re < 1
        · exact P_iff_right_half_strip.mp h s hl ht hζ
        · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt ht) hζ
    · intro h
      apply P_iff_right_half_strip.mpr
      intro s hl ht hz
      have hs : s ≠ 0 := by rintro rfl; norm_num at hl
      have h1 : s ≠ 1 := by rintro rfl; norm_num at ht
      apply h (1 - s⁻¹) ((memU _).mpr ((coord hs).mpr hl))
      change cayleyFilledXi ((1 - (1 - s⁻¹))⁻¹) = 0
      simpa using (cayleyFilledXi_eq_zero_iff hl h1).mpr hz
  rw [disk]
  constructor
  · intro hn r hr hr1
    let g : ℂ → ℂ := fun z => (liXiPull z)⁻¹
    have hg : DifferentiableOn ℂ g U := hX.inv hn
    let a (j : ℕ) : ℂ := (j.factorial : ℂ)⁻¹ * iteratedDeriv j g 0
    have he (z : ℂ) (hz : z ∈ U) : ∑' j, a j * z ^ j = g z := by
      simpa only [a, sub_zero, mul_assoc] using
        (Complex.taylorSeries_eq_on_ball' hz hg)
    have hs (z : ℂ) (hz : z ∈ U) : Summable (fun j => a j * z ^ j) := by
      by_contra h
      have hh := he z hz
      rw [tsum_eq_zero_of_not_summable h] at hh
      exact (inv_ne_zero (hn z hz)) hh.symm
    let b (j : ℕ) : ℝ := ‖a j‖ * r ^ j
    have hrnorm : ‖(r : ℂ)‖ = r := by simp [Real.norm_eq_abs, abs_of_pos hr]
    have habs : Summable b := by
      have h := hs (r : ℂ) ((memU _).mpr (hrnorm.trans_lt hr1))
      have h' : Summable (fun j => ‖a j * (r : ℂ) ^ j‖) := by
        first | exact h.norm | exact summable_norm_iff.mpr h | exact?
      simpa only [b, norm_mul, norm_pow, hrnorm] using h'
    have hsub : closedBall (0 : ℂ) r ⊆ U := fun _ hz =>
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hr1)
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      (hX.continuousOn.mono hsub).norm).bddAbove
    have bound (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : ‖liXiPull z‖ ≤ B :=
      hB ⟨z, hz, rfl⟩
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (bound 0 (mem_closedBall_self hr.le))
    let ε : ℝ := 1 / (2 * (B + 1))
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp habs.hasSum.tendsto_sum_nat ε hε
    have htail : (∑' j : ℕ, b (j + N)) ≤ ε := by
      have ht := hN N le_rfl
      rw [Real.dist_eq] at ht
      linarith only [(abs_lt.mp ht).1, habs.sum_add_tsum_nat_add N]
    refine ⟨N, a, ?_⟩
    intro z hz
    have hzc : z ∈ closedBall (0 : ℂ) r := mem_closedBall.mpr (mem_sphere.mp hz).le
    have hw : ‖z‖ = r := by simpa only [dist_zero_right] using mem_sphere.mp hz
    let p := ∑ j ∈ Finset.range N, a j * z ^ j
    have hsplit := (hs z (hsub hzc)).sum_add_tsum_nat_add N
    rw [he z (hsub hzc)] at hsplit
    change p + (∑' j : ℕ, a (j + N) * z ^ (j + N)) = g z at hsplit
    have ht : g z - p = ∑' j : ℕ, a (j + N) * z ^ (j + N) := by
      linear_combination -hsplit
    have hshift : Summable (fun j : ℕ => b (j + N)) := (summable_nat_add_iff N).mpr habs
    have hsn : Summable (fun j : ℕ => ‖a (j + N) * z ^ (j + N)‖) := by
      simpa only [norm_mul, norm_pow, hw, b] using hshift
    have herr : ‖g z - p‖ ≤ ε := by
      rw [ht]
      exact (norm_tsum_le_tsum_norm hsn).trans (by
        simpa only [norm_mul, norm_pow, hw, b] using htail)
    have hi : liXiPull z * g z = 1 := mul_inv_cancel₀ (hn z (hsub hzc))
    change ‖1 - liXiPull z * p‖ ≤ 1 / 2
    rw [show 1 - liXiPull z * p = liXiPull z * (g z - p) by rw [mul_sub, hi], norm_mul]
    calc
      _ ≤ (B + 1) * ε := mul_le_mul ((bound z hzc).trans (by linarith)) herr
        (norm_nonneg _) (by linarith)
      _ = 1 / 2 := by
        dsimp [ε]
        field_simp [show B + 1 ≠ 0 by linarith] <;> ring
  · intro h w hw hzero
    obtain ⟨r, hwr, hr⟩ := exists_between ((memU w).mp hw)
    obtain ⟨N, a, ha⟩ := h r ((norm_nonneg w).trans_lt hwr) hr
    let T (z : ℂ) := ∑ j ∈ Finset.range N, a j * z ^ j
    have hT : Differentiable ℂ T := by dsimp [T]; fun_prop
    let f (z : ℂ) := 1 - liXiPull z * T z
    have incl : closure (ball (0 : ℂ) r) ⊆ closedBall 0 r :=
      closure_minimal ball_subset_closedBall isClosed_closedBall
    have hcl : closure (ball (0 : ℂ) r) ⊆ U := fun _ hz =>
      mem_ball.mpr ((mem_closedBall.mp (incl hz)).trans_lt hr)
    have hconst : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (closure (ball (0 : ℂ) r)) := by
      fun_prop
    have hd : DifferentiableOn ℂ f (closure (ball (0 : ℂ) r)) :=
      hconst.sub ((hX.mono hcl).mul hT.differentiableOn)
    have hdc : DiffContOnCl ℂ f (ball (0 : ℂ) r) :=
      ⟨hd.mono subset_closure, hd.continuousOn⟩
    have hfront : frontier (ball (0 : ℂ) r) ⊆ sphere 0 r := by
      intro z hz
      have hout : z ∉ ball (0 : ℂ) r := by
        simpa only [isOpen_ball.interior_eq] using hz.2
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp (incl hz.1))
        (le_of_not_gt (fun hlt => hout (mem_ball.mpr hlt))))
    have hwb : w ∈ ball (0 : ℂ) r := mem_ball.mpr (by simpa using hwr)
    have hh : ‖f w‖ ≤ 1 / 2 := Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball hdc (fun z hz => ha z (hfront hz)) (subset_closure hwb)
    norm_num [f, hzero] at hh
```
