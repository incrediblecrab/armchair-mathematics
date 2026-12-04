```lean
open Set Metric

theorem notP_of_dominant_xi_jet (c : ℂ) {r M : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (hl : 1 / 2 < c.re - r) (hu : c.re + r < 1)
    (hM : ∀ z ∈ sphere c 1, ‖cayleyFilledXi z‖ ≤ M)
    (m N : ℕ) (hm : 0 < m) (hmN : m < N)
    (hdom :
      let a := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n cayleyFilledXi c
      (∑ j ∈ (Finset.range N).erase m, ‖a j‖ * r ^ j) +
        M * r ^ N / (1 - r) ≤ ‖a m‖ * r ^ m) : ¬ P := by
  classical
  intro hP
  let a := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n cayleyFilledXi c
  change (∑ j ∈ (Finset.range N).erase m, ‖a j‖ * r ^ j) +
    M * r ^ N / (1 - r) ≤ ‖a m‖ * r ^ m at hdom
  have hf : DiffContOnCl ℂ cayleyFilledXi (ball c 1) :=
    ⟨cayleyFilledXi_entire.differentiableOn, cayleyFilledXi_entire.continuous.continuousOn⟩
  have ha (n : ℕ) : ‖a n‖ ≤ M := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
      (show (0 : ℝ) < 1 by norm_num) hf hM
    have hfac : 0 < (n.factorial : ℝ) := by positivity
    rw [show a n = iteratedDeriv n cayleyFilledXi c / (n.factorial : ℂ) by
      dsimp only [a]; ring, norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
    simpa [mul_comm] using h
  have hcl : closure (ball c r) ⊆ closedBall c r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hne (z : ℂ) (hz : z ∈ closedBall c r) : cayleyFilledXi z ≠ 0 := by
    have hd := mem_closedBall.mp hz
    rw [dist_eq_norm] at hd
    obtain ⟨hx, hy⟩ := abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hd)
    simp only [Complex.sub_re] at hx hy
    have hzl : 1 / 2 < z.re := by linarith
    have hzu : z.re < 1 := by linarith
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hzu
    exact fun h => P_iff_right_half_strip.mp hP z hzl hzu
      ((cayleyFilledXi_eq_zero_iff hzl hz1).mp h)
  let p := fun z : ℂ => a m * (z - c) ^ m
  have happrox (z : ℂ) (hz : ‖z - c‖ = r) :
      ‖cayleyFilledXi z - p z‖ ≤ ‖p z‖ := by
    let u := fun n : ℕ => a n * (z - c) ^ n
    have hb (n : ℕ) : ‖u n‖ ≤ M * r ^ n := by
      dsimp only [u]
      rw [norm_mul, norm_pow, hz]
      exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg hr.le n)
    have hg := hasSum_geometric_of_lt_one hr.le hr1
    have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg (u n)) hb
      (hg.mul_left M).summable
    have hz1 : z ∈ ball c 1 := by simpa only [mem_ball, dist_eq_norm, hz] using hr1
    have hall : ∑' n, u n = cayleyFilledXi z :=
      Complex.taylorSeries_eq_on_ball' hz1 hf.differentiableOn
    have hsum := hs.of_norm.sum_add_tsum_nat_add N
    rw [hall] at hsum
    have hshift (n : ℕ) : ‖u (n + N)‖ ≤ (M * r ^ N) * r ^ n :=
      (hb (n + N)).trans_eq (by rw [pow_add]; ring)
    have hg' := hg.mul_left (M * r ^ N)
    have hs' := Summable.of_nonneg_of_le (fun n => norm_nonneg (u (n + N)))
      hshift hg'.summable
    have htail : ‖∑' n : ℕ, u (n + N)‖ ≤ M * r ^ N / (1 - r) := calc
      _ ≤ ∑' n : ℕ, ‖u (n + N)‖ := norm_tsum_le_tsum_norm hs'
      _ ≤ ∑' n : ℕ, (M * r ^ N) * r ^ n := hs'.tsum_le_tsum hshift hg'.summable
      _ = _ := by rw [hg'.tsum_eq, div_eq_mul_inv]
    have hsplit : (∑ j ∈ (Finset.range N).erase m, u j) + u m =
        ∑ j ∈ Finset.range N, u j :=
      Finset.sum_erase_add _ _ (Finset.mem_range.mpr hmN)
    have he : cayleyFilledXi z - p z =
        (∑ j ∈ (Finset.range N).erase m, u j) + ∑' n : ℕ, u (n + N) := by
      change cayleyFilledXi z - u m = _
      rw [← hsum, ← hsplit]
      abel
    have hfin : ‖∑ j ∈ (Finset.range N).erase m, u j‖ ≤
        ∑ j ∈ (Finset.range N).erase m, ‖a j‖ * r ^ j := by
      simpa only [u, norm_mul, norm_pow, hz] using
        norm_sum_le ((Finset.range N).erase m) u
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hfin htail).trans
      (by simpa only [p, norm_mul, norm_pow, hz] using hdom))
  -- On the boundary, the approximation forces Re(p / Xi) ≥ 1/2.
  -- At the center that quotient is zero, contradicting maximum modulus for its negative exponential.
  let G := fun z : ℂ => Complex.exp (-(p z / cayleyFilledXi z))
  have hp : Differentiable ℂ p := by dsimp only [p]; fun_prop
  have hG : DifferentiableOn ℂ G (closure (ball c r)) := by
    intro z hz
    exact (Complex.differentiableAt_exp.comp z
      (((hp z).div (cayleyFilledXi_entire z) (hne z (hcl hz))).neg)).differentiableWithinAt
  have hb : ∀ z ∈ frontier (ball c r), ‖G z‖ ≤ Real.exp (-(1 / 2 : ℝ)) := by
    intro z hz
    have hrad : ‖z - c‖ = r := by
      rw [← dist_eq_norm]
      refine le_antisymm (mem_closedBall.mp (hcl hz.1)) (le_of_not_gt ?_)
      intro hi
      exact hz.2 (by rw [isOpen_ball.interior_eq]; exact mem_ball.mpr hi)
    have hn := hne z (hcl hz.1)
    have hq : ‖1 - p z / cayleyFilledXi z‖ ≤ ‖p z / cayleyFilledXi z‖ := by
      rw [show 1 - p z / cayleyFilledXi z =
        (cayleyFilledXi z - p z) / cayleyFilledXi z by field_simp [hn]]
      simp only [norm_div]
      exact div_le_div_of_nonneg_right (happrox z hrad) (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hq 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub] at hsq
    change ‖Complex.exp (-(p z / cayleyFilledXi z))‖ ≤ _
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_exp]
    nlinarith only [hsq]
  have hdc : DiffContOnCl ℂ G (ball c r) := ⟨hG.mono subset_closure, hG.continuousOn⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball : Bornology.IsBounded (ball c r)) hdc hb
    (subset_closure (mem_ball_self hr : c ∈ ball c r))
  have hc : G c = 1 := by simp [G, p, hm.ne']
  rw [hc, norm_one] at h
  exact (not_le_of_gt (show Real.exp (-(1 / 2 : ℝ)) < 1 by
    calc
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      _ = 1 := Real.exp_zero)) h
```
