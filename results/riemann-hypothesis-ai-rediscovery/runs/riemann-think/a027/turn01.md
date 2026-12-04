```lean
open Metric in
/-- The Taylor data are taken at `c`, not in the target disk. Thus `c` can lie in
the half-plane of absolute convergence. The boundary lower bound is only for
the polynomial; no lower bound for zeta on a contour is assumed. -/
theorem notP_of_transported_polynomial
    (c p : ℂ) (q : Polynomial ℂ) (N : ℕ) (d r M b : ℝ)
    (hpole : 1 < dist (1 : ℂ) c)
    (hd : 0 < d) (hfit : dist p c + d ≤ r) (hr : r < 1)
    (hleft : 1 / 2 + d < p.re) (hright : p.re + d < 1)
    (hb : ∀ z ∈ sphere p d, b ≤ ‖q.eval z‖) :
    let F := fun z : ℂ => riemannZeta z - q.eval z
    let a := fun k : ℕ => (k.factorial : ℂ)⁻¹ * iteratedDeriv k F c
    let E := (∑ k ∈ Finset.range N, ‖a k‖ * r ^ k) + M * r ^ N / (1 - r)
    (∀ z ∈ sphere c 1, ‖F z‖ ≤ M) →
    ‖q.eval p‖ + 2 * E < b → ¬ P := by
  intro F a E hM hgap
  have hr0 : 0 ≤ r := by linarith [dist_nonneg p c]
  have hdiff (z : ℂ) (hz : z ∈ closedBall c 1) : DifferentiableAt ℂ F z := by
    have hne : z ≠ 1 := by
      rintro rfl
      exact (not_lt_of_ge (mem_closedBall.mp hz)) hpole
    change DifferentiableAt ℂ (fun w : ℂ => riemannZeta w - q.eval w) z
    exact (differentiableAt_riemannZeta hne).sub (by first | fun_prop | exact?)
  have hf : DiffContOnCl ℂ F (ball c 1) := by
    refine ⟨fun z hz => (hdiff z (ball_subset_closedBall hz)).differentiableWithinAt, ?_⟩
    intro z hz
    exact (hdiff z ((closure_minimal ball_subset_closedBall isClosed_closedBall) hz)).continuousAt.continuousWithinAt
  have ha (k : ℕ) : ‖a k‖ ≤ M := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
      (show (0 : ℝ) < 1 by norm_num) hf hM
    have hk : 0 < (k.factorial : ℝ) := by positivity
    rw [show a k = iteratedDeriv k F c / (k.factorial : ℂ) by dsimp [a]; ring,
      norm_div, Complex.norm_natCast, div_le_iff₀ hk]
    simpa [mul_comm] using h
  have hclose (z : ℂ) (hz : z ∈ closedBall p d) : ‖F z‖ ≤ E := by
    have hdist : dist z c ≤ r := by
      linarith only [dist_triangle z p c, mem_closedBall.mp hz, hfit]
    have hnorm : ‖z - c‖ ≤ r := by simpa only [dist_eq_norm] using hdist
    let u (k : ℕ) := a k * (z - c) ^ k
    have hterm (k : ℕ) : ‖u k‖ ≤ ‖a k‖ * r ^ k := by
      dsimp only [u]
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hnorm k) (norm_nonneg _)
    have hmajor (k : ℕ) : ‖u k‖ ≤ M * r ^ k :=
      (hterm k).trans (mul_le_mul_of_nonneg_right (ha k) (pow_nonneg hr0 k))
    have hg := hasSum_geometric_of_lt_one hr0 hr
    have hs : Summable (fun k => ‖u k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor (hg.mul_left M).summable
    have hval : ∑' k, u k = F z :=
      Complex.taylorSeries_eq_on_ball' (mem_ball.mpr (hdist.trans_lt hr)) hf.differentiableOn
    have hadd := hs.of_norm.sum_add_tsum_nat_add N
    rw [hval] at hadd
    have hshift (k : ℕ) : ‖u (k + N)‖ ≤ M * r ^ N * r ^ k :=
      (hmajor (k + N)).trans_eq (by rw [pow_add]; ring)
    have hgt := hg.mul_left (M * r ^ N)
    have hst := Summable.of_nonneg_of_le
      (fun k : ℕ => norm_nonneg (u (k + N))) hshift hgt.summable
    have htail : ‖∑' k : ℕ, u (k + N)‖ ≤ M * r ^ N / (1 - r) := calc
      _ ≤ ∑' k : ℕ, ‖u (k + N)‖ := norm_tsum_le_tsum_norm hst
      _ ≤ ∑' k : ℕ, (M * r ^ N) * r ^ k := hst.tsum_le_tsum hshift hgt.summable
      _ = _ := by rw [hgt.tsum_eq, div_eq_mul_inv]
    calc
      ‖F z‖ = ‖(∑ k ∈ Finset.range N, u k) + ∑' k : ℕ, u (k + N)‖ :=
        congrArg (fun v : ℂ => ‖v‖) hadd.symm
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => hterm k))) htail)
  apply notP_of_boundary_gap (U := ball p d) (b := b - E) isBounded_ball
    ?_ (mem_ball_self hd) ?_ ?_
  · intro z hz
    have hdist := mem_closedBall.mp
      ((closure_minimal ball_subset_closedBall isClosed_closedBall) hz)
    rw [dist_eq_norm] at hdist
    have h := (Complex.abs_re_le_norm (z - p)).trans hdist
    rw [Complex.sub_re] at h
    obtain ⟨hl, hu⟩ := abs_le.mp h
    exact ⟨by linarith, by linarith⟩
  · have he := hclose p (mem_closedBall_self hd.le)
    change ‖riemannZeta p - q.eval p‖ ≤ E at he
    have ht := norm_add_le (riemannZeta p - q.eval p) (q.eval p)
    rw [sub_add_cancel] at ht
    linarith only [he, ht, hgap]
  · intro z hz
    have hzs : z ∈ sphere p d := by
      apply mem_sphere.mpr
      refine le_antisymm (mem_closedBall.mp
        ((closure_minimal ball_subset_closedBall isClosed_closedBall) hz.1)) ?_
      apply le_of_not_gt
      intro h
      exact hz.2 (by simpa only [isOpen_ball.interior_eq] using mem_ball.mpr h)
    have he := hclose z (mem_closedBall.mpr (mem_sphere.mp hzs).le)
    change ‖riemannZeta z - q.eval z‖ ≤ E at he
    have ht := norm_sub_le (riemannZeta z) (riemannZeta z - q.eval z)
    rw [sub_sub_cancel] at ht
    linarith only [hb z hzs, he, ht]
```
