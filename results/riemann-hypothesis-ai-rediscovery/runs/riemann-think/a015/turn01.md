```lean
open Metric Set in
theorem notP_of_zeta_taylor_dominance {c : ℂ} {r M : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (hl : 1 / 2 < c.re - r) (hu : c.re + r < 1)
    (hpole : 1 < dist (1 : ℂ) c)
    (hM : ∀ z ∈ sphere c 1, ‖riemannZeta z‖ ≤ M)
    (N m : ℕ) (hm : 0 < m) (hmN : m < N)
    (hdom :
      let A := fun j : ℕ => (j.factorial : ℂ)⁻¹ * iteratedDeriv j riemannZeta c
      (∑ j ∈ (Finset.range N).erase m, ‖A j‖ * r ^ j) +
        M * r ^ N / (1 - r) ≤ ‖A m‖ * r ^ m) : ¬ P := by
  classical
  let A (j : ℕ) : ℂ := (j.factorial : ℂ)⁻¹ * iteratedDeriv j riemannZeta c
  let p (z : ℂ) := A m * (z - c) ^ m
  change (∑ j ∈ (Finset.range N).erase m, ‖A j‖ * r ^ j) +
    M * r ^ N / (1 - r) ≤ ‖A m‖ * r ^ m at hdom
  have hd₁ (z : ℂ) (hz : z ∈ closedBall c 1) : DifferentiableAt ℂ riemannZeta z := by
    apply differentiableAt_riemannZeta
    rintro rfl
    exact (not_le_of_gt hpole) (mem_closedBall.mp hz)
  have hcl (t : ℝ) : closure (ball c t) ⊆ closedBall c t :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hf : DiffContOnCl ℂ riemannZeta (ball c 1) :=
    ⟨fun z hz => (hd₁ z (ball_subset_closedBall hz)).differentiableWithinAt,
     fun z hz => (hd₁ z (hcl 1 hz)).continuousAt.continuousWithinAt⟩
  have hA (j : ℕ) : ‖A j‖ ≤ M := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
      (show (0 : ℝ) < 1 by norm_num) hf hM
    have hj : 0 < (j.factorial : ℝ) := by positivity
    rw [show A j = iteratedDeriv j riemannZeta c / (j.factorial : ℂ) by dsimp [A]; ring,
      norm_div, Complex.norm_natCast, div_le_iff₀ hj]
    simpa [mul_comm] using h
  have hnear (z : ℂ) (hz : z ∈ sphere c r) : ‖riemannZeta z - p z‖ ≤ ‖p z‖ := by
    have hrz : ‖z - c‖ = r := by simpa only [dist_eq_norm] using mem_sphere.mp hz
    let u (j : ℕ) := A j * (z - c) ^ j
    have hb (j : ℕ) : ‖u j‖ ≤ M * r ^ j := by
      dsimp only [u]
      rw [norm_mul, norm_pow, hrz]
      exact mul_le_mul_of_nonneg_right (hA j) (pow_nonneg hr.le j)
    have hg := hasSum_geometric_of_lt_one hr.le hr1
    have hs : Summable (fun j => ‖u j‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hg.mul_left M).summable
    have hz₁ : z ∈ ball c 1 := mem_ball.mpr ((mem_sphere.mp hz).trans_lt hr1)
    have hall : ∑' j, u j = riemannZeta z :=
      Complex.taylorSeries_eq_on_ball' hz₁ hf.differentiableOn
    have he := hs.of_norm.sum_add_tsum_nat_add N
    rw [hall] at he
    have hsplit : riemannZeta z - p z =
        (∑ j ∈ (Finset.range N).erase m, u j) + ∑' j : ℕ, u (j + N) := by
      change riemannZeta z - u m = _
      rw [← he, ← Finset.sum_erase_add (Finset.range N) u (Finset.mem_range.mpr hmN)]
      abel
    have hshift (j : ℕ) : ‖u (j + N)‖ ≤ (M * r ^ N) * r ^ j :=
      (hb _).trans_eq (by rw [pow_add]; ring)
    have hgeom := hg.mul_left (M * r ^ N)
    have hsn := Summable.of_nonneg_of_le (fun j => norm_nonneg (u (j + N)))
      hshift hgeom.summable
    have htail : ‖∑' j : ℕ, u (j + N)‖ ≤ M * r ^ N / (1 - r) := calc
      _ ≤ ∑' j : ℕ, ‖u (j + N)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' j : ℕ, (M * r ^ N) * r ^ j := hsn.tsum_le_tsum hshift hgeom.summable
      _ = _ := by rw [hgeom.tsum_eq, div_eq_mul_inv]
    rw [hsplit]
    calc
      _ ≤ ‖∑ j ∈ (Finset.range N).erase m, u j‖ + ‖∑' j : ℕ, u (j + N)‖ :=
        norm_add_le _ _
      _ ≤ (∑ j ∈ (Finset.range N).erase m, ‖u j‖) + M * r ^ N / (1 - r) :=
        add_le_add (norm_sum_le _ _) htail
      _ ≤ ‖p z‖ := by simpa only [u, p, norm_mul, norm_pow, hrz] using hdom
  intro hP
  have hn (z : ℂ) (hz : z ∈ closure (ball c r)) : riemannZeta z ≠ 0 := by
    have hd := mem_closedBall.mp (hcl r hz)
    rw [dist_eq_norm] at hd
    have hx := abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hd)
    rw [Complex.sub_re] at hx
    exact P_iff_right_half_strip.mp hP z (by linarith [hx.1]) (by linarith [hx.2])
  -- Boundary dominance forces Re(p / ζ) ≥ 1/2, whereas p(c) = 0.
  let H (z : ℂ) := Complex.exp (-(p z / riemannZeta z))
  have hD (z : ℂ) (hz : z ∈ closure (ball c r)) : DifferentiableAt ℂ H z := by
    have hp : DifferentiableAt ℂ p z := by dsimp only [p]; fun_prop
    have hd := hd₁ z (mem_closedBall.mpr ((mem_closedBall.mp (hcl r hz)).trans hr1.le))
    exact Complex.differentiableAt_exp.comp z ((hp.div hd (hn z hz)).neg)
  have hH : DiffContOnCl ℂ H (ball c r) :=
    ⟨fun z hz => (hD z (subset_closure hz)).differentiableWithinAt,
     fun z hz => (hD z hz).continuousAt.continuousWithinAt⟩
  have hbd (w : ℂ) (hw : w ∈ frontier (ball c r)) :
      ‖H w‖ ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have hle := mem_closedBall.mp (hcl r hw.1)
    have hnlt : ¬ dist w c < r := by
      intro hlt
      exact hw.2 (by simpa only [isOpen_ball.interior_eq] using
        (mem_ball.mpr hlt : w ∈ ball c r))
    have hsp : w ∈ sphere c r := mem_sphere.mpr (le_antisymm hle (le_of_not_gt hnlt))
    let v := p w / riemannZeta w
    have hv : ‖(1 : ℂ) - v‖ ≤ ‖v‖ := calc
      _ = ‖(riemannZeta w - p w) / riemannZeta w‖ := by
        rw [sub_div, div_self (hn w hw.1)]
      _ ≤ _ := by
        simpa only [v, norm_div] using
          div_le_div_of_nonneg_right (hnear w hsp) (norm_nonneg (riemannZeta w))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, zero_sub] at hsq
    have hre : 1 / 2 ≤ v.re := by nlinarith only [hsq]
    change ‖Complex.exp (-v)‖ ≤ _
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (neg_le_neg hre)
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball : Bornology.IsBounded (ball c r)) hH hbd
    (subset_closure (mem_ball_self hr))
  have hc : H c = 1 := by simp [H, p, hm.ne']
  rw [hc, norm_one] at h
  have hlt : Real.exp (-(1 / 2 : ℝ)) < 1 := by
    simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr (show -(1 / 2 : ℝ) < 0 by norm_num))
  exact (not_le_of_gt hlt) h
```
