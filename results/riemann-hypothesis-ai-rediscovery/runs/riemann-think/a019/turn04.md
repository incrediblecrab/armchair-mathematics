```lean
theorem notP_of_dominant_zeta_disk_jet
    (c : ℂ) {R M : ℝ} (hR : 0 < R)
    (hl : 1 / 2 < c.re - R) (hu : c.re + R < 1)
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖riemannZeta (c + (R : ℂ) * z)‖ ≤ M)
    {k N : ℕ} (hk0 : k ≠ 0) (hk : k < N)
    (hdom :
      let f := fun z : ℂ => riemannZeta (c + (R : ℂ) * z)
      let a := fun j : ℕ => (j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0
      (∑ j ∈ (Finset.range N).erase k, ‖a j‖ * (1 / 2 : ℝ) ^ j) +
        2 * M * (1 / 2 : ℝ) ^ N ≤ ‖a k‖ * (1 / 2 : ℝ) ^ k) : ¬ P := by
  classical
  intro hP
  let f := fun z : ℂ => riemannZeta (c + (R : ℂ) * z)
  let a := fun j : ℕ => (j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0
  let p := fun z : ℂ => a k * z ^ k
  change (∑ j ∈ (Finset.range N).erase k, ‖a j‖ * (1 / 2 : ℝ) ^ j) +
    2 * M * (1 / 2 : ℝ) ^ N ≤ ‖a k‖ * (1 / 2 : ℝ) ^ k at hdom
  have hstrip (z : ℂ) (hz : ‖z‖ ≤ 1) :
      1 / 2 < (c + (R : ℂ) * z).re ∧ (c + (R : ℂ) * z).re < 1 := by
    have hrn : ‖(R : ℂ)‖ = R := by simp [Real.norm_eq_abs, abs_of_pos hR]
    have h := Complex.abs_re_le_norm ((R : ℂ) * z)
    rw [norm_mul, hrn] at h
    have hle : R * ‖z‖ ≤ R := by simpa using mul_le_mul_of_nonneg_left hz hR.le
    obtain ⟨hlo, hhi⟩ := abs_le.mp (h.trans hle)
    simp only [Complex.add_re]
    constructor <;> linarith
  have hf (z : ℂ) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ f z := by
    have hne : c + (R : ℂ) * z ≠ 1 := by
      intro he
      have h := (hstrip z hz).2
      rw [he, Complex.one_re] at h
      exact lt_irrefl _ h
    exact (differentiableAt_riemannZeta hne).comp z
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => c + (R : ℂ) * w) z)
  have hn (z : ℂ) (hz : ‖z‖ ≤ 1) : f z ≠ 0 :=
    P_iff_right_half_strip.mp hP _ (hstrip z hz).1 (hstrip z hz).2
  have diskReg {g : ℂ → ℂ} {r : ℝ}
      (h : ∀ z : ℂ, ‖z‖ ≤ r → DifferentiableAt ℂ g z) :
      DiffContOnCl ℂ g (Metric.ball 0 r) := by
    have hcl : closure (Metric.ball (0 : ℂ) r) ⊆ Metric.closedBall 0 r :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    have hd : DifferentiableOn ℂ g (closure (Metric.ball 0 r)) := by
      intro z hz
      exact (h z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hcl hz)
        ).differentiableWithinAt
    exact ⟨hd.mono subset_closure, hd.continuousOn⟩
  have hD := diskReg hf
  have hMs (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) : ‖f z‖ ≤ M :=
    hM z (by simpa only [Metric.mem_sphere, dist_zero_right] using hz)
  have ha (j : ℕ) : ‖a j‖ ≤ M := by
    have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
      (show (0 : ℝ) < 1 by norm_num) hD hMs
    have hpos : 0 < (j.factorial : ℝ) := by positivity
    rw [show a j = iteratedDeriv j f 0 / (j.factorial : ℂ) by dsimp [a]; ring,
      norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
    simpa [mul_comm] using H
  have happ (z : ℂ) (hz : ‖z‖ = 1 / 2) : ‖f z - p z‖ ≤ ‖p z‖ := by
    let v := fun j : ℕ => a j * z ^ j
    have hv (j : ℕ) : ‖v j‖ = ‖a j‖ * (1 / 2 : ℝ) ^ j := by
      simp only [v, norm_mul, norm_pow, hz]
    have hvle (j : ℕ) : ‖v j‖ ≤ M * (1 / 2 : ℝ) ^ j := by
      rw [hv]
      exact mul_le_mul_of_nonneg_right (ha j) (by positivity)
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg (v j)) hvle
      (hg.mul_left M).summable
    have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hz]
      norm_num
    have hall : ∑' j, v j = f z := by
      simpa only [v, a, sub_zero] using
        Complex.taylorSeries_eq_on_ball' hzball hD.differentiableOn
    have he := hs.of_norm.sum_add_tsum_nat_add N
    rw [hall] at he
    have hsplit : (∑ j ∈ (Finset.range N).erase k, v j) + v k =
        ∑ j ∈ Finset.range N, v j :=
      Finset.sum_erase_add _ _ (Finset.mem_range.mpr hk)
    have herr : f z - p z =
        (∑ j ∈ (Finset.range N).erase k, v j) + ∑' j : ℕ, v (j + N) := by
      change f z - v k = _
      rw [← he, ← hsplit]
      abel
    have hshift (j : ℕ) : ‖v (j + N)‖ ≤
        (M * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ j :=
      (hvle _).trans_eq (by rw [pow_add]; ring)
    have ht := hg.mul_left (M * (1 / 2 : ℝ) ^ N)
    have hts := Summable.of_nonneg_of_le (fun j => norm_nonneg (v (j + N))) hshift
      ht.summable
    have htail : ‖∑' j : ℕ, v (j + N)‖ ≤ 2 * M * (1 / 2 : ℝ) ^ N := by
      calc
        _ ≤ ∑' j : ℕ, ‖v (j + N)‖ := norm_tsum_le_tsum_norm hts
        _ ≤ ∑' j : ℕ, (M * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ j :=
          hts.tsum_le_tsum hshift ht.summable
        _ = _ := by rw [ht.tsum_eq] <;> norm_num <;> ring
    rw [herr]
    calc
      _ ≤ ‖∑ j ∈ (Finset.range N).erase k, v j‖ + ‖∑' j : ℕ, v (j + N)‖ :=
        norm_add_le _ _
      _ ≤ (∑ j ∈ (Finset.range N).erase k, ‖v j‖) + 2 * M * (1 / 2 : ℝ) ^ N :=
        add_le_add (norm_sum_le _ _) htail
      _ ≤ ‖p z‖ := by simpa only [hv, p, norm_mul, norm_pow, hz] using hdom
  let U := Metric.ball (0 : ℂ) (1 / 2)
  let H := fun z : ℂ => Complex.exp (-(p z / f z))
  have hHD : DiffContOnCl ℂ H U := by
    apply diskReg
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
    have hp : DifferentiableAt ℂ p z := by dsimp only [p]; fun_prop
    exact Complex.differentiableAt_exp.comp z ((hp.div (hf z hz1) (hn z hz1)).neg)
  have hbd (z : ℂ) (hz : z ∈ frontier U) : ‖H z‖ ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have hcl : closure U ⊆ Metric.closedBall (0 : ℂ) (1 / 2) :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    have heq : ‖z‖ = 1 / 2 := by
      apply le_antisymm (by simpa only [Metric.mem_closedBall, dist_zero_right] using hcl hz.1)
      apply le_of_not_gt
      intro hlt
      apply hz.2
      rw [(show IsOpen U from Metric.isOpen_ball).interior_eq]
      exact Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hlt)
    have hne := hn z (heq.le.trans (by norm_num))
    let q := p z / f z
    have hdiv : 1 - q = (f z - p z) / f z := by
      rw [sub_div, div_self hne]
    have hnorm : ‖1 - q‖ ≤ ‖q‖ := calc
      _ = ‖f z - p z‖ / ‖f z‖ := by rw [hdiv, norm_div]
      _ ≤ ‖p z‖ / ‖f z‖ :=
        div_le_div_of_nonneg_right (happ z heq) (norm_nonneg _)
      _ = _ := (norm_div _ _).symm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im] at hsq
    change ‖Complex.exp (-q)‖ ≤ _
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_exp]
    nlinarith only [hsq]
  have h0 : (0 : ℂ) ∈ closure U :=
    subset_closure (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  have he := Complex.norm_le_of_forall_mem_frontier_norm_le
    (show Bornology.IsBounded U from Metric.isBounded_ball) hHD hbd h0
  have hbad : (1 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    simpa [H, p, zero_pow hk0] using he
  have hlt : Real.exp (-(1 / 2 : ℝ)) < Real.exp 0 :=
    Real.exp_lt_exp.mpr (by norm_num)
  rw [Real.exp_zero] at hlt
  exact (not_lt_of_ge hbad) hlt
```
