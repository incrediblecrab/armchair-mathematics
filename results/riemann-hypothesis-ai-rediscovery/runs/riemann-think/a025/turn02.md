```lean
open Metric in
theorem notP_of_reciprocal_contour_samples
    (c d : ℂ) (hl : 1 / 2 + ‖d‖ < c.re) (hu : c.re + ‖d‖ < 1)
    {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hr1 : r < 1)
    (hboundary : ∀ w ∈ sphere (0 : ℂ) 1, b ≤ ‖riemannZeta (c + d * w)‖)
    {N K : ℕ} (u : Fin N → ℂ) (hnodes : ∀ i, ‖u i‖ ≤ r)
    (hmom : ∀ j : ℕ, 0 < j → j < K → (∑ i, (u i) ^ j) = 0)
    (m : ℕ)
    (hgap : (N : ℝ) * (b⁻¹ * r ^ K / (1 - r)) <
      ‖∑ i, (u i) ^ (m + 1) / riemannZeta (c + d * u i)‖) : ¬ P := by
  intro hP
  let H (w : ℂ) := w ^ (m + 1) / riemannZeta (c + d * w)
  have hd (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) :
      DifferentiableAt ℂ H w := by
    have hw1 : ‖w‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hw
    have hnorm : ‖d * w‖ ≤ ‖d‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hw1
    obtain ⟨hlo, hhi⟩ := abs_le.mp (Complex.abs_re_le_norm (d * w))
    have hs : 1 / 2 < (c + d * w).re := by rw [Complex.add_re]; linarith
    have ht : (c + d * w).re < 1 := by rw [Complex.add_re]; linarith
    have h1 : c + d * w ≠ 1 := by
      intro he
      rw [he] at ht
      norm_num at ht
    have hlin : DifferentiableAt ℂ (fun z : ℂ => c + d * z) w := by fun_prop
    have hpow : DifferentiableAt ℂ (fun z : ℂ => z ^ (m + 1)) w := by fun_prop
    exact hpow.div ((differentiableAt_riemannZeta h1).comp w hlin)
      (P_iff_right_half_strip.mp hP _ hs ht)
  have hf : DiffContOnCl ℂ H (ball (0 : ℂ) 1) := by
    refine ⟨fun w hw => (hd w (ball_subset_closedBall hw)).differentiableWithinAt, ?_⟩
    intro w hw
    exact (hd w ((closure_minimal ball_subset_closedBall isClosed_closedBall) hw)).continuousAt.continuousWithinAt
  have hB (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : ‖H w‖ ≤ b⁻¹ := by
    have hw1 : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hw
    have hz := hboundary w hw
    change ‖w ^ (m + 1) / riemannZeta (c + d * w)‖ ≤ b⁻¹
    rw [norm_div, norm_pow, hw1, one_pow, one_div]
    exact (inv_le_inv₀ (hb.trans_le hz) hb).mpr hz
  let A (j : ℕ) : ℂ := (j.factorial : ℂ)⁻¹ * iteratedDeriv j H 0
  have hA (j : ℕ) : ‖A j‖ ≤ b⁻¹ := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
      (show (0 : ℝ) < 1 by norm_num) hf hB
    rw [show A j = iteratedDeriv j H 0 / (j.factorial : ℂ) by dsimp [A]; ring,
      norm_div, Complex.norm_natCast,
      div_le_iff₀ (show 0 < (j.factorial : ℝ) by positivity)]
    simpa [mul_comm] using h
  have hzero : A 0 = 0 := by simp [A, H]
  let p (z : ℂ) := ∑ j ∈ Finset.range K, A j * z ^ j
  have hcancel : (∑ i, p (u i)) = 0 := by
    dsimp only [p]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    rw [← Finset.mul_sum]
    by_cases he : j = 0
    · simp [he, hzero]
    · rw [hmom j (Nat.pos_of_ne_zero he) (Finset.mem_range.mp hj), mul_zero]
  have herr (i : Fin N) : ‖H (u i) - p (u i)‖ ≤ b⁻¹ * r ^ K / (1 - r) := by
    let a (j : ℕ) := A j * (u i) ^ j
    have ha (j : ℕ) : ‖a j‖ ≤ b⁻¹ * r ^ j := by
      dsimp only [a]
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hA j) (pow_le_pow_left₀ (norm_nonneg _) (hnodes i) j)
        (by positivity) (inv_nonneg.mpr hb.le)
    have hg := hasSum_geometric_of_lt_one hr hr1
    have hs : Summable (fun j => ‖a j‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ha (hg.mul_left b⁻¹).summable
    have hi : u i ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right] using (hnodes i).trans_lt hr1
    have hval : ∑' j, a j = H (u i) := by
      simpa only [a, A, sub_zero] using
        (Complex.taylorSeries_eq_on_ball' hi hf.differentiableOn)
    have hsplit := hs.of_norm.sum_add_tsum_nat_add K
    rw [hval] at hsplit
    change p (u i) + (∑' j : ℕ, a (j + K)) = H (u i) at hsplit
    have ht (j : ℕ) : ‖a (j + K)‖ ≤ (b⁻¹ * r ^ K) * r ^ j :=
      (ha (j + K)).trans_eq (by rw [pow_add]; ring)
    have hgeom := hg.mul_left (b⁻¹ * r ^ K)
    have htail := Summable.of_nonneg_of_le
      (fun j : ℕ => norm_nonneg (a (j + K))) ht hgeom.summable
    rw [show H (u i) - p (u i) = ∑' j : ℕ, a (j + K) by linear_combination -hsplit]
    calc
      _ ≤ ∑' j : ℕ, ‖a (j + K)‖ := norm_tsum_le_tsum_norm htail
      _ ≤ ∑' j : ℕ, (b⁻¹ * r ^ K) * r ^ j := htail.tsum_le_tsum ht hgeom.summable
      _ = _ := by rw [hgeom.tsum_eq, div_eq_mul_inv]
  change (N : ℝ) * (b⁻¹ * r ^ K / (1 - r)) < ‖∑ i, H (u i)‖ at hgap
  apply (not_lt_of_ge ?_) hgap
  calc
    ‖∑ i, H (u i)‖ = ‖∑ i, (H (u i) - p (u i))‖ := by
      rw [Finset.sum_sub_distrib, hcancel, sub_zero]
    _ ≤ ∑ i, ‖H (u i) - p (u i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, b⁻¹ * r ^ K / (1 - r) := Finset.sum_le_sum (fun i _ => herr i)
    _ = _ := by simp
```
