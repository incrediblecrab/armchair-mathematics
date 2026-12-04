```lean
open Set Filter Metric
open scoped Topology

set_option maxHeartbeats 1000000 in
theorem liXiPull_reciprocal_taylor_jets :
    let b := fun k : ℕ => (k.factorial : ℂ)⁻¹ *
      iteratedDeriv k (fun z : ℂ => (liXiPull z)⁻¹) 0
    ∀ n : ℕ, DifferentiableAt ℂ
      (fun z : ℂ =>
        (liXiPull z * (∑ k ∈ Finset.range (n + 1), b k * z ^ k) - 1) / z ^ n) 0 := by
  let F := fun z : ℂ => (liXiPull z)⁻¹
  let b := fun k : ℕ => (k.factorial : ℂ)⁻¹ * iteratedDeriv k F 0
  change ∀ n : ℕ, DifferentiableAt ℂ
    (fun z : ℂ =>
      (liXiPull z * (∑ k ∈ Finset.range (n + 1), b k * z ^ k) - 1) / z ^ n) 0
  have hX (z : ℂ) (hz : ‖z‖ < 1) : DifferentiableAt ℂ liXiPull z := by
    have he : (1 : ℂ) - z ≠ 0 := by
      intro h
      rw [← sub_eq_zero.mp h, norm_one] at hz
      exact lt_irrefl _ hz
    have hd : DifferentiableAt ℂ (fun u : ℂ => (1 - u)⁻¹) z := by
      fun_prop (disch := assumption)
    exact (cayleyFilledXi_entire _).comp z hd
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), liXiPull z ≠ 0 :=
    (hX 0 (by simp)).continuousAt.tendsto.eventually
      (eventually_ne_nhds (show liXiPull 0 ≠ 0 by simp [liXiPull]))
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self (zero_lt_one : (0 : ℝ) < 1)
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds h0b
  obtain ⟨d, hd, hdz⟩ := Metric.eventually_nhds_iff.mp (hb.and hn)
  let R := d / 2
  have hR : 0 < R := half_pos hd
  have hRd : R < d := by dsimp only [R]; linarith
  have hcl (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
      ‖z‖ < 1 ∧ liXiPull z ≠ 0 := by
    have h := hdz ((mem_closedBall.mp hz).trans_lt hRd)
    exact ⟨by simpa only [mem_ball, dist_zero_right] using h.1, h.2⟩
  have hF (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) : DifferentiableAt ℂ F z :=
    (hX z (hcl z hz).1).inv (hcl z hz).2
  have hDF : DiffContOnCl ℂ F (ball 0 R) := by
    refine ⟨fun z hz => (hF z (ball_subset_closedBall hz)).differentiableWithinAt, ?_⟩
    intro z hz
    exact (hF z ((closure_minimal ball_subset_closedBall isClosed_closedBall) hz)
      ).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun z : ℂ => ‖F z‖) (closedBall 0 R) :=
    fun z hz => (hF z hz).continuousAt.norm.continuousWithinAt
  obtain ⟨M, hMb⟩ := ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hc).bddAbove
  have hM (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) : ‖F z‖ ≤ M :=
    hMb ⟨z, hz, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hR.le))
  have hcoef (k : ℕ) : ‖b k‖ ≤ M / R ^ k := by
    have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hDF
      (fun z hz => hM z (mem_closedBall.mpr (mem_sphere.mp hz).le))
    have hk : 0 < (k.factorial : ℝ) := by positivity
    rw [show b k = iteratedDeriv k F 0 / (k.factorial : ℂ) by dsimp [b]; ring,
      norm_div, Complex.norm_natCast, div_le_iff₀ hk]
    convert H using 1 <;> simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  let V := ball (0 : ℂ) (R / 2)
  have hVo : IsOpen V := isOpen_ball
  have hV0 : (0 : ℂ) ∈ V := mem_ball_self (half_pos hR)
  have hVR {z : ℂ} (hz : z ∈ V) : z ∈ ball (0 : ℂ) R :=
    mem_ball.mpr ((mem_ball.mp hz).trans (by linarith : R / 2 < R))
  let tail (m : ℕ) (z : ℂ) := ∑' k : ℕ, b (k + m) * z ^ k
  have hg : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hterm (m k : ℕ) (z : ℂ) (hz : z ∈ V) :
      ‖b (k + m) * z ^ k‖ ≤ M / R ^ m * (1 / 2 : ℝ) ^ k := by
    have hr : ‖z‖ ≤ R / 2 := by
      simpa only [dist_zero_right] using (mem_ball.mp hz).le
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (M / R ^ (k + m)) * (R / 2) ^ k :=
        mul_le_mul (hcoef _) (pow_le_pow_left₀ (norm_nonneg z) hr k)
          (by positivity) (by positivity)
      _ = _ := by
        simp only [pow_add, div_pow, one_pow]
        field_simp [hR.ne'] <;> ring
  have htd (m k : ℕ) : Differentiable ℂ (fun z : ℂ => b (k + m) * z ^ k) := by
    fun_prop
  have htailD (m : ℕ) : DifferentiableOn ℂ (tail m) V :=
    Complex.differentiableOn_tsum_of_summable_norm (hg.mul_left (M / R ^ m))
      (fun k => (htd m k).differentiableOn) hVo (hterm m)
  have hsplit (m : ℕ) (z : ℂ) (hz : z ∈ V) :
      (∑ k ∈ Finset.range m, b k * z ^ k) + tail m z * z ^ m = F z := by
    have hs : Summable (fun k : ℕ => b (k + 0) * z ^ k) :=
      (hg.mul_left (M / R ^ 0)).of_norm_bounded (fun k => hterm 0 k z hz)
    have hall : (∑' k : ℕ, b k * z ^ k) = F z := by
      simpa only [b, sub_zero] using
        (Complex.taylorSeries_eq_on_ball' (hVR hz) hDF.differentiableOn)
    calc
      _ = (∑ k ∈ Finset.range m, b k * z ^ k) +
          ∑' k : ℕ, b (k + m) * z ^ (k + m) := by
        congr 1
        dsimp only [tail]
        rw [← tsum_mul_right]
        simp only [pow_add, mul_assoc]
      _ = _ := (hs.sum_add_tsum_nat_add m).trans hall
  intro n
  let g := fun z : ℂ => -liXiPull z * z * tail (n + 1) z
  have ht0 : DifferentiableAt ℂ (tail (n + 1)) 0 :=
    (htailD (n + 1) 0 hV0).differentiableAt (hVo.mem_nhds hV0)
  have hidD : DifferentiableAt ℂ (fun z : ℂ => z) 0 :=
    (hasDerivAt_id (0 : ℂ)).differentiableAt
  have hgD : DifferentiableAt ℂ g 0 := ((hX 0 (by simp)).neg.mul hidD).mul ht0
  have heq : (fun z : ℂ =>
      (liXiPull z * (∑ k ∈ Finset.range (n + 1), b k * z ^ k) - 1) / z ^ n)
      =ᶠ[𝓝 0] g := by
    filter_upwards [hVo.mem_nhds hV0] with z hz
    have hh := hsplit (n + 1) z hz
    change _ + _ = (liXiPull z)⁻¹ at hh
    rw [pow_succ z n] at hh
    have hi := mul_inv_cancel₀ (hcl z (ball_subset_closedBall (hVR hz))).2
    have hm : liXiPull z * (∑ k ∈ Finset.range (n + 1), b k * z ^ k) - 1 =
        g z * z ^ n := by
      dsimp only [g]
      linear_combination liXiPull z * hh + hi
    change (liXiPull z * (∑ k ∈ Finset.range (n + 1), b k * z ^ k) - 1) / z ^ n = g z
    rw [hm]
    by_cases he : z = 0
    · subst z
      simp [g]
    · field_simp [he]
  exact (hgD.hasDerivAt.congr_of_eventuallyEq heq).differentiableAt
```
