```lean
open Filter Topology

theorem krylov_moving_evaluator_norm_limit
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (p : ℕ → ℂ → ℂ) (e : ℕ → E) (z : ℕ → ℂ) (c : ℂ)
    (hz : Tendsto z atTop (𝓝 c)) (hp : ∀ j, ContinuousAt (p j) c)
    (U : Set ℂ) (hU : U ∈ 𝓝 c) (d : ℕ → ℝ) (hd : Summable d)
    (hdom : ∀ t ∈ U, ∀ j, ‖p j t • e j‖ ≤ d j) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, p j (z n) • e j)
      atTop (𝓝 (∑' j, p j c • e j)) := by
  classical
  let v (n j : ℕ) : E := if z n ∈ U ∧ j < n then p j (z n) • e j else 0
  have hzc : ∀ᶠ n in atTop, z n ∈ U := hz hU
  have hb (n j : ℕ) : ‖v n j‖ ≤ d j := by
    by_cases h : z n ∈ U ∧ j < n
    · simpa only [v, if_pos h] using hdom (z n) h.1 j
    · simpa only [v, if_neg h, norm_zero] using
        (norm_nonneg _).trans (hdom c (mem_of_mem_nhds hU) j)
  have hc (j : ℕ) : Tendsto (fun n => v n j) atTop (𝓝 (p j c • e j)) := by
    apply (((hp j).tendsto.comp hz).smul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => e j) atTop (𝓝 (e j)))).congr'
    filter_upwards [hzc, eventually_gt_atTop j] with n hn hj
    simp [v, hn, hj]
  have hts : Tendsto (fun n => ∑' j, v n j) atTop (𝓝 (∑' j, p j c • e j)) := by
    first
    | exact tendsto_tsum_of_dominated_convergence hd hc (Eventually.of_forall hb)
    | exact tendsto_tsum_of_dominated_convergence hd hc hb
    | exact tendsto_tsum_of_dominated_convergence hd hc (fun j n => hb n j)
    | exact tendsto_tsum_of_dominated_convergence hd hc
        (fun j => Eventually.of_forall (fun n => hb n j))
  apply hts.congr'
  filter_upwards [hzc] with n hn
  calc
    (∑' j, v n j) = ∑ j ∈ Finset.range n, v n j := by
      apply tsum_eq_sum
      intro j hj
      simp only [Finset.mem_range] at hj
      simp [v, hj]
    _ = _ := Finset.sum_congr rfl (fun j hj => by simp [v, hn, Finset.mem_range.mp hj])

theorem krylov_evaluator_flag_separates
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : ℕ → H →L[ℂ] H) (f : H →L[ℂ] ℂ) (F : ℕ → H →L[ℂ] ℂ)
    (a b : H) (v : ℕ → H) (hv : Tendsto v atTop (𝓝 a))
    (hfix : ∀ n, Q n (v n) = v n) (hcontract : ∀ n x, ‖Q n x‖ ≤ ‖x‖)
    (horth : ∀ n, inner ℂ (Q n b) (Q n b) = inner ℂ b (Q n b))
    (heval : ∀ x, f x = inner ℂ b x) (hkill : ∀ n x, F n (Q n x) = 0)
    (hF : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun n => Q n a) atTop (𝓝 a) ∧ Tendsto (fun n => Q n b) atTop (𝓝 0) := by
  constructor
  · have he : Tendsto (fun n => Q n (a - v n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hcontract n _)
      simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).sub hv).norm
    simpa only [map_sub, hfix, sub_add_cancel, zero_add] using he.add hv
  · have hbnd (n : ℕ) : ‖Q n b‖ ≤ ‖f - F n‖ := by
      have hh : (f - F n) (Q n b) = inner ℂ (Q n b) (Q n b) := by
        change f (Q n b) - F n (Q n b) = _
        rw [hkill, sub_zero, heval, horth]
      have h := (f - F n).le_opNorm (Q n b)
      rw [hh, inner_self_eq_norm_sq_to_K] at h
      by_cases hz : Q n b = 0
      · simpa [hz] using norm_nonneg (f - F n)
      · have hp := norm_pos_iff.mpr hz
        have hsq : ‖Q n b‖ ^ 2 ≤ ‖f - F n‖ * ‖Q n b‖ := by simpa using h
        nlinarith
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) hbnd
    simpa using ((tendsto_const_nhds :
      Tendsto (fun _ : ℕ => f) atTop (𝓝 f)).sub hF).norm
```
