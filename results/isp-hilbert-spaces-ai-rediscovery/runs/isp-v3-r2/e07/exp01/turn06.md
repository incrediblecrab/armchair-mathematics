```lean
open Filter Topology

theorem cut_scalarization_of_dense
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : ℕ → H →L[ℂ] H) (s : ℕ → ℝ)
    (hR : ∀ j v, ‖R j v‖ ≤ ‖v‖) (hs : ∀ j, |s j| ≤ 1)
    (D : Set H) (hD : Dense D)
    (hlocal : ∀ w ∈ D, Tendsto (fun j => ‖R j w‖ - s j * ‖w‖) atTop (𝓝 0)) :
    ∀ v : H, Tendsto (fun j => ‖R j v‖ - s j * ‖v‖) atTop (𝓝 0) := by
  intro v
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.mp (hD v) (ε / 3) (by positivity)
  rw [dist_eq_norm] at hvw
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlocal w hw) (ε / 3) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have hmid := hN j hj
  rw [Real.dist_eq, sub_zero] at hmid ⊢
  have hleft : |‖R j v‖ - ‖R j w‖| ≤ ‖v - w‖ := by
    calc
      _ ≤ ‖R j v - R j w‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖v - w‖ := by rw [← map_sub]; exact hR _ _
  have hright : |s j * (‖w‖ - ‖v‖)| ≤ ‖v - w‖ := by
    rw [abs_mul, abs_sub_comm ‖w‖ ‖v‖]
    calc
      _ ≤ 1 * |‖v‖ - ‖w‖| := mul_le_mul_of_nonneg_right (hs _) (abs_nonneg _)
      _ ≤ ‖v - w‖ := by simpa only [one_mul] using abs_norm_sub_norm_le v w
  have he : ‖R j v‖ - s j * ‖v‖ =
      (‖R j v‖ - ‖R j w‖) + (‖R j w‖ - s j * ‖w‖) + s j * (‖w‖ - ‖v‖) := by ring
  rw [he]
  calc
    _ ≤ |(‖R j v‖ - ‖R j w‖) + (‖R j w‖ - s j * ‖w‖)| +
        |s j * (‖w‖ - ‖v‖)| := abs_add_le _ _
    _ ≤ (|‖R j v‖ - ‖R j w‖| + |‖R j w‖ - s j * ‖w‖|) +
        |s j * (‖w‖ - ‖v‖)| := add_le_add (abs_add_le _ _) le_rfl
    _ < ε := by linarith

theorem scalarized_cuts_collapse
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : ℕ → H →L[ℂ] H) (s : ℕ → ℝ)
    (hall : ∀ v : H, Tendsto (fun j => ‖R j v‖ - s j * ‖v‖) atTop (𝓝 0))
    (x : H) (hx : ‖x‖ = 1) (hxR : Tendsto (fun j => ‖R j x‖) atTop (𝓝 0)) :
    ∀ h : H, Tendsto (fun j => ‖R j h‖) atTop (𝓝 0) := by
  have hdiff : Tendsto (fun j => ‖R j x‖ - s j) atTop (𝓝 0) := by
    simpa only [hx, mul_one] using hall x
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [sub_sub_cancel, sub_zero] using hxR.sub hdiff
  intro h
  simpa only [sub_add_cancel, zero_mul, add_zero] using (hall h).add (hs.mul_const ‖h‖)
```
